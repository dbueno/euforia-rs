//! Refinement of abstract counterexamples.
//!
//! An abstract counterexample is checked concretely in three ways, cheapest
//! first: each abstract state on its own, each abstract step on its own, and
//! finally the whole path as one BMC query. Each infeasibility yields
//! lemmas that rule the counterexample out of the abstract search; a feasible
//! BMC query is a concrete counterexample.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::abstraction::AbstractXsys;
use crate::checker::{Checker, Lemma};
use crate::config::Config;
use crate::expr::{
    conjuncts, distribute_not, expr_not, is_literal_false, is_uconstant, mk_and, EqualityLiteral, EquivalenceClasses,
    ExprSet, Substitution,
};
use crate::justify::ModelJustifier;
use crate::marco::{Kind, MarcoEnumerator};
use crate::reach::{ReachStep, ReachabilityGraph};
use crate::solver::Solver;
use crate::xsys::VarInfo;
use crate::z3::{CheckResult, Expr, Fixedpoint, FuncDecl, Model, Op, Params, Sort};

/// A concrete counterexample: a model of the BMC query over step-renamed
/// variables.
pub struct Counterexample {
    pub model: Model,
    pub length: usize,
    /// (step, concrete variable, step variable)
    pub vars: Vec<(usize, Expr, Expr)>,
}

impl Counterexample {
    pub fn print(&self, out: &mut dyn std::io::Write) -> std::io::Result<()> {
        writeln!(out, "{}-step counterexample:", self.length.saturating_sub(1))?;
        let mut cur = usize::MAX;
        for (i, v, sv) in &self.vars {
            if *i != cur {
                writeln!(out, "state {i}:")?;
                cur = *i;
            }
            writeln!(out, "  {v} = {}", self.model.eval(sv, true))?;
        }
        Ok(())
    }
}

#[derive(Default, Debug)]
pub struct Stats {
    pub num_state_refinements: u64,
    pub num_step_refinements: u64,
    pub num_bmc_refinements: u64,
    pub num_lemmas: u64,
    pub secs: f64,
}

pub struct Refiner<'a> {
    axsys: &'a AbstractXsys,
    cfg: &'a Config,
    /// concrete solver for refinement queries; holds the VMT background
    solver: Solver,
    recent_lemmas: Vec<Rc<Lemma>>,
    previous_path: Vec<(BTreeSet<Expr>, BTreeSet<Expr>)>,
    previous_stalled: bool,
    pub stats: Stats,
}

impl<'a> Refiner<'a> {
    pub fn new(axsys: &'a AbstractXsys, cfg: &'a Config) -> Refiner<'a> {
        Refiner {
            axsys,
            cfg,
            solver: make_solver(axsys),
            recent_lemmas: Vec::new(),
            previous_path: Vec::new(),
            previous_stalled: false,
            stats: Stats::default(),
        }
    }

    /// Refines the abstraction with the counterexample in `g`, sending lemmas
    /// to the checker. Returns a concrete counterexample if the abstract one
    /// is feasible.
    pub fn refine(&mut self, g: &ReachabilityGraph, chk: &mut Checker) -> Option<Counterexample> {
        log!(1, "refining ({} steps)", g.cx_length());
        let t0 = std::time::Instant::now();
        let old_background = self.axsys.abstract_background();
        let mut refined = false;
        if !self.cfg.use_only_bmc_refinement {
            refined = self.refine_states(g, chk) || self.refine_steps(g, chk);
        }
        // A different path can still make progress with the existing
        // lemmas. Escalate when the same path stalls twice in succession.
        let stalled = refined && !chk.has_new_staged_lemma() && self.axsys.abstract_background() == old_background;
        let repeated = (stalled || cfg!(debug_assertions)) && self.repeated_path(g);
        let retry = stalled && self.previous_stalled && repeated;
        self.previous_stalled = stalled;
        let ret = if refined && !retry { None } else { self.refine_with_bmc(g, chk) };
        #[cfg(debug_assertions)]
        if ret.is_none() {
            if !chk.has_new_staged_lemma() && self.axsys.abstract_background() == old_background {
                log!(0, "debug: refinement of {}-state path added no new lemma or background constraint", g.cx_length());
            }
            if repeated {
                log!(0, "debug: same {}-state abstract counterexample recurred after refinement", g.cx_length());
            }
        }
        self.recent_lemmas.clear();
        self.stats.secs += t0.elapsed().as_secs_f64();
        ret
    }

    fn repeated_path(&mut self, g: &ReachabilityGraph) -> bool {
        let path: Vec<_> = g.steps().iter()
            .map(|step| {
                let state = step.state().lits().iter().map(crate::expr::normalize).collect();
                let input = if step.has_transition() {
                    step.input().iter().map(crate::expr::normalize).collect()
                } else {
                    BTreeSet::new()
                };
                (state, input)
            })
            .collect();
        let repeated = path == self.previous_path;
        self.previous_path = path;
        repeated
    }

    fn model_falsifies_recent_lemma(&self, step: &ReachStep) -> bool {
        self.recent_lemmas
            .iter()
            .any(|l| is_literal_false(&step.step_model().eval(&l.as_expr(), false)))
    }

    fn refine_states(&mut self, g: &ReachabilityGraph, chk: &mut Checker) -> bool {
        self.stats.num_state_refinements += 1;
        let mut refined = false;
        for (i, step) in g.steps().iter().enumerate() {
            if step.has_transition() && self.model_falsifies_recent_lemma(step) {
                log!(3, "skipping refining state {i} because model falsifies lemma");
                continue;
            }
            let assumptions: Vec<Expr> = step.state().lits().iter().map(|l| self.axsys.concretize(l)).collect();
            if self.solver.check(&assumptions) == CheckResult::Unsat {
                log!(3, "A[{i}] is CUNSAT");
                let core: ExprSet = self.solver.unsat_core().into_iter().collect();
                self.refine_with_core(&core, chk);
                refined = true;
            } else {
                log!(3, "A[{i}] is CSAT");
            }
        }
        refined
    }

    /// Concrete versions of the transition predicates justifying the step's
    /// abstract model.
    fn trans_predicates(&self, step: &ReachStep) -> Vec<Expr> {
        let mut preds = ExprSet::new();
        let mut j = ModelJustifier::new(step.step_model());
        j.compute_predicates([&self.axsys.ts.trans], &mut preds);
        preds.iter().map(|p| self.axsys.concretize(p)).collect()
    }

    fn refine_steps(&mut self, g: &ReachabilityGraph, chk: &mut Checker) -> bool {
        self.stats.num_step_refinements += 1;
        let mut refined = false;
        for step in g.steps().iter().take_while(|s| s.has_transition()) {
            if self.model_falsifies_recent_lemma(step) {
                log!(3, "skipping refining step {} because model falsifies lemma", step.next_state_index());
                continue;
            }
            let mut assumptions: Vec<Expr> = Vec::new();
            for l in step.state().lits() {
                assumptions.push(self.axsys.concretize(l));
            }
            for l in step.input() {
                assumptions.push(self.axsys.concretize(l));
            }
            for l in &step.state_transition().target_constraints {
                assumptions.push(self.axsys.concretize(l));
            }
            assumptions.extend(self.trans_predicates(step));
            if self.solver.check(&assumptions) == CheckResult::Unsat {
                log!(3, "A[{}] & In & T & A[{}]+ is CUNSAT", step.state_index(), step.next_state_index());
                let core: ExprSet = self.solver.unsat_core().into_iter().collect();
                self.refine_with_core(&core, chk);
                refined = true;
            } else {
                log!(3, "A[{}] & In & T & A[{}]+ is CSAT", step.state_index(), step.next_state_index());
            }
        }
        refined
    }

    /// Learns lemmas from an unsatisfiable set of concrete constraints.
    fn refine_with_core(&mut self, core: &ExprSet, chk: &mut Checker) {
        if core.is_empty() {
            crate::fatal!("empty refinement core after background consistency check");
        }
        let mus = self.generalized_mus(core);
        let abs: Vec<Expr> = mus
            .iter()
            .map(|l| self.axsys.abstract_expr(l).simplify_with(self.axsys.simplify_params()))
            .collect();
        self.learn_lemmas(&mk_and(&abs), chk);
    }

    fn make_lemma(&mut self) -> Lemma {
        self.stats.num_lemmas += 1;
        Lemma::new(self.stats.num_lemmas)
    }

    fn learn(&mut self, lemma: Lemma, chk: &mut Checker) {
        log!(2, "learning lemma {}: {}", lemma.number, lemma.as_expr());
        #[cfg(debug_assertions)]
        self.check_lemma(&lemma);
        let l = Rc::new(lemma);
        self.recent_lemmas.push(l.clone());
        chk.add_lemma(l);
    }

    #[cfg(debug_assertions)]
    fn check_lemma(&self, lemma: &Lemma) {
        let mut solver = make_solver(self.axsys);
        let cts = &self.axsys.cts;
        if let Some(background) = &cts.background {
            solver.add(&cts.prime(background));
        }
        let concrete = self.axsys.concretize(&lemma.as_expr());
        solver.add(&expr_not(&concrete));
        match solver.check(&[]) {
            CheckResult::Sat => panic!("learned lemma {} is invalid: {concrete}\n{}", lemma.number, solver.model()),
            CheckResult::Unknown => log!(0, "debug: cannot check lemma {}: {}", lemma.number, solver.reason_unknown()),
            CheckResult::Unsat => {}
        }
    }

    /// Learns the negation of an abstract MUS as a lemma. A lemma only over
    /// current-state (next-state) variables is also learned over next-state
    /// (current-state) variables.
    fn learn_lemmas(&mut self, mus_abstract: &Expr, chk: &mut Checker) {
        let ts = &self.axsys.ts;
        let mut info = VarInfo::new(ts);
        info.traverse(mus_abstract);
        let has_current = !info.vars_used.is_empty();
        let has_next = !info.vars_defd.is_empty();
        let has_inputs = !info.inputs_used.is_empty();
        let mut lemma = self.make_lemma();
        for c in conjuncts(mus_abstract) {
            lemma.add_lit(distribute_not(&c), self.cfg.sort_cubes);
        }
        log!(1, "learning lemma {} with {} literals", lemma.number, lemma.len());
        let lits: Vec<Expr> = lemma.lits().cloned().collect();
        self.learn(lemma, chk);
        if !has_inputs {
            if has_current && !has_next {
                let mut l2 = self.make_lemma();
                for l in &lits {
                    l2.add_lit(self.axsys.prime(l), self.cfg.sort_cubes);
                }
                self.learn(l2, chk);
            } else if !has_current && has_next {
                let mut l2 = self.make_lemma();
                for l in &lits {
                    l2.add_lit(self.axsys.unprime(l), self.cfg.sort_cubes);
                }
                self.learn(l2, chk);
            }
        }
    }

    /// Extracts a MUS from the core and generalizes it by substituting away
    /// inputs and next-state Booleans using implied equalities.
    fn generalized_mus(&mut self, core: &ExprSet) -> ExprSet {
        let mus = shrink_core(&mut make_solver(self.axsys), core);
        let mut classes = EquivalenceClasses::new();
        for lit in &mus {
            if let Some(eq) = EqualityLiteral::new(lit) {
                classes.union(&eq.lhs, &eq.rhs);
            }
        }
        let mut info = VarInfo::new(&self.axsys.cts);
        for l in &mus {
            info.traverse(l);
        }
        let mut elim: ExprSet = info.inputs_used.clone();
        if !self.cfg.use_osbmc_slicing {
            elim.extend(info.vars_defd.iter().filter(|v| v.is_bool()).cloned());
        }
        let mut subst = Substitution::new();
        for v in &elim {
            let mut r = EqualityResolver { elim: &elim, classes: &classes, do_not_expand: HashSet::new() };
            if let Some(t) = r.resolve_term(v) {
                subst.add(v, &t);
            }
        }
        mus.iter().map(|l| subst.apply(l)).collect()
    }

    fn refine_with_bmc(&mut self, g: &ReachabilityGraph, chk: &mut Checker) -> Option<Counterexample> {
        self.stats.num_bmc_refinements += 1;
        let mut bmc = Bmc::new(self.axsys, self.cfg, g);
        let mut result = bmc.check(&mut self.solver);
        if result == CheckResult::Sat && self.cfg.use_osbmc_slicing {
            // Certify the path with the full transition relation before using
            // its model as the witness. An unsat replay also gives a core.
            bmc.add_full_transitions();
            result = bmc.check(&mut self.solver);
        }
        match result {
            CheckResult::Sat => {
                log!(1, "refinement found counterexample");
                let model = self.solver.model();
                let mut vars = Vec::new();
                for (i, s) in bmc.steps.iter().enumerate() {
                    for (v, sv) in self.axsys.cts.vars().zip(s.current_vars.iter()) {
                        vars.push((i, v.current.clone(), sv.clone()));
                    }
                }
                Some(Counterexample { model, length: bmc.steps.len(), vars })
            }
            CheckResult::Unsat => {
                log!(3, "one-shot BMC is CUNSAT");
                let core: ExprSet = self.solver.unsat_core().into_iter().collect();
                let Some(cores) = bmc.interpolant_cores(&core) else {
                    println!("unknown");
                    log!(0, "euforia: could not refine: no valid interpolants");
                    std::process::exit(crate::FATAL_EXIT_CODE);
                };
                for c in cores {
                    let core: ExprSet = conjuncts(&c).into_iter().collect();
                    self.refine_with_core(&core, chk);
                }
                None
            }
            CheckResult::Unknown => crate::fatal!("BMC query returned unknown: {}", self.solver.reason_unknown()),
        }
    }
}

/// A fresh concrete refinement solver asserting the VMT background.
fn make_solver(axsys: &AbstractXsys) -> Solver {
    let mut s = Solver::refinement();
    if let Some(b) = &axsys.cts.background {
        s.add(b);
    }
    s
}

/// A minimal unsatisfiable subset of an unsatisfiable set of constraints:
/// the first set MARCO enumerates, which is the whole set shrunk.
fn shrink_core(solver: &mut Solver, core: &ExprSet) -> ExprSet {
    let constraints: Vec<Expr> = core.iter().cloned().collect();
    match MarcoEnumerator::new(solver, constraints).next() {
        Some((Kind::Mus, mus)) => mus.into_iter().collect(),
        _ => crate::fatal!("refinement core is satisfiable"),
    }
}

/// Resolves variables to ground terms (terms without variables to eliminate)
/// through implied equalities.
struct EqualityResolver<'r> {
    elim: &'r ExprSet,
    classes: &'r EquivalenceClasses,
    do_not_expand: HashSet<Expr>,
}

impl EqualityResolver<'_> {
    fn is_ground(&self, e: &Expr) -> bool {
        if self.elim.contains(e) {
            return false;
        }
        e.args().iter().all(|a| self.is_ground(a))
    }

    fn resolve_term(&mut self, var: &Expr) -> Option<Expr> {
        self.do_not_expand.clear();
        self.resolve_rec(var)
    }

    fn resolve_expr(&mut self, e: &Expr) -> Option<Expr> {
        if self.is_ground(e) {
            Some(e.clone())
        } else if e.num_args() > 0 {
            let mut args = Vec::new();
            for a in e.args() {
                args.push(self.resolve_expr(&a)?);
            }
            Some(e.decl().apply(&args))
        } else {
            self.resolve_rec(e)
        }
    }

    fn resolve_rec(&mut self, var: &Expr) -> Option<Expr> {
        if !self.classes.contains(var) {
            return None;
        }
        let members = self.classes.members(var);
        let (ground, other): (Vec<Expr>, Vec<Expr>) = members.into_iter().partition(|t| self.is_ground(t));
        if !ground.is_empty() {
            return Some(ground.iter().find(|t| is_uconstant(t)).unwrap_or(&ground[0]).clone());
        }
        if self.do_not_expand.insert(var.clone()) {
            for t in other {
                if t.num_args() == 0 {
                    continue;
                }
                if let Some(r) = self.resolve_expr(&t) {
                    return Some(r);
                }
            }
        }
        None
    }
}

//^----------------------------------------------------------------------------^
// one-shot BMC

struct BmcStep {
    constraints: ExprSet,
    /// (X, Y, X') -> step-renamed variables
    subst: Substitution,
    current_vars: Vec<Expr>,
    input_vars: Option<Vec<Expr>>,
    next_vars: Option<Vec<Expr>>,
}

struct Bmc<'a> {
    axsys: &'a AbstractXsys,
    steps: Vec<BmcStep>,
}

impl<'a> Bmc<'a> {
    fn check(&self, solver: &mut Solver) -> CheckResult {
        let constraints: Vec<Expr> = self.steps.iter().flat_map(|s| s.constraints.iter().cloned()).collect();
        log!(3, "one-shot BMC query with {} constraints", constraints.len());
        solver.check(&constraints)
    }

    fn add_full_transitions(&mut self) {
        for step in self.steps.iter_mut().filter(|step| step.next_vars.is_some()) {
            step.constraints.extend(conjuncts(&step.subst.apply(&self.axsys.cts.trans)));
        }
    }

    /// Builds the concrete BMC query that follows the abstract
    /// counterexample: I, the concretized states, and T at every step,
    /// with variables renamed per step.
    fn new(axsys: &'a AbstractXsys, cfg: &Config, g: &ReachabilityGraph) -> Bmc<'a> {
        let cts = &axsys.cts;
        let mut steps: Vec<BmcStep> = Vec::new();
        for (idx, rs) in g.steps().iter().enumerate() {
            let i = idx + 1;
            let mut cur = Substitution::new();
            if let Some(previous) = steps.last() {
                let vars = previous.next_vars.as_ref().expect("previous BMC step has a successor");
                for (v, step_var) in cts.vars().zip(vars) {
                    cur.add(&v.current, step_var);
                }
            } else {
                for v in cts.vars() {
                    cur.add(&v.current, &Expr::fresh_const("bmc_state", &v.current.sort()));
                }
            }
            let current_vars: Vec<Expr> = cur.dst().to_vec();
            let mut constraints = ExprSet::new();
            if i == 1 {
                for c in conjuncts(&cts.init) {
                    constraints.insert(cur.apply(&c));
                }
            }
            if let Some(background) = &cts.background {
                constraints.insert(cur.apply(background));
            }
            for l in rs.state().lits() {
                constraints.insert(cur.apply(&axsys.concretize(l)));
            }
            let mut step = BmcStep { constraints, subst: cur.clone(), current_vars, input_vars: None, next_vars: None };
            if rs.has_transition() {
                let mut inp = Substitution::new();
                for x in cts.inputs() {
                    inp.add(x, &Expr::fresh_const("bmc_input", &x.sort()));
                }
                let mut next = Substitution::new();
                for v in cts.vars() {
                    next.add(&v.next, &Expr::fresh_const("bmc_state", &v.current.sort()));
                }
                step.input_vars = Some(inp.dst().to_vec());
                step.next_vars = Some(next.dst().to_vec());
                step.subst = cur.compose(&next).compose(&inp);
                if cfg.use_osbmc_slicing {
                    let mut preds = ExprSet::new();
                    let mut j = ModelJustifier::new(rs.step_model());
                    j.compute_predicates([&axsys.ts.trans], &mut preds);
                    let conc: Vec<Expr> = preds.iter().map(|p| axsys.concretize(p)).collect();
                    for c in conjuncts(&step.subst.apply(&mk_and(&conc))) {
                        step.constraints.insert(c);
                    }
                }
                let ins: Vec<Expr> = rs.input().iter().map(|l| axsys.concretize(l)).collect();
                for c in conjuncts(&step.subst.apply(&mk_and(&ins))) {
                    step.constraints.insert(c);
                }
            } else {
                step.constraints.insert(cur.apply(&expr_not(&cts.property)));
            }
            log!(4, "bmcstep {} constraints size: {}", idx, step.constraints.len());
            steps.push(step);
        }
        let mut bmc = Bmc { axsys, steps };
        if !cfg.use_osbmc_slicing {
            bmc.add_full_transitions();
        }
        bmc
    }

    /// From an unsat core of the BMC query, computes interpolants with
    /// Spacer and turns each into an unsatisfiable set over (X, Y, X').
    /// Returns None if no valid set is found.
    fn interpolant_cores(&mut self, core: &ExprSet) -> Option<Vec<Expr>> {
        // Z3 4.16's default hypothesis reducer crashes in
        // hypothesis_reducer::reduce_core on some queries (e.g. IC3IA's
        // byte_add_*_safe), so the old one is used. On those queries its
        // answers can violate the rules, so the cores are validated, and
        // if none is valid, other interpolating-unsat-core modes are tried.
        for iuc in [1, 0, 2] {
            let cores = self.interpolant_cores_with(core, iuc);
            let valid: Vec<Expr> = cores
                .into_iter()
                .filter(|c| {
                    let mut s = make_solver(self.axsys);
                    s.add(c);
                    s.check(&[]) == CheckResult::Unsat
                })
                .collect();
            if !valid.is_empty() {
                return Some(valid);
            }
            log!(1, "warning: Spacer interpolants (spacer.iuc={iuc}) do not refute the counterexample");
        }
        None
    }

    fn interpolant_cores_with(&mut self, core: &ExprSet, iuc: u32) -> Vec<Expr> {
        let cts = &self.axsys.cts;
        let fp = Fixedpoint::new();
        let mut p = Params::new();
        p.set_symbol("engine", "spacer");
        p.set_bool("xform.inline_eager", false);
        p.set_bool("xform.inline_linear", false);
        p.set_bool("spacer.iuc.old_hyp_reducer", true);
        p.set_u32("spacer.iuc", iuc);
        fp.set_params(&p);

        let core_constraints =
            |s: &BmcStep| mk_and(&s.constraints.iter().filter(|c| core.contains(*c)).cloned().collect::<Vec<_>>());

        let x0: Vec<Expr> = cts.vars().map(|v| v.current.clone()).collect();
        let sorts: Vec<Sort> = x0.iter().map(|e| e.sort()).collect();
        let p0 = FuncDecl::new_fun("p-0", &sorts, &Sort::bool());
        fp.register_relation(&p0);
        let p0_app = p0.apply(&x0);
        fp.add_rule(&Expr::forall(&x0, &p0_app), "nought");

        // relation decl -> (head relation, body constraint, inverse renaming)
        let mut body2info: HashMap<FuncDecl, (FuncDecl, Expr, Substitution)> = HashMap::new();
        let mut rels: Vec<FuncDecl> = vec![p0.clone()];
        let mut p_prev = p0;
        let mut p_last_app = p0_app;
        for (idx, step) in self.steps.iter().enumerate() {
            let i = idx + 1;
            let prev_app = p_prev.apply(&step.current_vars);
            let t = core_constraints(step);
            let head_vars = step.next_vars.clone().unwrap_or_else(|| step.current_vars.clone());
            let head_sorts: Vec<Sort> = head_vars.iter().map(|e| e.sort()).collect();
            let pi = FuncDecl::new_fun(&format!("p-{i}"), &head_sorts, &Sort::bool());
            fp.register_relation(&pi);
            let pi_app = pi.apply(&head_vars);
            let mut bound: ExprSet = step.current_vars.iter().cloned().collect();
            if let (Some(iv), Some(nv)) = (&step.input_vars, &step.next_vars) {
                bound.extend(iv.iter().cloned());
                bound.extend(nv.iter().cloned());
            }
            let bound: Vec<Expr> = bound.into_iter().collect();
            let body = crate::expr::expr_and(&prev_app, &t);
            let rule = Expr::forall(&bound, &body.implies(&pi_app));
            fp.add_rule(&rule, &format!("{} => {}", p_prev.name(), pi.name()));
            body2info.insert(p_prev.clone(), (pi.clone(), t, step.subst.inverse()));
            rels.push(pi.clone());
            p_prev = pi;
            p_last_app = pi_app;
        }
        let qvars = p_last_app.args();
        let query = Expr::exists(&qvars, &p_last_app);
        let result = fp.query(&query);
        if result != CheckResult::Unsat {
            let reason = fp.reason_unknown();
            let function = core.iter().flat_map(crate::expr::df_iter)
                .find(|e| e.is_app() && e.op() == crate::z3::Op::Uninterpreted && e.num_args() > 0);
            let detail = match function {
                Some(f) => format!("query contains user-defined function {}", f.decl().name()),
                None => "no interpolant available".to_owned(),
            };
            log!(0, "Spacer interpolation returned {result} (spacer.iuc={iuc}): {detail}");
            if !reason.is_empty() && reason != "ok" {
                log!(0, "Spacer reason: {reason}");
            }
            return Vec::new();
        }
        let answer = scrub_bit2bool(&fp.answer());
        log!(5, "fixedpoint answer:\n{answer}");

        // relation -> interpolant over the relation's argument positions
        let mut ipl: HashMap<FuncDecl, Interpolant> = HashMap::new();
        let mut actuals: Vec<FuncDecl> = Vec::new();
        for c in conjuncts(&answer) {
            if let Some(it) = Interpolant::from_answer(&c) {
                if !it.body.is_false() {
                    actuals.push(it.rel.clone());
                }
                ipl.insert(it.rel.clone(), it);
            }
        }
        // Relations missing from the answer are unconstrained (true).
        for r in &rels {
            ipl.entry(r.clone()).or_insert_with(|| Interpolant::trivial(r));
        }
        let mut ret = Vec::new();
        for rel in actuals {
            let mut cs = ExprSet::new();
            cs.extend(conjuncts(&ipl[&rel].over(cts, false)));
            if let Some((head, c, inverse)) = body2info.get(&rel) {
                cs.extend(conjuncts(&inverse.apply(c)));
                cs.extend(conjuncts(&distribute_not(&ipl[head].over(cts, true))));
                let core_expr = mk_and(&cs.into_iter().collect::<Vec<_>>());
                ret.push(core_expr);
            }
        }
        ret
    }
}

/// The solution of one uninterpreted predicate from a fixedpoint answer.
struct Interpolant {
    rel: FuncDecl,
    /// formula over de Bruijn variables
    body: Expr,
    /// the relation's arguments in the answer, usually distinct variables
    args: Vec<Expr>,
}

impl Interpolant {
    fn trivial(rel: &FuncDecl) -> Interpolant {
        Interpolant { rel: rel.clone(), body: Expr::bool_val(true), args: Vec::new() }
    }

    /// Parses `(forall (X) (= (p X) phi))`, or the degenerate forms
    /// `(forall (X) (p X))` and `(forall (X) (not (p X)))`.
    fn from_answer(e: &Expr) -> Option<Interpolant> {
        let body = if e.is_quantifier() { e.quantifier_body() } else { e.clone() };
        let (app, phi) = if body.op() == Op::Eq && body.arg(0).op() == Op::Uninterpreted {
            (body.arg(0), body.arg(1))
        } else if body.op() == Op::Uninterpreted && body.is_bool() {
            (body.clone(), Expr::bool_val(true))
        } else if body.op() == Op::Not && body.arg(0).op() == Op::Uninterpreted {
            (body.arg(0), Expr::bool_val(false))
        } else {
            log!(1, "warning: ignoring fixedpoint answer conjunct {e}");
            return None;
        };
        Some(Interpolant { rel: app.decl(), body: phi, args: app.args() })
    }

    /// The interpolant over the transition system's current (or next) state
    /// variables, which are the relation's arguments in variable order. An
    /// argument that is not a fresh variable (a repeated variable or a
    /// constant) constrains its state variable to equal it.
    fn over(&self, ts: &crate::xsys::TransitionSystem, use_next: bool) -> Expr {
        let vars: Vec<Expr> = ts.vars().map(|v| if use_next { v.next.clone() } else { v.current.clone() }).collect();
        self.over_vars(&vars)
    }

    /// The interpolant with the relation's argument positions bound to vars.
    fn over_vars(&self, vars: &[Expr]) -> Expr {
        let n = self.args.iter().filter_map(|a| a.var_index()).map(|i| i as usize + 1).max().unwrap_or(0);
        let mut to: Vec<Option<Expr>> = vec![None; n];
        let mut fresh_position = vec![false; self.args.len()];
        for (j, (a, v)) in self.args.iter().zip(vars.iter()).enumerate() {
            if let Some(i) = a.var_index() {
                if to[i as usize].is_none() {
                    to[i as usize] = Some(v.clone());
                    fresh_position[j] = true;
                }
            }
        }
        let to: Vec<Expr> = to
            .into_iter()
            .enumerate()
            .map(|(i, t)| t.unwrap_or_else(|| crate::fatal!("unbound variable {i} in interpolant")))
            .collect();
        let inst = |e: &Expr| if to.is_empty() { e.clone() } else { e.substitute_vars(&to) };
        let mut parts = vec![inst(&self.body)];
        for (j, (a, v)) in self.args.iter().zip(vars.iter()).enumerate() {
            if !fresh_position[j] {
                parts.push(v.eq_raw(&inst(a)));
            }
        }
        mk_and(&parts)
    }
}

/// Rewrites Spacer's `bit2bool` terms as extract comparisons.
fn scrub_bit2bool(e: &Expr) -> Expr {
    crate::expr::rewrite(e, |n, a| {
        if n.is_app() && n.op() == Op::Bit2Bool {
            let i = n.decl().int_param(0) as u32;
            a[0].extract(i, i).eq_raw(&Expr::bv_val_u64(1, 1))
        } else if n.is_app() && n.num_args() > 0 && !n.is_quantifier() {
            n.decl().apply(a)
        } else {
            crate::expr::rebuild(n, a)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bmc_requires_a_violation_even_with_an_empty_final_cube() {
        let cts = crate::parse(
            "(declare-fun x () Bool)
             (define-fun .x () Bool (! x :next xn))
             (define-fun .i () Bool (! x :init true))
             (define-fun .t () Bool (! true :trans true))
             (define-fun .p () Bool (! x :invar-property 0))",
        ).unwrap();
        let cfg = Config::default();
        let axsys = AbstractXsys::new(cts, &cfg);
        let mut graph = ReachabilityGraph::new();
        graph.set_init(crate::cube::TimedCube::new(Rc::new(crate::cube::Cube::new()), 0)).unwrap();
        let bmc = Bmc::new(&axsys, &cfg, &graph);
        assert_eq!(bmc.check(&mut make_solver(&axsys)), CheckResult::Unsat);
    }

    #[test]
    fn bmc_constrains_every_renamed_state_with_background() {
        use crate::cube::{Cube, TimedCube};
        use crate::model::AbstractModel;
        let cts = crate::parse(
            "(declare-fun x () Bool)
             (define-fun .x () Bool (! x :next xn))
             (define-fun .i () Bool (! true :init true))
             (define-fun .t () Bool (! true :trans true))
             (define-fun .b () Bool (! x :background true))
             (define-fun .p () Bool (! false :invar-property 0))",
        ).unwrap();
        let cfg = Config::default();
        let ax = AbstractXsys::new(cts, &cfg);
        let mut graph = ReachabilityGraph::new();
        let mut solver = make_solver(&ax);
        assert_eq!(solver.check(&[]), CheckResult::Sat);
        let model = Rc::new(AbstractModel::new(solver.model()));
        let path: Vec<_> = (0..3).map(|i| TimedCube::new(Rc::new(Cube::new()), i)).collect();
        for pair in path.windows(2) {
            graph.add_reachable(&pair[0], &pair[1], model.clone(), Default::default());
        }
        graph.set_init(path[0].clone()).unwrap();
        let bmc = Bmc::new(&ax, &cfg, &graph);
        assert_eq!(bmc.check(&mut solver), CheckResult::Sat);
        for step in &bmc.steps {
            solver.push();
            solver.add(&step.current_vars[0].not_raw());
            assert_eq!(bmc.check(&mut solver), CheckResult::Unsat);
            solver.pop();
        }
    }

    #[test]
    fn shrink_core_finds_minimal_subset() {
        let x = Expr::bv_const("x", 8);
        let c = [x.eq_raw(&Expr::bv_val_u64(1, 8)),
            Expr::bool_const("p"),
            x.eq_raw(&Expr::bv_val_u64(2, 8)),
            Expr::bool_const("q")];
        let core: ExprSet = c.iter().cloned().collect();
        let mus = shrink_core(&mut Solver::refinement(), &core);
        assert_eq!(mus.len(), 2);
        assert!(mus.contains(&c[0]) && mus.contains(&c[2]));
    }
}

#[cfg(test)]
mod interpolant_tests {
    use super::*;
    use crate::expr::{conjuncts, mk_or};

    // Two-step system over (b: Bool, x: bv8, y: bv4) with distinct roles, so a
    // wrong argument mapping would make some rule invalid.
    #[test]
    fn answer_satisfies_rules() {
        let fp = Fixedpoint::new();
        let mut p = Params::new();
        p.set_symbol("engine", "spacer");
        p.set_bool("xform.inline_eager", false);
        p.set_bool("xform.inline_linear", false);
        fp.set_params(&p);
        let sorts = [Sort::bool(), Sort::bv(8), Sort::bv(4)];
        let vars = |i: usize| -> Vec<Expr> {
            vec![Expr::bool_const(&format!("b{i}")), Expr::bv_const(&format!("x{i}"), 8), Expr::bv_const(&format!("y{i}"), 4)]
        };
        let rels: Vec<FuncDecl> = (0..3).map(|i| FuncDecl::new_fun(&format!("q-{i}"), &sorts, &Sort::bool())).collect();
        for r in &rels {
            fp.register_relation(r);
        }
        let v0 = vars(0);
        fp.add_rule(&Expr::forall(&v0, &rels[0].apply(&v0)), "r0");
        let v1 = vars(1);
        // step 1: x1 = 3, y1 = 2, b1 = true (from anything)
        let c1 = mk_and(&[
            v1[1].eq_raw(&Expr::bv_val_u64(3, 8)),
            v1[2].eq_raw(&Expr::bv_val_u64(2, 4)),
            v1[0].clone(),
        ]);
        let mut b1: Vec<Expr> = v0.clone();
        b1.extend(v1.clone());
        fp.add_rule(&Expr::forall(&b1, &crate::expr::expr_and(&rels[0].apply(&v0), &c1).implies(&rels[1].apply(&v1))), "r1");
        let v2 = vars(2);
        // step 2: bad if x = 7 or y != 2 or !b
        let c2 = mk_or(&[
            v1[1].eq_raw(&Expr::bv_val_u64(7, 8)),
            v1[2].eq_raw(&Expr::bv_val_u64(2, 4)).not_raw(),
            v1[0].not_raw(),
        ]);
        let mut b2 = v1.clone();
        b2.extend(v2.clone());
        fp.add_rule(&Expr::forall(&b2, &crate::expr::expr_and(&rels[1].apply(&v1), &c2).implies(&rels[2].apply(&v2))), "r2");
        assert_eq!(fp.query(&Expr::exists(&v2, &rels[2].apply(&v2))), CheckResult::Unsat);
        let answer = fp.answer();
        let ipl: HashMap<FuncDecl, Interpolant> = conjuncts(&answer)
            .iter()
            .filter_map(Interpolant::from_answer)
            .map(|i| (i.rel.clone(), i))
            .collect();
        let get = |r: &FuncDecl, v: &[Expr]| ipl.get(r).map(|i| i.over_vars(v)).unwrap_or_else(|| Expr::bool_val(true));
        for (k, (c, prev, next)) in [(c1, &v0, &v1), (c2, &v1, &v2)].iter().enumerate() {
            let mut s = Solver::new();
            s.add(&get(&rels[k], prev));
            s.add(c);
            s.add(&get(&rels[k + 1], next).not_raw());
            assert_eq!(s.check(&[]), CheckResult::Unsat, "rule {k} violated by answer {answer}");
        }
    }
}
