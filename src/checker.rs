//! IC3/PDR over the abstract transition system.

use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap, HashSet};
use std::rc::Rc;

use crate::abstraction::AbstractXsys;
use crate::config::Config;
use crate::cube::{Cube, TimedCube, FRAME_NULL};
use crate::expr::{expr_not, fresh_bool, mk_or, normalize, ExprSet};
use crate::influence::InfluenceTraversal;
use crate::log;
use crate::model::AbstractModel;
use crate::reach::{ReachabilityGraph, TSlice};
use crate::solver::Solver;
use crate::xsys::VarInfo;
use crate::z3::{CheckResult, Expr, Model};

/// A clause learned by refinement over (X, Y, X').
pub struct Lemma {
    pub number: u64,
    lits: BTreeSet<Expr>,
    activation: RefCell<Option<Expr>>,
}

impl Lemma {
    pub fn new(number: u64) -> Lemma {
        Lemma { number, lits: BTreeSet::new(), activation: RefCell::new(None) }
    }

    pub fn add_lit(&mut self, l: Expr, sort_cubes: bool) {
        let l = if sort_cubes { normalize(&l) } else { l };
        self.lits.insert(l);
    }

    pub fn lits(&self) -> impl Iterator<Item = &Expr> {
        self.lits.iter()
    }

    pub fn len(&self) -> usize {
        self.lits.len()
    }

    pub fn is_empty(&self) -> bool {
        self.lits.is_empty()
    }

    pub fn as_expr(&self) -> Expr {
        assert!(!self.lits.is_empty());
        mk_or(&self.lits.iter().cloned().collect::<Vec<_>>())
    }
}

#[derive(Default, Debug)]
pub struct Stats {
    pub num_backward_reach: u64,
    pub num_cti_queries: u64,
    pub num_pic_queries: u64,
    pub num_mus_queries: u64,
    pub num_propagate_queries: u64,
    pub num_added_cubes: u64,
    pub num_subsumption_blocked: u64,
    pub num_solve_relative: u64,
    pub solve_secs: f64,
    pub preimage_secs: f64,
    pub blocked_secs: f64,
    pub initial_secs: f64,
    pub bad_cube_secs: f64,
}

/// Options for a relative-induction query.
#[derive(Clone, Copy, Default)]
struct SolveParams {
    /// On SAT, compute the model and the preimage cube.
    extract_model: bool,
    /// Do not assume the negation of the target cube.
    no_ind: bool,
}

pub struct Checker<'a> {
    axsys: &'a AbstractXsys,
    cfg: &'a Config,
    pub stats: Stats,
    frames: Vec<Vec<Rc<Cube>>>,
    f_act: Vec<Expr>,
    notp_act: Expr,
    /// I, T, frames, lemmas: relative induction
    solver: Solver,
    /// frames and !P: finding bad states
    gbc: Solver,
    /// I: intersection with the initial states
    isolver: Solver,
    /// frames: blocked-cube checks
    bsolver: Solver,
    /// lemmas only, for redundancy checks
    lsolver: Option<Solver>,
    dedup_lemmas: HashSet<Expr>,
    forward_lemmas: Vec<Rc<Lemma>>,
    staged_lemmas: Vec<Rc<Lemma>>,
    last_model: Option<Rc<AbstractModel>>,
    last_slice: Option<Rc<TSlice>>,
    reach_graph: Option<ReachabilityGraph>,
    invariant_frame: Option<usize>,
    run_id: usize,
}

impl<'a> Checker<'a> {
    pub fn new(axsys: &'a AbstractXsys, cfg: &'a Config) -> Checker<'a> {
        let mk = || {
            if cfg.no_abstract_arrays {
                Solver::qfaufbv_tactic()
            } else {
                Solver::for_logic(axsys.logic)
            }
        };
        Checker {
            axsys,
            cfg,
            stats: Stats::default(),
            frames: Vec::new(),
            f_act: Vec::new(),
            notp_act: fresh_bool("boolP"),
            solver: mk(),
            gbc: mk(),
            isolver: mk(),
            bsolver: mk(),
            lsolver: None,
            dedup_lemmas: HashSet::new(),
            forward_lemmas: Vec::new(),
            staged_lemmas: Vec::new(),
            last_model: None,
            last_slice: None,
            reach_graph: None,
            invariant_frame: None,
            run_id: 0,
        }
    }

    pub fn depth(&self) -> i32 {
        self.frames.len() as i32 - 2
    }

    pub fn frame_inf(&self) -> i32 {
        self.frames.len() as i32 - 1
    }

    pub fn take_reach_graph(&mut self) -> Option<ReachabilityGraph> {
        self.reach_graph.take()
    }

    /// Returns true if an abstract counterexample was found (see
    /// `take_reach_graph`), false if the property holds.
    pub fn run(&mut self) -> bool {
        self.run_id += 1;
        if self.run_id == 1 {
            let ax = self.axsys;
            self.isolver.add(&ax.ts.init);
            let background = ax.abstract_background();
            self.isolver.add(&background);
            self.bsolver.add(&background);
            self.gbc.add(&background);
            if let Some(b) = &ax.ts.background {
                self.isolver.add(b);
                self.bsolver.add(b);
                self.gbc.add(b);
            }
            for a in ax.transition_assertions() {
                self.solver.add(&a);
            }
            self.frames.push(Vec::new()); // F_inf
            self.f_act.push(fresh_bool("bool_activate_Finf"));
            self.new_frame(); // F_0
            let f0 = self.f_act[0].clone();
            self.solver.add(&mk_or(&[f0.not_raw(), ax.ts.init.clone()]));
            self.solver.add(&mk_or(&[self.notp_act.not_raw(), expr_not(&ax.ts.property)]));
            self.gbc.add(&mk_or(&[f0.not_raw(), ax.ts.init.clone()]));
            self.gbc.add(&expr_not(&ax.ts.property));
        }
        self.reach_graph = None;
        self.flush_staged_lemmas();
        loop {
            if let Some(c) = self.get_bad_cube() {
                log!(6, "bad cube: {c}");
                let d = self.depth();
                if self.backward_reachability(TimedCube::new(Rc::new(c), d)) {
                    return true;
                }
            } else {
                self.new_frame();
                if self.propagate_blocked_cubes() {
                    return false;
                }
            }
        }
    }

    fn summarize_frames(&self) {
        if !crate::log::should_log(1) {
            return;
        }
        let mut s = String::new();
        for i in 1..self.frames.len() {
            s.push(' ');
            if i as i32 == self.frame_inf() {
                s.push_str("| ");
            }
            s.push_str(&self.frames[i].len().to_string());
        }
        log!(1, "#{} {}:{} | lemmas:{}", self.run_id, self.depth(), s, self.forward_lemmas.len());
    }

    fn new_frame(&mut self) {
        let n = self.frames.len();
        if n > 2 {
            self.summarize_frames();
        }
        self.frames.push(Vec::new());
        self.frames.swap(n, n - 1);
        self.f_act.push(fresh_bool(&format!("bool_activate_F{}", n as i64 - 1)));
        self.f_act.swap(n, n - 1);
        if n > 1 {
            let a = self.f_act[n - 2].not_raw();
            self.gbc.add(&a);
        }
    }

    fn backward_reachability(&mut self, s0: TimedCube) -> bool {
        let mut graph = ReachabilityGraph::new();
        // Pops the lowest frame first, FIFO among equal frames.
        let mut q: BinaryHeap<(Reverse<i32>, Reverse<u64>, usize)> = BinaryHeap::new();
        let mut store: Vec<TimedCube> = Vec::new();
        let mut seq = 0u64;
        let mut push = |q: &mut BinaryHeap<_>, store: &mut Vec<TimedCube>, t: TimedCube| {
            q.push((Reverse(t.frame), Reverse(seq), store.len()));
            store.push(t);
            seq += 1;
        };
        push(&mut q, &mut store, s0);
        while let Some((_, _, idx)) = q.pop() {
            self.stats.num_backward_reach += 1;
            let s = store[idx].clone();
            if s.frame == 0 {
                graph.set_init(s).unwrap_or_else(|err| crate::fatal!("{err}"));
                self.reach_graph = Some(graph);
                return true;
            }
            if self.is_blocked(&s) {
                continue;
            }
            self.stats.num_cti_queries += 1;
            let z = self.solve_relative(&s, SolveParams { extract_model: true, no_ind: false });
            if z.frame != FRAME_NULL {
                let zs = self.generalize(z);
                let mut maxframe = -1;
                for mut zgen in zs {
                    while zgen.frame < self.depth() - 1 {
                        self.stats.num_pic_queries += 1;
                        let t = self.solve_relative(&zgen.next(), SolveParams::default());
                        if t.frame == FRAME_NULL {
                            break;
                        }
                        zgen = t;
                    }
                    self.add_blocked_cube(&zgen);
                    maxframe = maxframe.max(zgen.frame);
                }
                if maxframe < self.depth() && maxframe != self.frame_inf() {
                    push(&mut q, &mut store, TimedCube { cube: s.cube.clone(), frame: maxframe + 1 });
                }
            } else {
                let mut z = TimedCube { cube: z.cube, frame: s.frame - 1 };
                if z.frame != 0 && self.check_initial(z.cube()) == CheckResult::Sat {
                    // The preimage intersects I, which can happen because
                    // of inputs. The C++ version gives up ("unknown") here;
                    // instead, treat z as initial, making the path an
                    // abstract counterexample for refinement to check.
                    log!(2, "preimage at frame {} intersects I; treating it as initial", z.frame);
                    z.frame = 0;
                }
                let model = self.last_model.take().expect("model from SAT query");
                let slice = self.last_slice.take().expect("slice from SAT query");
                graph.add_reachable(&z, &s, model, slice);
                push(&mut q, &mut store, z);
                push(&mut q, &mut store, s);
            }
        }
        false
    }

    fn generalize(&mut self, mut z: TimedCube) -> Vec<TimedCube> {
        let mut i = 0;
        while z.cube().len() > 1 && i < z.cube().len() {
            let lit = z.cube().get(i).clone();
            let t = TimedCube::new(Rc::new(z.cube().without(&lit)), z.frame);
            if self.check_initial(t.cube()) == CheckResult::Unsat {
                self.stats.num_mus_queries += 1;
                let r = self.solve_relative(&t, SolveParams::default());
                if r.frame == FRAME_NULL {
                    i += 1;
                } else {
                    z = r;
                }
            } else {
                i += 1;
            }
        }
        vec![z]
    }

    fn is_blocked(&mut self, s: &TimedCube) -> bool {
        for d in (s.frame as usize)..self.frames.len() {
            if self.frames[d].iter().any(|c| c.subsumes(s.cube())) {
                self.stats.num_subsumption_blocked += 1;
                return true;
            }
        }
        let assumps: Vec<Expr> = (0..self.f_act.len())
            .map(|i| if i >= s.frame as usize { self.f_act[i].clone() } else { self.f_act[i].not_raw() })
            .collect();
        let t0 = std::time::Instant::now();
        self.bsolver.push();
        for l in s.cube().lits() {
            self.bsolver.add(l);
        }
        let r = self.bsolver.check(&assumps);
        self.stats.blocked_secs += t0.elapsed().as_secs_f64();
        self.bsolver.pop();
        r == CheckResult::Unsat
    }

    fn check_initial(&mut self, c: &Cube) -> CheckResult {
        let t0 = std::time::Instant::now();
        self.isolver.push();
        for l in c.lits() {
            self.isolver.add(l);
        }
        let r = self.isolver.check(&[]);
        self.stats.initial_secs += t0.elapsed().as_secs_f64();
        if r == CheckResult::Unknown {
            println!("unknown");
            crate::fatal!("initial-state query returned unknown: {}", self.isolver.reason_unknown());
        }
        self.isolver.pop();
        r
    }

    fn propagate_blocked_cubes(&mut self) -> bool {
        let notp = expr_not(&self.axsys.ts.property);
        let mut k = 1;
        while (k as i32) < self.depth() {
            let fk = self.frames[k].clone();
            for cube in fk {
                self.stats.num_propagate_queries += 1;
                let s = self.solve_relative(
                    &TimedCube::new(cube.clone(), k as i32 + 1),
                    SolveParams { extract_model: false, no_ind: true },
                );
                if s.frame > 0 {
                    #[cfg(debug_assertions)]
                    self.check_propagated_cube(&s);
                    self.add_blocked_cube(&s);
                    if cube.len() == 1 && cube.get(0) == &notp && s.frame == self.depth() {
                        if self.frames[k].is_empty() {
                            self.invariant_frame = Some(k);
                            return true;
                        } else {
                            return false;
                        }
                    }
                }
            }
            if self.frames[k].is_empty() {
                self.invariant_frame = Some(k);
                return true;
            }
            k += 1;
        }
        false
    }

    #[cfg(debug_assertions)]
    fn check_propagated_cube(&self, s: &TimedCube) {
        let mut solver = Solver::new();
        solver.add(&self.axsys.abstract_background());
        if let Some(b) = &self.axsys.ts.background {
            solver.add(b);
        }
        for lemma in &self.forward_lemmas {
            solver.add(&lemma.as_expr());
        }

        solver.push();
        solver.add(&self.axsys.ts.init);
        solver.add(&s.cube().as_expr());
        match solver.check(&[]) {
            CheckResult::Sat => panic!(
                "propagated cube at F{} overlaps I: {}\n{}",
                s.frame, s.cube(), solver.model()
            ),
            CheckResult::Unknown => log!(0, "debug: cannot check initial overlap for F{}: {}", s.frame, solver.reason_unknown()),
            CheckResult::Unsat => {}
        }
        solver.pop();

        let predecessor_frame = if s.frame == self.frame_inf() { s.frame } else { s.frame - 1 };
        if predecessor_frame == 0 {
            solver.add(&self.axsys.ts.init);
        }
        for cube in self.frames[predecessor_frame as usize..].iter().flatten() {
            solver.add(&cube.negation());
        }
        for assertion in self.axsys.transition_assertions() {
            solver.add(&assertion);
        }
        solver.add(&s.cube().as_expr_next());
        match solver.check(&[]) {
            CheckResult::Sat => panic!(
                "propagated cube at F{} has a predecessor in F{predecessor_frame}: {}\n{}",
                s.frame, s.cube(), solver.model()
            ),
            CheckResult::Unknown => log!(0, "debug: cannot check predecessor for propagated cube at F{}: {}", s.frame, solver.reason_unknown()),
            CheckResult::Unsat => {}
        }
    }

    fn add_blocked_cube(&mut self, s: &TimedCube) {
        let k = s.frame.min(self.depth() + 1) as usize;
        let sc = s.cube().clone();
        for d in 1..=k {
            self.frames[d].retain(|c| !sc.subsumes(c));
        }
        self.frames[k].push(sc.clone());
        self.stats.num_added_cubes += 1;
        let clause = sc.negation();
        let f = mk_or(&[self.f_act[s.frame as usize].not_raw(), clause]);
        self.solver.add(&f);
        self.gbc.add(&f);
        self.bsolver.add(&f);
    }

    fn lemma_activations(&self) -> Vec<Expr> {
        self.forward_lemmas
            .iter()
            .map(|l| l.activation.borrow().clone().expect("lemma activation"))
            .collect()
    }

    /// Checks whether `!s & R[k-1] & T & s'` is satisfiable, where k is the
    /// frame of s. If SAT, returns a null cube (with a preimage cube if
    /// requested); if UNSAT, returns a generalized cube blocked at the frame
    /// the unsat core implies.
    fn solve_relative(&mut self, s: &TimedCube, p: SolveParams) -> TimedCube {
        self.stats.num_solve_relative += 1;
        let k = s.frame as i64;
        let mut assumps: ExprSet = ExprSet::new();
        self.solver.clear_tracked();
        assumps.insert(self.notp_act.not_raw());
        for a in self.lemma_activations() {
            assumps.insert(a);
        }
        for (i, act) in self.f_act.iter().enumerate() {
            assumps.insert(if k - 1 <= i as i64 { act.clone() } else { act.not_raw() });
        }
        self.solver.push();
        if !p.no_ind {
            self.solver.add(&s.cube().negation());
        }
        let next_lits: Vec<Expr> = s.cube().next_lits().cloned().collect();
        for nl in &next_lits {
            let b = self.solver.track(nl, "a");
            assumps.insert(b);
        }
        let assumps_v: Vec<Expr> = assumps.iter().cloned().collect();
        let t0 = std::time::Instant::now();
        let r = self.solver.check(&assumps_v);
        self.stats.solve_secs += t0.elapsed().as_secs_f64();
        log!(6, "[onestep {}] s+@F{}: {} -> {r}", self.stats.num_solve_relative, s.frame, s.cube());
        let ret = match r {
            CheckResult::Sat => {
                if p.extract_model {
                    let mut pre = Cube::new();
                    let model = self.solver.model();
                    let t0 = std::time::Instant::now();
                    self.expanded_preimage(model, s.cube(), &mut pre);
                    self.stats.preimage_secs += t0.elapsed().as_secs_f64();
                    let mut pre = pre;
                    if self.cfg.sort_cubes {
                        pre.sort();
                    }
                    TimedCube { cube: Some(Rc::new(pre)), frame: FRAME_NULL }
                } else {
                    TimedCube::null()
                }
            }
            CheckResult::Unsat => {
                let core: HashSet<Expr> = self.solver.unsat_core().into_iter().collect();
                let mut new_cube = self.generalize_with_core(&core, s.cube());
                if self.cfg.sort_cubes {
                    new_cube.sort();
                }
                let new_cube = Rc::new(new_cube);
                let mut frame = None;
                for i in (k - 1).max(0)..=self.depth() as i64 {
                    if core.contains(&self.f_act[i as usize]) {
                        frame = Some((i + 1).min(self.depth() as i64) as i32);
                        break;
                    }
                }
                TimedCube::new(new_cube, frame.unwrap_or_else(|| self.frame_inf()))
            }
            CheckResult::Unknown => {
                crate::fatal!("solver returned unknown: {}", self.solver.reason_unknown())
            }
        };
        self.solver.pop();
        ret
    }

    /// Shrinks c to the literals whose next-state versions are in the core,
    /// keeping it disjoint from the initial states.
    fn generalize_with_core(&mut self, core: &HashSet<Expr>, c: &Cube) -> Cube {
        let mut new_cube = c.clone();
        if new_cube.len() <= 1 {
            return new_cube;
        }
        let in_core = |slv: &Solver, cube: &Cube, l: &Expr| {
            let n = cube.next_of(l);
            let b = slv.tracking_bool(n).unwrap_or(n);
            core.contains(b)
        };
        let mut core_cube = Cube::new();
        for l in c.lits() {
            if in_core(&self.solver, c, l) {
                core_cube.push(l.clone(), c.next_of(l).clone());
            }
        }
        if self.check_initial(&core_cube) == CheckResult::Unsat {
            return core_cube;
        }
        let mut i = 0;
        while i < new_cube.len() {
            let elt = new_cube.get(i).clone();
            if !in_core(&self.solver, &new_cube, &elt) {
                let elt_next = new_cube.next_of(&elt).clone();
                new_cube.swap_remove(i);
                if self.check_initial(&new_cube) == CheckResult::Unsat {
                    continue;
                }
                new_cube.push(elt, elt_next);
            }
            i += 1;
        }
        new_cube
    }

    /// Finds a cube of states in the deepest frame that violates P.
    fn get_bad_cube(&mut self) -> Option<Cube> {
        let assumps: Vec<Expr> = self.f_act[self.depth() as usize..].to_vec();
        let t0 = std::time::Instant::now();
        let r = self.gbc.check(&assumps);
        self.stats.bad_cube_secs += t0.elapsed().as_secs_f64();
        match r {
            CheckResult::Sat => {}
            CheckResult::Unsat => return None,
            CheckResult::Unknown => {
                println!("unknown");
                crate::fatal!("bad-state query returned unknown: {}", self.gbc.reason_unknown());
            }
        }
        let model = self.gbc.model();
        let notp = expr_not(&self.axsys.ts.property);
        let mut lits = ExprSet::new();
        {
            let mut infl = InfluenceTraversal::new(self.axsys, &model);
            let mut t = ExprSet::new();
            t.insert(notp);
            infl.run(&t, &mut lits);
        }
        let mut c = Cube::new();
        for l in lits {
            let n = self.axsys.prime(&l);
            c.push(l, n);
        }
        if self.cfg.sort_cubes {
            c.sort();
        }
        Some(c)
    }

    /// Computes the preimage cube z of target cube s from a model of
    /// `R & T & s'`, stashing the model and T slice for the counterexample.
    fn expanded_preimage(&mut self, model: Model, s: &Cube, z: &mut Cube) {
        let ax = self.axsys;
        let mut slice = TSlice::default();
        slice.target_constraints.extend(s.next_lits().cloned());
        let mut am = AbstractModel::new(model.clone());
        let mut predicates = ExprSet::new();
        let (vars_used, constants_used) = {
            let mut infl = InfluenceTraversal::new(ax, &model);
            let targets: ExprSet = s.next_lits().cloned().collect();
            infl.run(&targets, &mut predicates);
            for lemma in &self.forward_lemmas {
                let sat_lit = lemma.lits().find(|l| am.satisfies(l)).cloned();
                match sat_lit {
                    Some(l) => {
                        let mut t = ExprSet::new();
                        t.insert(l);
                        infl.run(&t, &mut predicates);
                    }
                    None => panic!("model falsifies lemma {}", lemma.number),
                }
            }
            (infl.vars_used.clone(), infl.constants_used.clone())
        };
        for c in &constants_used {
            am.add(c, ax);
        }
        for v in &vars_used {
            am.add(v, ax);
        }
        let mut info = VarInfo::new(&ax.ts);
        for pred in predicates.iter() {
            info.reset();
            info.traverse(pred);
            if !info.inputs_used.is_empty() {
                am.add_input_predicate(pred);
            }
            am.add(pred, ax);
        }
        am.expand_into_cube(&ax.ts, z);
        self.simplify_preimage(z);
        self.last_model = Some(Rc::new(am));
        self.last_slice = Some(Rc::new(slice));
    }

    fn simplify_preimage(&self, z: &mut Cube) {
        let mut i = 0;
        while i < z.len() {
            let lit = z.get(i).clone();
            let newlit = self.axsys.simplify_preimage_lit(&lit);
            if newlit != lit {
                if newlit.is_true() {
                    z.swap_remove(i);
                    continue;
                }
                let n = self.axsys.prime(&newlit);
                z.replace_at(i, newlit, n);
            }
            i += 1;
        }
    }

    pub fn add_lemma(&mut self, l: Rc<Lemma>) {
        self.staged_lemmas.push(l);
    }

    #[cfg(debug_assertions)]
    pub(crate) fn has_new_staged_lemma(&self) -> bool {
        self.staged_lemmas.iter().any(|lemma| !self.dedup_lemmas.contains(&normalize(&lemma.as_expr())))
    }

    fn flush_staged_lemmas(&mut self) {
        let staged = std::mem::take(&mut self.staged_lemmas);
        if staged.is_empty() {
            return;
        }
        if self.cfg.check_for_redundant_lemmas {
            let all_redundant = staged.iter().all(|l| self.is_lemma_redundant(&l.as_expr()));
            assert!(!all_redundant, "all staged lemmas are redundant");
        }
        for l in staged {
            self.add_lemma_in_solver(l);
        }
    }

    fn add_lemma_in_solver(&mut self, lemma: Rc<Lemma>) {
        let e = lemma.as_expr();
        if !self.dedup_lemmas.insert(normalize(&e)) {
            return;
        }
        let act = fresh_bool(&format!("activate_lemma{}", lemma.number));
        *lemma.activation.borrow_mut() = Some(act.clone());
        self.forward_lemmas.push(lemma);
        self.solver.add(&mk_or(&[act.not_raw(), e.clone()]));
        self.gbc.add(&e);
        self.bsolver.add(&e);
        self.isolver.add(&e);
        if let Some(l) = &mut self.lsolver {
            l.add(&e);
        }
    }

    fn is_lemma_redundant(&mut self, e: &Expr) -> bool {
        if self.lsolver.is_none() {
            self.lsolver = Some(Solver::for_logic("QF_UF"));
        }
        let l = self.lsolver.as_mut().unwrap();
        l.push();
        l.add(&e.not_raw());
        let r = l.check(&[]);
        l.pop();
        r == CheckResult::Unsat
    }

    /// Adds a background assertion to all solvers.
    pub fn add_background(&mut self, e: &Expr) {
        if e.is_true() {
            return;
        }
        self.solver.add(e);
        self.gbc.add(e);
        self.bsolver.add(e);
        self.isolver.add(e);
        if let Some(l) = &mut self.lsolver {
            l.add(e);
        }
    }

    /// The clauses of the inductive invariant (after `run` returned false).
    pub fn inductive_invariant(&self) -> Vec<Expr> {
        let k = self.invariant_frame.expect("no invariant");
        self.frames[k..].iter().flatten().map(|c| c.negation()).collect()
    }

    pub fn num_lemmas(&self) -> usize {
        self.forward_lemmas.len()
    }
}

impl Cube {
    fn replace_at(&mut self, i: usize, cur: Expr, next: Expr) {
        let mut lits: Vec<(Expr, Expr)> =
            self.lits().iter().map(|l| (l.clone(), self.next_of(l).clone())).collect();
        lits[i] = (cur, next);
        let id = self.id;
        *self = Cube::new();
        self.id = id;
        for (c, n) in lits {
            self.push(c, n);
        }
    }
}
