//! Solver wrapper with assertion tracking for unsat cores.

use std::collections::HashMap;

use crate::expr::fresh_bool;
use crate::z3::{CheckResult, Expr, Model, Params, RawSolver, Tactic};

#[derive(Default, Clone)]
struct Tracking {
    /// tracking Boolean -> tracked formula
    tracked: HashMap<Expr, Expr>,
    /// tracked formula -> tracking Boolean
    tracking_bools: HashMap<Expr, Expr>,
}

pub struct Solver {
    raw: RawSolver,
    tracking: Tracking,
    scopes: Vec<Tracking>,
    pub num_solve_calls: u64,
}

impl Solver {
    fn wrap(raw: RawSolver) -> Solver {
        Solver { raw, tracking: Tracking::default(), scopes: Vec::new(), num_solve_calls: 0 }
    }

    pub fn for_logic(logic: &str) -> Solver {
        Solver::wrap(RawSolver::for_logic(logic))
    }

    pub fn new() -> Solver {
        Solver::wrap(RawSolver::new())
    }

    /// The solver configuration used for concrete refinement queries:
    /// simplify, solve-eqs, then smt, with relevancy off.
    pub fn refinement() -> Solver {
        let t = Tactic::new("simplify").and_then(&Tactic::new("solve-eqs")).and_then(&Tactic::new("smt"));
        let raw = RawSolver::from_tactic(&t);
        let mut p = Params::new();
        p.set_bool("auto_config", true);
        p.set_u32("relevancy", 0);
        p.set_bool("model", true);
        p.set_bool("proof", false);
        p.set_bool("unsat_core", true);
        raw.set_params(&p);
        Solver::wrap(raw)
    }

    /// The abstract checker's solver when arrays are not abstracted.
    pub fn qfaufbv_tactic() -> Solver {
        let t = Tactic::new("simplify").and_then(&Tactic::new("solve-eqs")).and_then(&Tactic::new("qfaufbv"));
        let raw = RawSolver::from_tactic(&t);
        let mut p = Params::new();
        p.set_u32("relevancy", 0);
        raw.set_params(&p);
        Solver::wrap(raw)
    }

    pub fn set_params(&self, p: &Params) {
        self.raw.set_params(p);
    }

    pub fn push(&mut self) {
        self.raw.push();
        self.scopes.push(self.tracking.clone());
    }

    pub fn pop(&mut self) {
        self.tracking = self.scopes.pop().expect("solver scope underflow");
        self.raw.pop();
    }

    pub fn add(&mut self, e: &Expr) {
        self.raw.add(e);
    }

    pub fn try_add(&mut self, e: &Expr) -> Result<(), String> {
        self.raw.try_add(e)
    }

    pub fn check(&mut self, assumptions: &[Expr]) -> CheckResult {
        self.num_solve_calls += 1;
        self.raw.check(assumptions)
    }

    pub fn model(&self) -> Model {
        self.raw.model()
    }

    pub fn unsat_core(&self) -> Vec<Expr> {
        self.raw.unsat_core()
    }

    /// The formulas behind the tracking Booleans in the unsat core.
    pub fn unsat_core_reasons(&self) -> Vec<Expr> {
        self.unsat_core()
            .into_iter()
            .map(|b| self.tracking.tracked.get(&b).cloned().unwrap_or(b))
            .collect()
    }

    pub fn assertions(&self) -> Vec<Expr> {
        self.raw.assertions()
    }

    pub fn reason_unknown(&self) -> String {
        self.raw.reason_unknown()
    }

    pub fn to_smt2(&self) -> String {
        self.raw.to_smt2()
    }

    /// Asserts `b => e` for a fresh Boolean b and returns b. A Boolean
    /// constant is its own tracker.
    pub fn track(&mut self, e: &Expr, prefix: &str) -> Expr {
        if e.is_bool() && e.num_args() == 0 {
            return e.clone();
        }
        let b = fresh_bool(prefix);
        self.add(&b.implies(e));
        self.tracking.tracked.insert(b.clone(), e.clone());
        self.tracking.tracking_bools.insert(e.clone(), b.clone());
        b
    }

    pub fn tracking_bool(&self, e: &Expr) -> Option<&Expr> {
        self.tracking.tracking_bools.get(e)
    }

    pub fn clear_tracked(&mut self) {
        self.tracking.tracked.clear();
        self.tracking.tracking_bools.clear();
    }
}

impl Default for Solver {
    fn default() -> Self {
        Solver::new()
    }
}
