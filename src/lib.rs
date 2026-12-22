//! euforia: a model checker for VMT transition systems over bit-vectors and
//! arrays, using IC3 over an EUF abstraction with lazy refinement.
//!
//! This is a Rust port of the C++ euforia by Denis Bueno.

pub mod abstraction;
pub mod checker;
pub mod config;
pub mod cube;
pub mod expr;
pub mod influence;
pub mod justify;
#[macro_use]
pub mod log;
pub mod marco;
pub mod model;
pub mod reach;
pub mod refine;
pub mod solver;
pub mod vmt;
pub mod xsys;
pub mod z3;

use abstraction::AbstractXsys;
use checker::Checker;
use config::Config;
use expr::{expr_not, mk_and};
use refine::{Counterexample, Refiner};
use solver::Solver;
use xsys::TransitionSystem;
use z3::{CheckResult, Expr};

/// Exit code for fatal errors and inconclusive results.
pub const FATAL_EXIT_CODE: i32 = 42;

pub enum Verdict {
    /// The property holds; the clauses of an inductive invariant over the
    /// concrete state variables (which, with the property, is inductive).
    Safe { invariant: Vec<Expr> },
    /// The property fails.
    Unsafe(Counterexample),
}

pub struct Outcome {
    pub verdict: Verdict,
    pub num_refinements: u64,
    pub num_lemmas: usize,
}

/// Sets the Z3 global parameters euforia runs with. Call before any other
/// Z3 use on the thread.
pub fn init_z3() {
    z3::set_global_param("pp.max_width", "150");
    z3::set_global_param("pp.max_ribbon", "150");
    z3::set_global_param("auto_config", "false");
    z3::set_global_param("model", "true");
    z3::set_global_param("proof", "false");
    z3::set_global_param("unsat_core", "true");
}

/// Parses a VMT file's contents into a concrete transition system.
pub fn parse(src: &str) -> Result<TransitionSystem, vmt::ParseError> {
    Ok(TransitionSystem::from_vmt(vmt::parse_vmt(src)?))
}

/// Model checks the property of `cts`.
pub fn check(cts: TransitionSystem, cfg: &Config) -> Outcome {
    try_check(cts, cfg).expect("invalid transition system")
}

/// Like check, returning input validation errors to programmatic callers.
pub fn try_check(mut cts: TransitionSystem, cfg: &Config) -> Result<Outcome, String> {
    cts.validate_state_predicate(&cts.property)?;
    cts.prepare();
    // Refinement uses B as a permanent assertion. If B alone is
    // inconsistent, there are no states and no assumption core to shrink.
    if let Some(background) = &cts.background {
        let mut solver = Solver::refinement();
        solver.try_add(background)?;
        match solver.check(&[]) {
            CheckResult::Unsat => {
                log!(1, "inconsistent background: no permitted states");
                return Ok(Outcome {
                    verdict: Verdict::Safe { invariant: Vec::new() },
                    num_refinements: 0,
                    num_lemmas: 0,
                });
            }
            CheckResult::Unknown => return Err(format!("background consistency unknown: {}", solver.reason_unknown())),
            CheckResult::Sat => {}
        }
    }
    Ok(check_prepared(cts, cfg))
}

fn check_prepared(cts: TransitionSystem, cfg: &Config) -> Outcome {
    let axsys = AbstractXsys::new(cts, cfg);
    log!(1, "abstract system: {} state vars, {} inputs, {} equations", axsys.ts.num_vars(), axsys.ts.num_inputs(), axsys.trans_equations().len());
    let mut chk = Checker::new(&axsys, cfg);
    let mut refiner = Refiner::new(&axsys, cfg);
    let mut num_refinements = 0;
    loop {
        let done = !chk.run();
        log!(1, "checker stats: {:?}", chk.stats);
        log!(1, "refiner stats: {:?}", refiner.stats);
        if !done {
            let g = chk.take_reach_graph().expect("counterexample graph");
            if let Some(cx) = refiner.refine(&g, &mut chk) {
                return Outcome { verdict: Verdict::Unsafe(cx), num_refinements, num_lemmas: chk.num_lemmas() };
            }
            num_refinements += 1;
            // Refinement may introduce new abstract constants.
            chk.add_background(&axsys.abstract_background());
        } else {
            let invariant = chk.inductive_invariant().iter().map(|c| axsys.concretize(c)).collect();
            return Outcome { verdict: Verdict::Safe { invariant }, num_refinements, num_lemmas: chk.num_lemmas() };
        }
    }
}

/// Checks that `property & invariant` holds initially and is preserved by
/// transitions between states satisfying the background assertion.
/// Returns a description of the first failed check.
pub fn verify_invariant(cts: &TransitionSystem, invariant: &[Expr]) -> Result<(), String> {
    cts.require_prepared()?;
    cts.validate_state_predicate(&cts.property)?;
    for clause in invariant {
        cts.validate_state_predicate(clause)?;
    }
    let mut inv_parts = invariant.to_vec();
    inv_parts.push(cts.property.clone());
    let inv = mk_and(&inv_parts);
    let mut s = Solver::for_logic("QF_ABV");
    if let Some(b) = &cts.background {
        s.add(b);
    }
    s.push();
    s.add(&cts.init);
    s.add(&expr_not(&inv));
    match s.check(&[]) {
        CheckResult::Unsat => {}
        r => return Err(format!("initiation check (I & !Inv) is {r}")),
    }
    s.pop();
    s.add(&inv);
    s.add(&cts.trans);
    if let Some(b) = &cts.background {
        s.add(&cts.prime(b));
    }
    s.add(&expr_not(&cts.prime(&inv)));
    match s.check(&[]) {
        CheckResult::Unsat => Ok(()),
        r => Err(format!("consecution check (Inv & T & !Inv') is {r}")),
    }
}
