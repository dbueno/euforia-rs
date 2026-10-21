//! Enumeration of minimal unsatisfiable subsets (MUSes) and maximal
//! satisfiable subsets (MSSes) with the MARCO algorithm of Liffiton and
//! Malik ("Enumerating Infeasibility: Finding Multiple MUSes Quickly",
//! CPAIOR 2013), following z3's examples/python/mus/marco.py.
//!
//! A map solver over one Boolean per constraint proposes seeds (subsets) not
//! yet covered by a found MUS or MSS. A satisfiable seed is grown to an MSS
//! and everything below it is blocked; an unsatisfiable seed is shrunk to a
//! MUS and everything above it is blocked.

use std::collections::HashMap;

use crate::expr::{fresh_bool, mk_or};
use crate::solver::Solver;
use crate::z3::{CheckResult, Expr, RawSolver};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Mus,
    Mss,
}

/// Checks subsets of a fixed list of constraints.
struct SubsetSolver<'s> {
    solver: &'s mut Solver,
    constraints: Vec<Expr>,
    vars: Vec<Expr>,
    index_of: HashMap<Expr, usize>,
}

impl<'s> SubsetSolver<'s> {
    fn new(solver: &'s mut Solver, constraints: Vec<Expr>) -> SubsetSolver<'s> {
        let mut vars = Vec::new();
        let mut index_of = HashMap::new();
        for (i, c) in constraints.iter().enumerate() {
            let b = fresh_bool("marco");
            solver.add(&b.implies(c));
            index_of.insert(b.clone(), i);
            vars.push(b);
        }
        SubsetSolver { solver, constraints, vars, index_of }
    }

    fn check(&mut self, seed: &[usize]) -> bool {
        let a: Vec<Expr> = seed.iter().map(|&i| self.vars[i].clone()).collect();
        match self.solver.check(&a) {
            CheckResult::Sat => true,
            CheckResult::Unsat => false,
            CheckResult::Unknown => crate::fatal!("MUS extraction query returned unknown"),
        }
    }

    fn seed_from_core(&self) -> Vec<usize> {
        let mut s: Vec<usize> =
            self.solver.unsat_core().iter().filter_map(|b| self.index_of.get(b).copied()).collect();
        s.sort_unstable();
        s
    }

    /// Removes constraints one at a time, keeping the subset unsatisfiable
    /// and jumping to the unsat core whenever possible.
    fn shrink(&mut self, seed: &[usize]) -> Vec<usize> {
        let mut current = seed.to_vec();
        for &i in seed {
            let Some(pos) = current.iter().position(|&c| c == i) else { continue };
            current.remove(pos);
            if !self.check(&current) {
                current = self.seed_from_core();
            } else {
                current.insert(pos, i);
            }
        }
        current
    }

    /// Adds constraints one at a time while the subset stays satisfiable.
    fn grow(&mut self, seed: &[usize]) -> Vec<usize> {
        let mut current = seed.to_vec();
        for i in 0..self.constraints.len() {
            if seed.contains(&i) {
                continue;
            }
            current.push(i);
            if !self.check(&current) {
                current.pop();
            }
        }
        current
    }
}

/// Proposes seeds: subsets of constraint indices.
struct MapSolver {
    solver: RawSolver,
    vars: Vec<Expr>,
}

impl MapSolver {
    fn new(n: usize) -> MapSolver {
        MapSolver { solver: RawSolver::new(), vars: (0..n).map(|_| fresh_bool("marco_map")).collect() }
    }

    fn next_seed(&self) -> Option<Vec<usize>> {
        if self.solver.check(&[]) == CheckResult::Unsat {
            return None;
        }
        let m = self.solver.model();
        Some((0..self.vars.len()).filter(|&i| !m.eval(&self.vars[i], false).is_false()).collect())
    }

    /// Blocks the given set and all its subsets.
    fn block_down(&self, from: &[usize]) {
        let comp: Vec<Expr> =
            (0..self.vars.len()).filter(|i| !from.contains(i)).map(|i| self.vars[i].clone()).collect();
        self.solver.add(&mk_or(&comp));
    }

    /// Blocks the given set and all its supersets.
    fn block_up(&self, from: &[usize]) {
        let v: Vec<Expr> = from.iter().map(|&i| self.vars[i].not_raw()).collect();
        self.solver.add(&mk_or(&v));
    }
}

pub struct MarcoEnumerator<'s> {
    subset: SubsetSolver<'s>,
    map: MapSolver,
}

impl<'s> MarcoEnumerator<'s> {
    /// Enumerates over `constraints`; `solver` is used to check subsets and
    /// may hold background assertions.
    pub fn new(solver: &'s mut Solver, constraints: Vec<Expr>) -> MarcoEnumerator<'s> {
        let n = constraints.len();
        MarcoEnumerator { subset: SubsetSolver::new(solver, constraints), map: MapSolver::new(n) }
    }
}

impl Iterator for MarcoEnumerator<'_> {
    type Item = (Kind, Vec<Expr>);

    fn next(&mut self) -> Option<(Kind, Vec<Expr>)> {
        let seed = self.map.next_seed()?;
        let to_exprs = |s: &SubsetSolver, ix: &[usize]| ix.iter().map(|&i| s.constraints[i].clone()).collect();
        if self.subset.check(&seed) {
            let mss = self.subset.grow(&seed);
            self.map.block_down(&mss);
            Some((Kind::Mss, to_exprs(&self.subset, &mss)))
        } else {
            let mus = self.subset.shrink(&seed);
            self.map.block_up(&mus);
            Some((Kind::Mus, to_exprs(&self.subset, &mus)))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Ported from euforia's tests/testmarco.
    #[test]
    fn enumerates_all_muses_and_msses() {
        let src = "(declare-const x Real) (declare-const y Real)
            (assert (> x 2.0)) (assert (< x 1.0)) (assert (< x 0.0))
            (assert (or (> (+ x y) 0.0) (< y 0.0)))
            (assert (or (>= y 0.0) (>= x 0.0)))
            (assert (or (< y 0.0) (< x 0.0)))
            (assert (or (> y 0.0) (< x 0.0)))";
        let constraints = crate::z3::parse_smtlib2(src).unwrap();
        assert_eq!(constraints.len(), 7);
        let mut s = Solver::new();
        let all: Vec<(Kind, Vec<Expr>)> = MarcoEnumerator::new(&mut s, constraints).take(10).collect();
        assert_eq!(all.len(), 6, "expected 6 subsets");
        assert!(all.iter().any(|(k, _)| *k == Kind::Mus));
        assert!(all.iter().any(|(k, _)| *k == Kind::Mss));
    }
}
