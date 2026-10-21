//! Influence traversal: finds the literals, true in a model, that justify a
//! set of target terms, following next-state variables and inputs through the
//! transition relation.

use std::collections::HashSet;

use crate::abstraction::AbstractXsys;
use crate::expr::{po_iter_ext, ExprSet};
use crate::justify::{Eval, ModelJustifier};
use crate::z3::Expr;

pub struct InfluenceTraversal<'a, M: Eval + ?Sized> {
    axsys: &'a AbstractXsys,
    justify: ModelJustifier<'a, M>,
    /// subterms already scanned for variables
    visited: HashSet<Expr>,
    pub vars_used: ExprSet,
    pub vars_defd: ExprSet,
    pub inputs_used: ExprSet,
    pub constants_used: ExprSet,
}

impl<'a, M: Eval + ?Sized> InfluenceTraversal<'a, M> {
    pub fn new(axsys: &'a AbstractXsys, model: &'a M) -> Self {
        InfluenceTraversal {
            axsys,
            justify: ModelJustifier::new(model),
            visited: HashSet::new(),
            vars_used: ExprSet::new(),
            vars_defd: ExprSet::new(),
            inputs_used: ExprSet::new(),
            constants_used: ExprSet::new(),
        }
    }

    /// Records the variables, inputs, and constants of the predicates.
    /// Next-state variables and inputs are added to `roots`.
    fn update_vars(&mut self, preds: &ExprSet, roots: &mut ExprSet) {
        let ts = &self.axsys.ts;
        for a in preds {
            for e in po_iter_ext(a, &mut self.visited) {
                if e.num_args() != 0 {
                    continue;
                }
                if let Some(v) = ts.find_var(&e) {
                    if v.next == e {
                        self.vars_defd.insert(e.clone());
                        roots.insert(e);
                    } else {
                        self.vars_used.insert(e);
                    }
                } else if ts.is_input(&e) {
                    self.inputs_used.insert(e.clone());
                    roots.insert(e);
                } else if crate::expr::is_uconstant(&e) {
                    self.constants_used.insert(e);
                }
            }
        }
    }

    /// Adds to `assumps` the predicates that justify `terms`. If the terms
    /// mention next-state variables or inputs, predicates justifying the
    /// relevant part of the transition relation are added too.
    pub fn run(&mut self, terms: &ExprSet, assumps: &mut ExprSet) {
        let mut roots = ExprSet::new();
        self.justify.compute_predicates(terms.iter(), assumps);
        let snapshot = assumps.clone();
        self.update_vars(&snapshot, &mut roots);
        if roots.is_empty() {
            return;
        }
        // T is trans_rest together with the equations; justify trans_rest
        // whole and then only the equations for variables reached.
        let rest = self.axsys.trans_rest().clone();
        self.justify.compute_predicates([&rest], assumps);
        let snapshot = assumps.clone();
        self.update_vars(&snapshot, &mut roots);

        let eqs = self.axsys.trans_equations();
        let mut rootlist: ExprSet = roots.clone();
        let mut seen: HashSet<Expr> = HashSet::new();
        while let Some(root) = rootlist.pop() {
            if !seen.insert(root.clone()) {
                continue;
            }
            if let Some(rhs) = eqs.get(&root) {
                let eq = root.eq_raw(rhs);
                let mut preds = ExprSet::new();
                self.justify.compute_predicates([&eq], &mut preds);
                self.update_vars(&preds, &mut rootlist);
                assumps.extend(preds);
            }
        }
    }
}
