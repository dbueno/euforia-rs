//! Abstract models: a solver model together with the slice of it relevant to
//! a preimage, organized as predicates and a partition of uninterpreted terms.

use indexmap::IndexMap;

use crate::abstraction::AbstractXsys;
use crate::cube::Cube;
use crate::expr::{
    df_iter, expr_distinct2, expr_eq, expr_not, is_literal, is_literal_false, is_literal_true,
    is_uninterp, po_iter, strip_negation, ExprSet,
};
use crate::justify::Eval;
use crate::xsys::TransitionSystem;
use crate::z3::{Expr, Model, Op, Sort};

/// A partition of uninterpreted terms by their value in the model.
#[derive(Clone, Default)]
pub struct UninterpretedPartition {
    /// model value -> terms with that value
    cells: IndexMap<Expr, ExprSet>,
    numerals: ExprSet,
}

impl UninterpretedPartition {
    pub fn insert(&mut self, x: &Expr, model: &Model) {
        let rep = model.eval(x, true);
        self.cells.entry(rep).or_default().insert(x.clone());
    }

    /// Whether a and b, both inserted, are in the same cell.
    pub fn same(&self, a: &Expr, b: &Expr, model: &Model) -> bool {
        model.eval(a, true) == model.eval(b, true)
    }

    /// The representative term of e's cell.
    pub fn find(&self, e: &Expr, model: &Model) -> Option<Expr> {
        self.cells.get(&model.eval(e, true)).map(|c| c[0].clone())
    }

    fn remove_if(&mut self, pred: impl Fn(&Expr) -> bool) {
        for cell in self.cells.values_mut() {
            cell.retain(|e| !pred(e));
        }
        self.cells.retain(|_, c| !c.is_empty());
    }

    /// Equalities within each cell and disequalities between the cells'
    /// representatives. Representatives are abstract constants when possible.
    pub fn as_formula(&self) -> ExprSet {
        let mut ret = ExprSet::new();
        let mut reps_by_sort: IndexMap<Sort, Vec<Expr>> = IndexMap::new();
        for elts in self.cells.values() {
            let rep = elts.iter().find(|t| self.numerals.contains(*t)).unwrap_or(&elts[0]).clone();
            reps_by_sort.entry(rep.sort()).or_default().push(rep.clone());
            let others: Vec<&Expr> = elts.iter().filter(|e| **e != rep).collect();
            for (i, cur) in others.iter().enumerate() {
                match others.get(i + 1) {
                    None => {
                        ret.insert(expr_eq(cur, &rep));
                    }
                    Some(next) => {
                        ret.insert(expr_eq(cur, next));
                    }
                }
            }
        }
        for reps in reps_by_sort.values() {
            for i in 0..reps.len() {
                for j in i + 1..reps.len() {
                    // abstract constants are distinct by axiom
                    if !self.numerals.contains(&reps[i]) || !self.numerals.contains(&reps[j]) {
                        ret.insert(expr_distinct2(&reps[i], &reps[j]));
                    }
                }
            }
        }
        ret
    }
}

pub struct AbstractModel {
    model: Model,
    /// atoms of abstract predicates, in their polarity in the model
    upreds: ExprSet,
    upart: UninterpretedPartition,
    /// other literals, in their polarity in the model
    preds: ExprSet,
    input_predicates: ExprSet,
}

impl Eval for AbstractModel {
    fn eval(&self, e: &Expr, completion: bool) -> Expr {
        self.model.eval(e, completion)
    }
}

impl AbstractModel {
    pub fn new(model: Model) -> AbstractModel {
        AbstractModel {
            model,
            upreds: ExprSet::new(),
            upart: UninterpretedPartition::default(),
            preds: ExprSet::new(),
            input_predicates: ExprSet::new(),
        }
    }

    pub fn model(&self) -> &Model {
        &self.model
    }

    pub fn eval(&self, e: &Expr, completion: bool) -> Expr {
        self.model.eval(e, completion)
    }

    /// Whether the model makes e true (with model completion).
    pub fn satisfies(&self, e: &Expr) -> bool {
        if is_literal_true(e) {
            return true;
        }
        if is_literal_false(e) {
            return false;
        }
        is_literal_true(&self.model.eval(e, true))
    }

    pub fn input_predicates(&self) -> &ExprSet {
        &self.input_predicates
    }

    pub fn add_input_predicate(&mut self, e: &Expr) {
        self.input_predicates.insert(e.clone());
    }

    /// Records every subterm of e: Boolean subterms as literals in their
    /// model polarity and uninterpreted terms in the partition.
    pub fn add(&mut self, e: &Expr, axsys: &AbstractXsys) {
        for x in df_iter(e) {
            self.visit(&x, axsys);
        }
    }

    fn visit(&mut self, e: &Expr, axsys: &AbstractXsys) {
        if e.is_bool() {
            if is_literal_true(e) {
                return;
            }
            let mut pol = self.model.eval(e, false);
            if !is_literal_true(&pol) && !is_literal_false(&pol) {
                pol = self.model.eval(e, true);
            }
            let atom = if is_literal_true(&pol) { e.clone() } else { expr_not(e) };
            let unneg = strip_negation(e);
            if unneg.is_app() && axsys.is_abstract_decl(&unneg.decl()) {
                self.upreds.insert(atom);
            } else if unneg.op() == Op::Select || is_literal(e) {
                // A Boolean read is atomic even with a compound index.
                self.preds.insert(atom);
            }
        } else if is_uninterp(e) {
            if axsys.is_numeral_constant(e) {
                self.upart.numerals.insert(e.clone());
            }
            self.upart.insert(e, &self.model);
        }
    }

    /// Projects the model onto current-state terms and writes the result as
    /// a cube.
    pub fn expand_into_cube(&self, ts: &TransitionSystem, out: &mut Cube) {
        let bad = |x: &Expr| po_iter(x).iter().any(|e| ts.is_next(e) || ts.is_input(e));
        for up in &self.upreds {
            if !bad(up) {
                out.push(up.clone(), ts.prime(up));
            }
        }
        let mut part = self.upart.clone();
        part.remove_if(bad);
        for lit in part.as_formula() {
            out.push(lit.clone(), ts.prime(&lit));
        }
        for p in &self.preds {
            if !bad(&strip_negation(p)) {
                out.push(p.clone(), ts.prime(p));
            }
        }
    }
}

impl std::fmt::Display for AbstractModel {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(f, "AbstractModel:")?;
        writeln!(f, "{} input predicates:", self.input_predicates.len())?;
        for p in &self.input_predicates {
            writeln!(f, "    {p}")?;
        }
        writeln!(f, "{} predicates:", self.upreds.len() + self.preds.len())?;
        for p in self.upreds.iter().chain(self.preds.iter()) {
            writeln!(f, "    {p}")?;
        }
        Ok(())
    }
}
