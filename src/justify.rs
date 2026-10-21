//! Model-based justification: given a model and a formula true in it, finds
//! literals that are true in the model and suffice to make the formula true.
//!
//! The traversal prunes the formula using the model: it follows only the
//! taken branch of an if-then-else and a single falsifying (satisfying)
//! argument of a false conjunction (true disjunction).

use std::collections::{HashMap, HashSet};

use crate::expr::{expr_distinct, expr_eq, expr_not, expr_or, is_literal_false, is_literal_true, rebuild, ExprSet};
use crate::z3::{Expr, Model, Op};

/// Evaluation in a model without completion.
pub trait Eval {
    fn eval(&self, e: &Expr, completion: bool) -> Expr;
}

impl Eval for Model {
    fn eval(&self, e: &Expr, completion: bool) -> Expr {
        Model::eval(self, e, completion)
    }
}

struct StackElt {
    node: Expr,
    node_eval: Option<Expr>,
    args: Vec<(Expr, Option<Expr>)>,
    arg_index: usize,
}

pub struct ModelJustifier<'m, M: Eval + ?Sized> {
    model: &'m M,
    visited: HashSet<Expr>,
    cache: HashMap<Expr, Expr>,
}

impl<'m, M: Eval + ?Sized> ModelJustifier<'m, M> {
    pub fn new(model: &'m M) -> Self {
        ModelJustifier { model, visited: HashSet::new(), cache: HashMap::new() }
    }

    fn eval(&self, e: &Expr) -> Expr {
        self.model.eval(e, false)
    }

    /// Adds to `out` literals that justify each (Boolean) term's value.
    pub fn compute_predicates<'a>(&mut self, terms: impl IntoIterator<Item = &'a Expr>, out: &mut ExprSet) {
        for t in terms {
            let ret = self.rewrite(t, out);
            if ret.is_bool() {
                let mut v = self.eval(&ret);
                if !is_literal_true(&v) && !is_literal_false(&v) {
                    v = self.model.eval(&ret, true);
                }
                if is_literal_true(&v) {
                    out.insert(ret);
                } else {
                    out.insert(expr_not(&ret));
                }
            }
        }
    }

    fn lookup(&self, e: &Expr) -> Expr {
        self.cache
            .get(e)
            .unwrap_or_else(|| panic!("justifier: no rewrite for {e}"))
            .clone()
    }

    fn rewrite(&mut self, e: &Expr, out: &mut ExprSet) -> Expr {
        if let Some(r) = self.cache.get(e) {
            return r.clone();
        }
        let mut stack: Vec<StackElt> = Vec::new();
        if self.visited.insert(e.clone()) {
            let mut elt = StackElt { node: e.clone(), node_eval: None, args: Vec::new(), arg_index: 0 };
            self.prune_args(&mut elt);
            stack.push(elt);
            self.traverse_arg(&mut stack);
        }
        while let Some(top) = stack.pop() {
            let r = self.visit(&top, out);
            self.cache.insert(top.node.clone(), r);
            if !stack.is_empty() {
                self.traverse_arg(&mut stack);
            }
        }
        self.lookup(e)
    }

    fn traverse_arg(&mut self, stack: &mut Vec<StackElt>) {
        loop {
            let top = stack.last_mut().unwrap();
            if top.arg_index == top.args.len() {
                return;
            }
            let (arg, arg_eval) = top.args[top.arg_index].clone();
            top.arg_index += 1;
            if self.visited.insert(arg.clone()) {
                let mut elt = StackElt { node: arg, node_eval: arg_eval, args: Vec::new(), arg_index: 0 };
                self.prune_args(&mut elt);
                stack.push(elt);
            }
        }
    }

    fn prune_args(&self, elt: &mut StackElt) {
        let node = elt.node.clone();
        if !node.is_app() {
            if node.is_quantifier() {
                elt.args.push((node.quantifier_body(), None));
            }
            return;
        }
        let push_rest = |elt: &mut StackElt, start: usize| {
            for i in start..node.num_args() {
                elt.args.push((node.arg(i), None));
            }
        };
        match node.op() {
            Op::Ite => {
                let cond = node.arg(0);
                let ce = self.eval(&cond);
                elt.args.push((cond, Some(ce.clone())));
                if is_literal_true(&ce) || is_literal_false(&ce) {
                    let taken = node.arg(if is_literal_true(&ce) { 1 } else { 2 });
                    elt.args.push((taken, None));
                } else {
                    push_rest(elt, 1);
                }
            }
            op @ (Op::And | Op::Or) => {
                let single_case = |v: &Expr| if op == Op::And { is_literal_false(v) } else { is_literal_true(v) };
                if elt.node_eval.is_none() {
                    elt.node_eval = Some(self.eval(&node));
                }
                let ne = elt.node_eval.clone().unwrap();
                if is_literal_true(&ne) || is_literal_false(&ne) {
                    if single_case(&ne) {
                        for i in 0..node.num_args() {
                            let a = node.arg(i);
                            let ae = self.eval(&a);
                            if single_case(&ae) {
                                elt.args.push((a, Some(ae)));
                                break;
                            }
                        }
                        return;
                    }
                    for i in 0..node.num_args() {
                        elt.args.push((node.arg(i), Some(ne.clone())));
                    }
                } else {
                    push_rest(elt, 0);
                }
            }
            _ => push_rest(elt, 0),
        }
    }

    fn new_args(&self, e: &Expr) -> Vec<Expr> {
        e.args().iter().map(|a| self.lookup(a)).collect()
    }

    fn visit(&mut self, elt: &StackElt, out: &mut ExprSet) -> Expr {
        let e = &elt.node;
        if !e.is_app() {
            let a: Vec<Expr> = elt.args.iter().map(|(x, _)| self.lookup(x)).collect();
            return rebuild(e, &a);
        }
        match e.op() {
            Op::Not => expr_not(&self.lookup(&e.arg(0))),
            Op::Implies => {
                let r = expr_or(&expr_not(&self.lookup(&e.arg(0))), &self.lookup(&e.arg(1)));
                self.rewrite(&r, out)
            }
            Op::Ite => self.visit_ite(elt, out),
            Op::Eq => self.visit_eq(elt, out),
            Op::Distinct => self.visit_distinct(elt, out),
            op @ (Op::And | Op::Or) => {
                let ne = elt.node_eval.clone().expect("and/or evaluated during pruning");
                let single_case = |v: &Expr| if op == Op::And { is_literal_false(v) } else { is_literal_true(v) };
                if is_literal_true(&ne) || is_literal_false(&ne) {
                    if single_case(&ne) {
                        match elt.args.first() {
                            Some((a, _)) => self.lookup(a),
                            None => Expr::bool_val(op != Op::And),
                        }
                    } else {
                        let ret = self.lookup(&elt.args[0].0);
                        for (a, _) in &elt.args[1..] {
                            let na = self.lookup(a);
                            out.insert(if op == Op::And { na } else { expr_not(&na) });
                        }
                        ret
                    }
                } else {
                    rebuild(e, &self.new_args(e))
                }
            }
            Op::Iff | Op::Xor => panic!("justifier: unexpected operator in {e}"),
            _ => rebuild(e, &self.new_args(e)),
        }
    }

    fn visit_ite(&mut self, elt: &StackElt, out: &mut ExprSet) -> Expr {
        let e = &elt.node;
        if elt.args.len() == 2 {
            let cond_eval = elt.args[0].1.clone().unwrap();
            let mut pred = self.lookup(&e.arg(0));
            if is_literal_false(&cond_eval) {
                pred = expr_not(&pred);
            }
            out.insert(pred);
            self.lookup(&elt.args[1].0)
        } else {
            rebuild(e, &self.new_args(e))
        }
    }

    fn visit_eq(&mut self, elt: &StackElt, out: &mut ExprSet) -> Expr {
        let e = &elt.node;
        let lhs = self.lookup(&elt.args[0].0);
        let rhs = self.lookup(&elt.args[1].0);
        if !lhs.is_bool() {
            return expr_eq(&lhs, &rhs);
        }
        let le = self.eval(&lhs);
        let re = self.eval(&rhs);
        let ee = self.eval(e);
        let (ret, pred) = if is_literal_true(&ee) {
            if is_literal_false(&le) || is_literal_false(&re) {
                (expr_not(&lhs), Some(expr_not(&rhs)))
            } else {
                (lhs, Some(rhs))
            }
        } else if is_literal_false(&ee) {
            if is_literal_true(&le) || is_literal_false(&re) {
                (rhs, Some(lhs))
            } else if is_literal_false(&le) || is_literal_true(&re) {
                (lhs, Some(rhs))
            } else {
                panic!("justifier: equality sides evaluate to neither true nor false: {e}")
            }
        } else {
            (expr_eq(&lhs, &rhs), None)
        };
        if let Some(p) = pred {
            out.insert(p);
        }
        ret
    }

    fn visit_distinct(&mut self, elt: &StackElt, out: &mut ExprSet) -> Expr {
        let e = &elt.node;
        if !e.arg(0).is_bool() || e.num_args() != 2 {
            return expr_distinct(&self.new_args(e));
        }
        let lhs = self.lookup(&elt.args[0].0);
        let rhs = self.lookup(&elt.args[1].0);
        let le = self.eval(&lhs);
        let re = self.eval(&rhs);
        let ee = self.eval(e);
        // The returned term evaluates like e; the predicate is true.
        let (ret, pred) = if is_literal_false(&ee) {
            // lhs and rhs are equal
            if is_literal_true(&le) || is_literal_true(&re) {
                (expr_not(&lhs), rhs)
            } else {
                (lhs, expr_not(&rhs))
            }
        } else if is_literal_true(&le) || is_literal_false(&re) {
            (lhs, expr_not(&rhs))
        } else {
            (rhs, expr_not(&lhs))
        };
        out.insert(pred);
        ret
    }
}
