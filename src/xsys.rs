//! Transition systems: state variables, inputs, and the init, transition, and
//! property formulas.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::expr::{is_term0, is_uconstant, is_value, po_iter, ExprSet, Substitution};
use crate::vmt::Vmt;
use crate::z3::Expr;

pub(crate) fn validate_state_predicate(e: &Expr, is_current: impl Fn(&Expr) -> bool) -> Result<(), String> {
    if !e.is_bool() {
        return Err(format!("expected a Boolean state predicate, got {e}"));
    }
    for term in po_iter(e) {
        if term.is_quantifier() || term.var_index().is_some() || (term.is_const() && !is_current(&term)) {
            return Err(format!("expected a state predicate, found non-state term {term}"));
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub struct StateVar {
    pub name: String,
    pub current: Expr,
    pub next: Expr,
}

/// A transition system over current-state variables X, inputs Y, and
/// next-state variables X'. Variables and inputs are kept ordered by name.
#[derive(Clone)]
pub struct TransitionSystem {
    pub init: Expr,
    pub trans: Expr,
    pub property: Expr,
    /// Background assertion from the VMT file, if any.
    pub background: Option<Expr>,
    vars: BTreeMap<String, StateVar>,
    inputs: BTreeMap<String, Expr>,
    expr2var: HashMap<Expr, String>,
    input_set: HashSet<Expr>,
    prime: Substitution,
    unprime: Substitution,
    vars_changed: bool,
}

impl TransitionSystem {
    pub fn new(init: Expr, trans: Expr, property: Expr, background: Option<Expr>) -> TransitionSystem {
        TransitionSystem {
            init,
            trans,
            property,
            background,
            vars: BTreeMap::new(),
            inputs: BTreeMap::new(),
            expr2var: HashMap::new(),
            input_set: HashSet::new(),
            prime: Substitution::new(),
            unprime: Substitution::new(),
            vars_changed: true,
        }
    }

    /// Builds the concrete system from a parsed VMT file. Every constant in
    /// the init, transition, or property formula that is not a state
    /// variable is an input.
    pub fn from_vmt(vmt: Vmt) -> TransitionSystem {
        let mut ts = TransitionSystem::new(vmt.init, vmt.trans, vmt.property, vmt.background);
        for (cur, next) in vmt.state_vars {
            ts.add_var(StateVar { name: cur.name(), current: cur, next });
        }
        for f in [ts.init.clone(), ts.trans.clone(), ts.property.clone()] {
            for e in po_iter(&f) {
                if e.num_args() == 0 && e.is_app() && !is_value(&e) && ts.find_var(&e).is_none() && !ts.is_input(&e) {
                    ts.add_input(&e);
                }
            }
        }
        ts.prepare();
        ts
    }

    pub fn add_var(&mut self, v: StateVar) {
        assert!(
            !self.vars.contains_key(&v.name)
                && !self.expr2var.contains_key(&v.current)
                && !self.expr2var.contains_key(&v.next),
            "duplicate state var: {}",
            v.name
        );
        self.expr2var.insert(v.current.clone(), v.name.clone());
        self.expr2var.insert(v.next.clone(), v.name.clone());
        self.vars.insert(v.name.clone(), v);
        self.vars_changed = true;
    }

    pub fn delete_var(&mut self, name: &str) {
        if let Some(v) = self.vars.remove(name) {
            self.expr2var.remove(&v.current);
            self.expr2var.remove(&v.next);
        }
        self.vars_changed = true;
    }

    pub fn add_input(&mut self, e: &Expr) {
        if self.input_set.insert(e.clone()) {
            self.inputs.insert(e.name(), e.clone());
        }
    }

    pub fn delete_input(&mut self, name: &str) {
        if let Some(e) = self.inputs.remove(name) {
            self.input_set.remove(&e);
        }
    }

    pub(crate) fn replace_input(&mut self, old: &Expr, new: Expr) {
        let slot = self.inputs.get_mut(&old.name()).expect("input to replace");
        assert_eq!(slot, old);
        self.input_set.remove(old);
        self.input_set.insert(new.clone());
        *slot = new;
    }

    pub fn find_var(&self, e: &Expr) -> Option<&StateVar> {
        self.expr2var.get(e).and_then(|n| self.vars.get(n))
    }

    pub fn is_current(&self, e: &Expr) -> bool {
        self.find_var(e).is_some_and(|v| &v.current == e)
    }

    pub fn is_next(&self, e: &Expr) -> bool {
        self.find_var(e).is_some_and(|v| &v.next == e)
    }

    pub fn is_input(&self, e: &Expr) -> bool {
        self.input_set.contains(e)
    }

    pub fn vars(&self) -> impl Iterator<Item = &StateVar> {
        self.vars.values()
    }

    pub fn inputs(&self) -> impl Iterator<Item = &Expr> {
        self.inputs.values()
    }

    pub fn num_vars(&self) -> usize {
        self.vars.len()
    }

    pub fn num_inputs(&self) -> usize {
        self.inputs.len()
    }

    pub(crate) fn require_prepared(&self) -> Result<(), String> {
        if self.vars_changed {
            return Err("state variables changed, call prepare() before priming".into());
        }
        Ok(())
    }

    pub(crate) fn validate_state_predicate(&self, e: &Expr) -> Result<(), String> {
        validate_state_predicate(e, |term| self.is_current(term))
    }

    /// Recomputes the priming substitutions after variables changed.
    pub fn prepare(&mut self) {
        if self.vars_changed {
            self.prime = Substitution::new();
            self.unprime = Substitution::new();
            for v in self.vars.values() {
                self.prime.add(&v.current, &v.next);
                self.unprime.add(&v.next, &v.current);
            }
            self.vars_changed = false;
        }
    }

    /// Replaces every current-state variable with its next-state version.
    pub fn prime(&self, e: &Expr) -> Expr {
        self.require_prepared().expect("stale state substitution");
        self.prime.apply(e)
    }

    /// Replaces every next-state variable with its current-state version.
    pub fn unprime(&self, e: &Expr) -> Expr {
        self.require_prepared().expect("stale state substitution");
        self.unprime.apply(e)
    }

    /// Whether e is a formula over (X, Y, X'), possibly with uninterpreted
    /// constants.
    pub fn is_trans_formula(&self, e: &Expr) -> bool {
        po_iter(e).iter().all(|x| {
            !(x.is_const() || x.num_args() == 0)
                || self.find_var(x).is_some()
                || self.is_input(x)
                || is_term0(x)
                || x.is_numeral()
                || x.is_true()
                || x.is_false()
        })
    }
}

/// Collects the state variables, inputs, and abstract constants that occur in
/// expressions.
pub struct VarInfo<'a> {
    ts: &'a TransitionSystem,
    pub vars_used: ExprSet,
    pub vars_defd: ExprSet,
    pub inputs_used: ExprSet,
    pub constants_used: ExprSet,
}

impl<'a> VarInfo<'a> {
    pub fn new(ts: &'a TransitionSystem) -> VarInfo<'a> {
        VarInfo {
            ts,
            vars_used: ExprSet::new(),
            vars_defd: ExprSet::new(),
            inputs_used: ExprSet::new(),
            constants_used: ExprSet::new(),
        }
    }

    pub fn reset(&mut self) {
        self.vars_used.clear();
        self.vars_defd.clear();
        self.inputs_used.clear();
        self.constants_used.clear();
    }

    pub fn traverse(&mut self, e: &Expr) {
        for x in po_iter(e) {
            if let Some(v) = self.ts.find_var(&x) {
                if x == v.current {
                    self.vars_used.insert(x);
                } else {
                    self.vars_defd.insert(x);
                }
            } else if self.ts.is_input(&x) {
                self.inputs_used.insert(x);
            } else if is_uconstant(&x) {
                self.constants_used.insert(x);
            }
        }
    }
}
