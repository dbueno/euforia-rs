//! The reachability graph built during backward reachability, and the
//! abstract counterexample it contains once the initial state is reached.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::cube::{Cube, TimedCube};
use crate::expr::ExprSet;
use crate::model::AbstractModel;
use crate::z3::Expr;

/// s+ and the slice of T needed to check a step's feasibility.
#[derive(Default)]
pub struct TSlice {
    pub target_constraints: ExprSet,
}

/// One state of an abstract counterexample, and the step out of it if there
/// is one.
pub struct ReachStep {
    pub state: TimedCube,
    pub next_state: Option<TimedCube>,
    /// The model from the query that found the step out of this state.
    pub step_model: Option<Rc<AbstractModel>>,
    pub slice: Option<Rc<TSlice>>,
    pub index: usize,
}

impl ReachStep {
    pub fn has_transition(&self) -> bool {
        self.next_state.is_some()
    }

    pub fn state(&self) -> &Cube {
        self.state.cube()
    }

    pub fn step_model(&self) -> &AbstractModel {
        self.step_model.as_ref().expect("step without transition")
    }

    /// Input predicates of the step; input i carries state i to i+1.
    pub fn input(&self) -> &ExprSet {
        self.step_model().input_predicates()
    }

    pub fn state_transition(&self) -> &TSlice {
        self.slice.as_ref().expect("step without transition")
    }

    pub fn state_index(&self) -> usize {
        self.index
    }

    pub fn next_state_index(&self) -> usize {
        self.index + 1
    }
}

struct Transition {
    model: Rc<AbstractModel>,
    next: TimedCube,
    slice: Rc<TSlice>,
}

pub struct ReachabilityGraph {
    /// cube id -> the step out of that cube
    transitions: HashMap<u64, Transition>,
    init: Option<TimedCube>,
    steps: Vec<ReachStep>,
}

impl Default for ReachabilityGraph {
    fn default() -> Self {
        ReachabilityGraph::new()
    }
}

impl ReachabilityGraph {
    pub fn new() -> ReachabilityGraph {
        ReachabilityGraph { transitions: HashMap::new(), init: None, steps: Vec::new() }
    }

    /// Records that cube z reaches cube s.
    pub fn add_reachable(&mut self, z: &TimedCube, s: &TimedCube, model: Rc<AbstractModel>, slice: Rc<TSlice>) {
        self.transitions
            .entry(z.cube().id)
            .or_insert(Transition { model, next: s.clone(), slice });
    }

    /// Marks i as the initial state, making the graph a counterexample.
    pub fn set_init(&mut self, i: TimedCube) {
        let mut touched = HashSet::new();
        let mut t = i.cube().id;
        touched.insert(t);
        while let Some(tr) = self.transitions.get(&t) {
            t = tr.next.cube().id;
            if !touched.insert(t) {
                break;
            }
        }
        self.transitions.retain(|k, _| touched.contains(k));
        self.init = Some(i);
        self.steps.clear();
        let mut cur = self.init.clone();
        let mut index = 0;
        while let Some(c) = cur {
            let tr = self.transitions.get(&c.cube().id);
            self.steps.push(ReachStep {
                state: c.clone(),
                next_state: tr.map(|t| t.next.clone()),
                step_model: tr.map(|t| t.model.clone()),
                slice: tr.map(|t| t.slice.clone()),
                index,
            });
            index += 1;
            cur = tr.map(|t| t.next.clone());
            if index > touched.len() {
                break;
            }
        }
    }

    pub fn has_init(&self) -> bool {
        self.init.is_some()
    }

    pub fn init(&self) -> &Cube {
        self.init.as_ref().unwrap().cube()
    }

    /// The counterexample steps, starting from the initial state.
    pub fn steps(&self) -> &[ReachStep] {
        &self.steps
    }

    pub fn cx_length(&self) -> usize {
        self.steps.len()
    }
}

/// Renames a 0-ary term to its copy at step i, `name-i`.
pub fn step_var(i: usize, e: &Expr) -> Expr {
    Expr::constant(&format!("{}-{}", e.name(), i), &e.sort())
}
