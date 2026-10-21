//! Cubes (conjunctions of literals) and cubes tagged with a frame.

use std::fmt;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::expr::{expr_not, mk_and, mk_or, ExprMap};
use crate::z3::Expr;

static CUBE_COUNTER: AtomicU64 = AtomicU64::new(0);

fn next_id() -> u64 {
    CUBE_COUNTER.fetch_add(1, Ordering::Relaxed)
}

/// A conjunction of literals, each paired with its next-state version.
pub struct Cube {
    lits: Vec<Expr>,
    next: ExprMap<Expr>,
    pub id: u64,
}

impl Clone for Cube {
    fn clone(&self) -> Cube {
        Cube { lits: self.lits.clone(), next: self.next.clone(), id: next_id() }
    }
}

impl Default for Cube {
    fn default() -> Self {
        Cube::new()
    }
}

impl Cube {
    pub fn new() -> Cube {
        Cube { lits: Vec::new(), next: ExprMap::new(), id: next_id() }
    }

    /// A copy without the given literal.
    pub fn without(&self, lit: &Expr) -> Cube {
        let mut next = self.next.clone();
        next.shift_remove(lit);
        Cube { lits: self.lits.iter().filter(|l| *l != lit).cloned().collect(), next, id: next_id() }
    }

    pub fn len(&self) -> usize {
        self.lits.len()
    }

    pub fn is_empty(&self) -> bool {
        self.lits.is_empty()
    }

    pub fn lits(&self) -> &[Expr] {
        &self.lits
    }

    pub fn get(&self, i: usize) -> &Expr {
        &self.lits[i]
    }

    pub fn contains(&self, l: &Expr) -> bool {
        self.next.contains_key(l)
    }

    pub fn next_of(&self, l: &Expr) -> &Expr {
        &self.next[l]
    }

    /// Next-state versions of the literals, in literal order.
    pub fn next_lits(&self) -> impl Iterator<Item = &Expr> {
        self.lits.iter().map(move |l| &self.next[l])
    }

    /// Adds literal c with next-state version n, unless already present or
    /// trivially true.
    pub fn push(&mut self, c: Expr, n: Expr) {
        if !self.contains(&c) && !c.is_true() {
            self.next.insert(c.clone(), n);
            self.lits.push(c);
        }
    }

    /// Removes the i-th literal, moving the last literal into its place.
    pub fn swap_remove(&mut self, i: usize) -> Expr {
        let l = self.lits.swap_remove(i);
        self.next.shift_remove(&l);
        l
    }

    pub fn subsumes(&self, other: &Cube) -> bool {
        self.lits.iter().all(|l| other.contains(l))
    }

    pub fn as_expr(&self) -> Expr {
        mk_and(&self.lits)
    }

    pub fn as_expr_next(&self) -> Expr {
        let v: Vec<Expr> = self.next_lits().cloned().collect();
        mk_and(&v)
    }

    /// The clause that is the negation of this cube.
    pub fn negation(&self) -> Expr {
        assert!(!self.lits.is_empty(), "negation of empty cube");
        let v: Vec<Expr> = self.lits.iter().map(expr_not).collect();
        mk_or(&v)
    }

    /// Stable sort of the literals by hash, for determinism.
    pub fn sort(&mut self) {
        self.lits.sort_by_key(|l| l.hash32());
    }
}

impl PartialEq for Cube {
    fn eq(&self, o: &Cube) -> bool {
        self.lits == o.lits
    }
}

impl fmt::Display for Cube {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "cube<{}>[{}]{{ ", self.id, self.len())?;
        for (i, l) in self.lits.iter().enumerate() {
            if i > 0 {
                write!(f, " <&> ")?;
            }
            write!(f, "{l}")?;
        }
        write!(f, " }}")
    }
}

pub const FRAME_NULL: i32 = -1;

/// A cube at a frame. A null cube with frame `FRAME_NULL` is the result of a
/// satisfiable relative-induction query without a model.
#[derive(Clone)]
pub struct TimedCube {
    pub cube: Option<Rc<Cube>>,
    pub frame: i32,
}

impl TimedCube {
    pub fn new(cube: Rc<Cube>, frame: i32) -> TimedCube {
        TimedCube { cube: Some(cube), frame }
    }

    pub fn null() -> TimedCube {
        TimedCube { cube: None, frame: FRAME_NULL }
    }

    pub fn cube(&self) -> &Rc<Cube> {
        self.cube.as_ref().expect("timed cube without a cube")
    }

    /// The same cube one frame later.
    pub fn next(&self) -> TimedCube {
        TimedCube { cube: self.cube.clone(), frame: self.frame + 1 }
    }
}

impl fmt::Display for TimedCube {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.cube {
            Some(c) => write!(f, "tcube@frame{} {}", self.frame, c),
            None => write!(f, "tcube@frame{} null", self.frame),
        }
    }
}
