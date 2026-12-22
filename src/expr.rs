//! Expression utilities: simplifying constructors, classification predicates,
//! traversals, and generic rewriting.

use std::collections::HashMap;

use indexmap::{IndexMap, IndexSet};

use crate::z3::{Expr, FuncDecl, Op, Sort, SortKind};

/// Insertion-ordered set of expressions. Insertion order keeps runs
/// deterministic.
pub type ExprSet = IndexSet<Expr>;
pub type ExprMap<V> = IndexMap<Expr, V>;

pub const UNINTERPRETED_BV_SORT_NAME: &str = "UBV";
pub const UNINTERPRETED_ARRAY_SORT_NAME: &str = "UA";

//^----------------------------------------------------------------------------^
// classification

pub fn is_literal_true(e: &Expr) -> bool {
    e.op() == Op::True
}

pub fn is_literal_false(e: &Expr) -> bool {
    e.op() == Op::False
}

pub fn is_not(e: &Expr) -> bool {
    e.op() == Op::Not
}

pub fn is_eq(e: &Expr) -> bool {
    e.op() == Op::Eq
}

pub fn is_distinct(e: &Expr) -> bool {
    e.op() == Op::Distinct
}

pub fn is_and(e: &Expr) -> bool {
    e.op() == Op::And
}

pub fn is_or(e: &Expr) -> bool {
    e.op() == Op::Or
}

/// Whether e's sort is uninterpreted (an abstracted bit-vector or array).
pub fn is_uninterp(e: &Expr) -> bool {
    e.sort_kind_raw() == 0
}

/// An uninterpreted function returning an abstract bit-vector.
pub fn is_ufunction_decl(d: &FuncDecl) -> bool {
    d.op() == Op::Uninterpreted
        && d.arity() > 0
        && d.range().name().starts_with(UNINTERPRETED_BV_SORT_NAME)
}

pub fn is_ufunction(e: &Expr) -> bool {
    e.is_app() && is_ufunction_decl(&e.decl())
}

/// An uninterpreted predicate over at least one abstract bit-vector.
pub fn is_upredicate_decl(d: &FuncDecl) -> bool {
    if d.op() == Op::Uninterpreted && d.range().is_bool() && d.arity() > 0 {
        (0..d.arity()).any(|i| d.domain(i).name().starts_with(UNINTERPRETED_BV_SORT_NAME))
    } else {
        false
    }
}

pub fn is_upredicate(e: &Expr) -> bool {
    e.is_app() && is_upredicate_decl(&e.decl())
}

/// A term standing for a concrete numeral, `$K...`.
pub fn is_uconstant_decl(d: &FuncDecl) -> bool {
    d.op() == Op::Uninterpreted && d.arity() == 0 && d.name().starts_with("$K")
}

pub fn is_uconstant(e: &Expr) -> bool {
    e.is_app() && is_uconstant_decl(&e.decl())
}

/// A 0-arity uninterpreted application.
pub fn is_term0(e: &Expr) -> bool {
    e.is_app() && e.op() == Op::Uninterpreted && e.decl().arity() == 0
}

/// Numerals and Boolean constants.
pub fn is_value(e: &Expr) -> bool {
    if e.num_args() != 0 {
        return false;
    }
    e.is_numeral() || matches!(e.op(), Op::Bnum | Op::True | Op::False)
}

/// Whether l is a literal: a Boolean term without connectives, except that a
/// top-level `not`, `=`, or `distinct` is allowed.
pub fn is_literal(l: &Expr) -> bool {
    if !l.is_bool() {
        return false;
    }
    for e in df_iter(l) {
        match e.op() {
            Op::And | Op::Or | Op::Xor | Op::Ite | Op::Implies | Op::Iff => return false,
            Op::Not | Op::Eq | Op::Distinct
                if &e != l => {
                    return false;
                }
            _ => {}
        }
    }
    true
}

pub(crate) fn rotate_left(a: &Expr, n: u32) -> Expr {
    let w = a.sort().bv_size();
    let n = n % w;
    if n == 0 {
        return a.clone();
    }
    a.extract(w - n - 1, 0).concat(&a.extract(w - 1, w - n))
}

/// A string uniquely identifying a sort, e.g. `bv8` or `Array-bv8-bv8`.
pub fn sort_name(s: &Sort) -> String {
    let mut out = s.name();
    match s.kind() {
        SortKind::Bv => out.push_str(&s.bv_size().to_string()),
        SortKind::Array => {
            out.push('-');
            out.push_str(&sort_name(&s.array_domain()));
            out.push('-');
            out.push_str(&sort_name(&s.array_range()));
        }
        _ => {}
    }
    out
}

//^----------------------------------------------------------------------------^
// simplifying constructors

pub fn expr_and(x: &Expr, y: &Expr) -> Expr {
    if is_literal_true(x) {
        y.clone()
    } else if is_literal_true(y) || x == y {
        x.clone()
    } else {
        Expr::and_raw(&[x.clone(), y.clone()])
    }
}

pub fn expr_or(x: &Expr, y: &Expr) -> Expr {
    if is_literal_false(x) {
        y.clone()
    } else if is_literal_false(y) || x == y {
        x.clone()
    } else {
        Expr::or_raw(&[x.clone(), y.clone()])
    }
}

/// Conjunction that drops `true` and handles 0 and 1 arguments.
pub fn mk_and(v: &[Expr]) -> Expr {
    let v: Vec<Expr> = v.iter().filter(|e| !is_literal_true(e)).cloned().collect();
    match v.len() {
        0 => Expr::bool_val(true),
        1 => v[0].clone(),
        _ => Expr::and_raw(&v),
    }
}

/// Disjunction that drops `false` and handles 0 and 1 arguments.
pub fn mk_or(v: &[Expr]) -> Expr {
    let v: Vec<Expr> = v.iter().filter(|e| !is_literal_false(e)).cloned().collect();
    match v.len() {
        0 => Expr::bool_val(false),
        1 => v[0].clone(),
        _ => Expr::or_raw(&v),
    }
}

pub fn mk_and_iter<'a>(it: impl IntoIterator<Item = &'a Expr>) -> Expr {
    let v: Vec<Expr> = it.into_iter().cloned().collect();
    mk_and(&v)
}

pub fn mk_or_iter<'a>(it: impl IntoIterator<Item = &'a Expr>) -> Expr {
    let v: Vec<Expr> = it.into_iter().cloned().collect();
    mk_or(&v)
}

/// Negation that cancels double negation, folds constants, and turns binary
/// equalities and disequalities into each other.
pub fn expr_not(e: &Expr) -> Expr {
    debug_assert!(e.is_bool());
    match e.op() {
        Op::True => Expr::bool_val(false),
        Op::False => Expr::bool_val(true),
        Op::Not => e.arg(0),
        Op::Eq if e.num_args() == 2 => expr_distinct(&[e.arg(0), e.arg(1)]),
        Op::Distinct if e.num_args() == 2 => expr_eq(&e.arg(0), &e.arg(1)),
        _ => e.not_raw(),
    }
}

/// Negates e, distributing over a top-level disjunction.
pub fn distribute_not(e: &Expr) -> Expr {
    if is_or(e) {
        let v: Vec<Expr> = disjuncts(e).iter().map(expr_not).collect();
        mk_and(&v)
    } else {
        expr_not(e)
    }
}

pub fn strip_negation(e: &Expr) -> Expr {
    if is_not(e) {
        e.arg(0)
    } else {
        e.clone()
    }
}

/// Equality with arguments ordered by hash and trivial cases folded.
pub fn expr_eq(a_in: &Expr, b_in: &Expr) -> Expr {
    let (a, b) = if a_in.hash32() < b_in.hash32() { (a_in, b_in) } else { (b_in, a_in) };
    if a == b {
        return Expr::bool_val(true);
    }
    if a.is_bool() {
        if is_literal_true(a) {
            return b.clone();
        }
        if is_literal_true(b) {
            return a.clone();
        }
        if is_literal_false(a) {
            return expr_not(b);
        }
        if is_literal_false(b) {
            return expr_not(a);
        }
    }
    a.eq_raw(b)
}

/// Distinct with arguments sorted by hash and binary Boolean cases folded.
pub fn expr_distinct(v_in: &[Expr]) -> Expr {
    let mut v = v_in.to_vec();
    v.sort_by_key(|e| e.hash32());
    if v.len() <= 1 {
        return Expr::bool_val(true);
    }
    if v.len() == 2 {
        let (x, y) = (&v[0], &v[1]);
        if is_literal_true(x) {
            return expr_not(y);
        } else if is_literal_true(y) {
            return expr_not(x);
        } else if is_literal_false(x) {
            return y.clone();
        } else if is_literal_false(y) {
            return x.clone();
        }
    }
    Expr::distinct_raw(&v)
}

pub fn expr_distinct2(a: &Expr, b: &Expr) -> Expr {
    expr_distinct(&[a.clone(), b.clone()])
}

pub fn fresh_bool(prefix: &str) -> Expr {
    Expr::fresh_bool(prefix)
}

//^----------------------------------------------------------------------------^
// traversals

fn flat_kind(e: &Expr, op: Op) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut stack = vec![e.clone()];
    while let Some(n) = stack.pop() {
        if n.is_app() && n.op() == op {
            for i in (0..n.num_args()).rev() {
                stack.push(n.arg(i));
            }
        } else {
            out.push(n);
        }
    }
    out
}

/// Top-level conjuncts, with nested conjunctions flattened.
pub fn conjuncts(e: &Expr) -> Vec<Expr> {
    flat_kind(e, Op::And)
}

/// Top-level disjuncts, with nested disjunctions flattened.
pub fn disjuncts(e: &Expr) -> Vec<Expr> {
    flat_kind(e, Op::Or)
}

/// Children for traversal purposes: application arguments, or a quantifier's
/// body.
pub fn children(e: &Expr) -> Vec<Expr> {
    if e.is_quantifier() {
        vec![e.quantifier_body()]
    } else {
        e.args()
    }
}

/// Unique subterms of e in post-order (children before parents).
pub fn po_iter(e: &Expr) -> Vec<Expr> {
    let mut visited = std::collections::HashSet::new();
    po_iter_ext(e, &mut visited)
}

/// Post-order traversal of the subterms of e not already in `visited`.
pub fn po_iter_ext(e: &Expr, visited: &mut std::collections::HashSet<Expr>) -> Vec<Expr> {
    let mut out = Vec::new();
    if !visited.insert(e.clone()) {
        return out;
    }
    // (node, its children, next child index)
    let mut stack: Vec<(Expr, Vec<Expr>, usize)> = vec![(e.clone(), children(e), 0)];
    while let Some(top) = stack.last_mut() {
        if top.2 < top.1.len() {
            let c = top.1[top.2].clone();
            top.2 += 1;
            if visited.insert(c.clone()) {
                let kids = children(&c);
                stack.push((c, kids, 0));
            }
        } else {
            let (n, _, _) = stack.pop().unwrap();
            out.push(n);
        }
    }
    out
}

/// Unique subterms of e in depth-first pre-order.
pub fn df_iter(e: &Expr) -> Vec<Expr> {
    let mut visited = std::collections::HashSet::new();
    let mut out = Vec::new();
    let mut stack = vec![e.clone()];
    while let Some(n) = stack.pop() {
        if !visited.insert(n.clone()) {
            continue;
        }
        let kids = children(&n);
        out.push(n);
        for c in kids.into_iter().rev() {
            stack.push(c);
        }
    }
    out
}

//^----------------------------------------------------------------------------^
// rewriting

/// Rebuilds e with new arguments, using constructors for operators whose
/// argument sorts may change.
pub fn rebuild(e: &Expr, args: &[Expr]) -> Expr {
    if e.is_quantifier() {
        return e.update_term(args);
    }
    if !e.is_app() || e.num_args() == 0 {
        return e.clone();
    }
    match e.op() {
        Op::Eq => expr_eq(&args[0], &args[1]),
        Op::Ite => Expr::ite(&args[0], &args[1], &args[2]),
        Op::Select => args[0].select(&args[1]),
        Op::Store => args[0].store(&args[1], &args[2]),
        Op::Distinct => Expr::distinct_raw(args),
        _ => e.decl().apply(args),
    }
}

/// Bottom-up memoizing rewriter. `visit` is given each node together with
/// the rewritten versions of its children and returns the node's rewrite.
pub struct Rewriter {
    pub cache: HashMap<Expr, Expr>,
}

impl Default for Rewriter {
    fn default() -> Self {
        Rewriter::new()
    }
}

impl Rewriter {
    pub fn new() -> Rewriter {
        Rewriter { cache: HashMap::new() }
    }

    pub fn rewrite(&mut self, e: &Expr, visit: &mut dyn FnMut(&Expr, &[Expr]) -> Expr) -> Expr {
        if let Some(r) = self.cache.get(e) {
            return r.clone();
        }
        let mut stack: Vec<(Expr, Vec<Expr>, usize)> = vec![(e.clone(), children(e), 0)];
        while let Some(top) = stack.last_mut() {
            if top.2 < top.1.len() {
                let c = top.1[top.2].clone();
                top.2 += 1;
                if !self.cache.contains_key(&c) {
                    let kids = children(&c);
                    stack.push((c, kids, 0));
                }
            } else {
                let (n, kids, _) = stack.pop().unwrap();
                if self.cache.contains_key(&n) {
                    continue;
                }
                let new_kids: Vec<Expr> = kids.iter().map(|k| self.cache[k].clone()).collect();
                let r = visit(&n, &new_kids);
                self.cache.insert(n, r);
            }
        }
        self.cache[e].clone()
    }
}

/// One-shot bottom-up rewrite.
pub fn rewrite(e: &Expr, mut visit: impl FnMut(&Expr, &[Expr]) -> Expr) -> Expr {
    Rewriter::new().rewrite(e, &mut visit)
}

/// Flattens nested conjunctions and disjunctions into n-ary ones.
pub fn flatten(e: &Expr) -> Expr {
    rewrite(e, |n, args| match n.op() {
        Op::And => {
            let mut flat = Vec::new();
            for a in args {
                if is_and(a) {
                    flat.extend(a.args());
                } else {
                    flat.push(a.clone());
                }
            }
            mk_and(&flat)
        }
        Op::Or => {
            let mut flat = Vec::new();
            for a in args {
                if is_or(a) {
                    flat.extend(a.args());
                } else {
                    flat.push(a.clone());
                }
            }
            mk_or(&flat)
        }
        _ => rebuild(n, args),
    })
}

/// Normalizes an expression by sorting the arguments of commutative
/// operators by hash.
pub fn normalize(e: &Expr) -> Expr {
    rewrite(e, |n, args| {
        if !n.is_app() || args.is_empty() {
            return rebuild(n, args);
        }
        match n.op() {
            Op::And | Op::Or | Op::Badd | Op::Bmul | Op::Eq | Op::Distinct => {
                let mut a = args.to_vec();
                a.sort();
                n.decl().apply(&a)
            }
            _ if n.is_quantifier() => rebuild(n, args),
            _ => n.decl().apply(args),
        }
    })
}

//^----------------------------------------------------------------------------^
// substitution

/// Simultaneous substitution of terms for terms.
#[derive(Clone, Default)]
pub struct Substitution {
    src: Vec<Expr>,
    dst: Vec<Expr>,
}

impl Substitution {
    pub fn new() -> Substitution {
        Substitution::default()
    }

    pub fn add(&mut self, from: &Expr, to: &Expr) {
        debug_assert!(from.sort() == to.sort());
        self.src.push(from.clone());
        self.dst.push(to.clone());
    }

    pub fn src(&self) -> &[Expr] {
        &self.src
    }

    pub fn dst(&self) -> &[Expr] {
        &self.dst
    }

    pub fn len(&self) -> usize {
        self.src.len()
    }

    pub fn is_empty(&self) -> bool {
        self.src.is_empty()
    }

    pub fn apply(&self, e: &Expr) -> Expr {
        e.substitute(&self.src, &self.dst)
    }

    /// Parallel composition.
    pub fn compose(&self, o: &Substitution) -> Substitution {
        let mut r = self.clone();
        r.src.extend(o.src.iter().cloned());
        r.dst.extend(o.dst.iter().cloned());
        r
    }

    pub fn inverse(&self) -> Substitution {
        Substitution { src: self.dst.clone(), dst: self.src.clone() }
    }
}

//^----------------------------------------------------------------------------^
// equality literals

/// Views a literal as an equality `lhs = rhs`: `b` is `b = true`, `(not b)`
/// is `b = false`, and in `(= x t)` a 0-arity side is put on the left.
pub struct EqualityLiteral {
    pub lhs: Expr,
    pub rhs: Expr,
}

impl EqualityLiteral {
    pub fn is_equality(e: &Expr) -> bool {
        if !e.is_bool() {
            return false;
        }
        e.num_args() == 0 || e.op() == Op::Eq || (e.op() == Op::Not && e.arg(0).num_args() == 0)
    }

    pub fn new(e: &Expr) -> Option<EqualityLiteral> {
        if !EqualityLiteral::is_equality(e) {
            return None;
        }
        if e.num_args() == 0 {
            Some(EqualityLiteral { lhs: e.clone(), rhs: Expr::bool_val(true) })
        } else if is_not(e) {
            Some(EqualityLiteral { lhs: e.arg(0), rhs: Expr::bool_val(false) })
        } else {
            let (mut l, mut r) = (e.arg(0), e.arg(1));
            if l.num_args() != 0 {
                std::mem::swap(&mut l, &mut r);
            }
            Some(EqualityLiteral { lhs: l, rhs: r })
        }
    }

    pub fn swap(&mut self) {
        std::mem::swap(&mut self.lhs, &mut self.rhs);
    }
}

//^----------------------------------------------------------------------------^
// equivalence classes

/// Union-find over expressions that can enumerate class members.
#[derive(Default)]
pub struct EquivalenceClasses {
    index: ExprMap<usize>,
    parent: Vec<usize>,
    elems: Vec<Expr>,
}

impl EquivalenceClasses {
    pub fn new() -> EquivalenceClasses {
        EquivalenceClasses::default()
    }

    fn id(&mut self, e: &Expr) -> usize {
        if let Some(&i) = self.index.get(e) {
            return i;
        }
        let i = self.elems.len();
        self.index.insert(e.clone(), i);
        self.parent.push(i);
        self.elems.push(e.clone());
        i
    }

    fn find(&self, mut i: usize) -> usize {
        while self.parent[i] != i {
            i = self.parent[i];
        }
        i
    }

    pub fn union(&mut self, a: &Expr, b: &Expr) {
        let (ia, ib) = (self.id(a), self.id(b));
        let (ra, rb) = (self.find(ia), self.find(ib));
        if ra != rb {
            self.parent[rb] = ra;
        }
    }

    pub fn contains(&self, e: &Expr) -> bool {
        self.index.contains_key(e)
    }

    /// Members of e's class, including e, in insertion order. Empty if e was
    /// never added.
    pub fn members(&self, e: &Expr) -> Vec<Expr> {
        match self.index.get(e) {
            None => vec![],
            Some(&i) => {
                let r = self.find(i);
                (0..self.elems.len())
                    .filter(|&j| self.find(j) == r)
                    .map(|j| self.elems[j].clone())
                    .collect()
            }
        }
    }
}
