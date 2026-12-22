//! The EUF abstraction of a bit-vector transition system.
//!
//! Bit-vector sorts become uninterpreted sorts (`UBV<width>`), arrays become
//! `UA<sort>`, numerals become distinct constants `$K<width>_<value>`, and
//! every bit-vector operator becomes an uninterpreted function or predicate.
//! The abstraction remembers how to map each abstract symbol back, so that
//! abstract formulas can be concretized.

use std::cell::RefCell;
use std::collections::HashMap;

use indexmap::IndexMap;

use crate::config::Config;
use crate::expr::{
    conjuncts, expr_distinct, expr_not, flatten, mk_and, mk_or, rebuild, sort_name, ExprSet,
    EqualityLiteral, Rewriter, UNINTERPRETED_ARRAY_SORT_NAME, UNINTERPRETED_BV_SORT_NAME,
};
use crate::xsys::{StateVar, TransitionSystem};
use crate::z3::{Expr, FuncDecl, Op, Params, Sort, SortKind};

/// How to rebuild the concrete term for an application of an abstract
/// function to concretized arguments.
#[derive(Clone)]
enum Conc {
    /// Apply this concrete declaration.
    Decl(FuncDecl),
    /// The numeral this `$K` constant stands for.
    Value(Expr),
    /// Left-associated chain of a binary bit-vector operator.
    Assoc(Op),
    /// A binary bit-vector operator.
    Binary(Op),
    /// A unary bit-vector operator.
    Unary(Op),
    Ugt,
    Sgt,
    Concat,
    /// `(EXTRACT hi lo x)`
    Extract,
    /// `(SIGN_EXT n x)`
    SignExt,
    /// `(ZERO_EXT n x)`
    ZeroExt,
    Store,
    Select,
    /// `(CONST-ARRAY p v)` where p is a dummy parameter.
    ConstArray(Sort),
}

fn apply_binary(op: Op, a: &Expr, b: &Expr) -> Expr {
    match op {
        Op::Badd => a.bvadd(b),
        Op::Bsub => a.bvsub(b),
        Op::Bmul => a.bvmul(b),
        Op::Band => a.bvand(b),
        Op::Bor => a.bvor(b),
        Op::Bxor => a.bvxor(b),
        Op::Budiv => a.bvudiv(b),
        Op::Bsdiv => a.bvsdiv(b),
        Op::Bsmod => a.bvsmod(b),
        Op::Burem => a.bvurem(b),
        Op::Bsrem => a.bvsrem(b),
        _ => unreachable!("not a binary op: {op:?}"),
    }
}

impl Conc {
    fn apply(&self, args: &[Expr]) -> Expr {
        let numeral = |e: &Expr| -> u32 {
            e.numeral_u64()
                .unwrap_or_else(|| panic!("expected numeral parameter, got {e}")) as u32
        };
        match self {
            Conc::Decl(d) => d.apply(args),
            Conc::Value(v) => v.clone(),
            Conc::Assoc(op) => {
                let mut r = args[0].clone();
                for a in &args[1..] {
                    r = apply_binary(*op, &r, a);
                }
                r
            }
            Conc::Binary(op) => apply_binary(*op, &args[0], &args[1]),
            Conc::Unary(Op::Bneg) => args[0].bvneg(),
            Conc::Unary(Op::Bnot) => args[0].bvnot(),
            Conc::Unary(op) => unreachable!("not a unary op: {op:?}"),
            Conc::Ugt => args[0].bvugt(&args[1]),
            Conc::Sgt => args[0].bvsgt(&args[1]),
            Conc::Concat => args[0].concat(&args[1]),
            Conc::Extract => args[2].extract(numeral(&args[0]), numeral(&args[1])),
            Conc::SignExt => args[1].sign_ext(numeral(&args[0])),
            Conc::ZeroExt => args[1].zero_ext(numeral(&args[0])),
            Conc::Store => args[0].store(&args[1], &args[2]),
            Conc::Select => args[0].select(&args[1]),
            Conc::ConstArray(domain) => Expr::const_array(domain, args.last().unwrap()),
        }
    }
}

/// Rewrites comparisons to use only greater-than (preserving signedness), and
/// cancels double negations. Mirrors euforia's NormalizeAbstractExpr.
pub fn normalize_relations(e: &Expr, rw: &mut Rewriter) -> Expr {
    rw.rewrite(e, &mut |n, a| match n.op() {
        Op::Sgeq => a[1].bvsgt(&a[0]).not_raw(),
        Op::Slt => a[1].bvsgt(&a[0]),
        Op::Ugeq => a[1].bvugt(&a[0]).not_raw(),
        Op::Ult => a[1].bvugt(&a[0]),
        Op::Sleq => a[0].bvsgt(&a[1]).not_raw(),
        Op::Uleq => a[0].bvugt(&a[1]).not_raw(),
        Op::Not => expr_not(&a[0]),
        Op::RotateLeft | Op::RotateRight => {
            let width = a[0].sort().bv_size();
            let count = n.decl().int_param(0) as u32 % width;
            let left = if n.op() == Op::RotateLeft { count } else { width - count };
            crate::expr::rotate_left(&a[0], left)
        }
        // Preserve congruence of f(x) and f(x + 0) after abstraction.
        Op::Badd if a.len() == 2 && a[0].numeral_u64() == Some(0) => a[1].clone(),
        Op::Badd if a.len() == 2 && a[1].numeral_u64() == Some(0) => a[0].clone(),
        Op::Band | Op::Bor | Op::Bxor | Op::Concat | Op::Badd | Op::Bmul if a.len() > 2 => {
            let mut r = a[a.len() - 1].clone();
            for x in a[..a.len() - 1].iter().rev() {
                r = match n.op() {
                    Op::Band => x.bvand(&r),
                    Op::Bor => x.bvor(&r),
                    Op::Bxor => x.bvxor(&r),
                    Op::Concat => x.concat(&r),
                    Op::Badd => x.bvadd(&r),
                    _ => x.bvmul(&r),
                };
            }
            r
        }
        _ => rebuild(n, a),
    })
}

pub struct AbstractionManager {
    abstract_arrays: bool,
    /// concrete variable -> abstract variable
    subst: HashMap<Expr, Expr>,
    /// abstract term -> concrete term
    reverse_subst: HashMap<Expr, Expr>,
    /// abstract declaration -> concretization
    decls: HashMap<FuncDecl, Conc>,
    /// concrete uninterpreted function -> abstract declaration
    user_decls: HashMap<FuncDecl, FuncDecl>,
    /// all abstract constants (`$K...`) seen so far
    constants: ExprSet,
    abs_cache: Rewriter,
    norm_cache: Rewriter,
    conc_cache: Rewriter,
}

impl AbstractionManager {
    pub fn new(cfg: &Config) -> AbstractionManager {
        AbstractionManager {
            abstract_arrays: !cfg.no_abstract_arrays,
            subst: HashMap::new(),
            reverse_subst: HashMap::new(),
            decls: HashMap::new(),
            user_decls: HashMap::new(),
            constants: ExprSet::new(),
            abs_cache: Rewriter::new(),
            norm_cache: Rewriter::new(),
            conc_cache: Rewriter::new(),
        }
    }

    pub fn constants(&self) -> &ExprSet {
        &self.constants
    }

    /// Whether d is a declaration introduced by the abstraction.
    pub fn is_abstract_decl(&self, d: &FuncDecl) -> bool {
        self.decls.contains_key(d)
    }

    fn add_ground(&mut self, concrete: &Expr, abs: &Expr) {
        let fresh = self.subst.insert(concrete.clone(), abs.clone()).is_none();
        assert!(fresh, "duplicate ground abstraction for {concrete}");
        self.reverse_subst.insert(abs.clone(), concrete.clone());
    }

    pub fn abstract_sort(&self, s: &Sort) -> Sort {
        match s.kind() {
            SortKind::Bool => s.clone(),
            SortKind::Array => {
                if self.abstract_arrays {
                    Sort::uninterpreted(&format!("{UNINTERPRETED_ARRAY_SORT_NAME}{}", sort_name(s)))
                } else {
                    Sort::array(&self.abstract_sort(&s.array_domain()), &self.abstract_sort(&s.array_range()))
                }
            }
            SortKind::Bv => Sort::uninterpreted(&format!("{UNINTERPRETED_BV_SORT_NAME}{}", s.bv_size())),
            _ => panic!("cannot abstract sort {s}"),
        }
    }

    /// Normalizes and abstracts a concrete expression.
    pub fn abstract_expr(&mut self, e: &Expr) -> Expr {
        let mut norm = std::mem::take(&mut self.norm_cache);
        let n = normalize_relations(e, &mut norm);
        self.norm_cache = norm;
        let mut cache = std::mem::take(&mut self.abs_cache);
        let r = cache.rewrite(&n, &mut |n, a| self.visit(n, a));
        self.abs_cache = cache;
        r
    }

    fn uf(&mut self, name: &str, e: &Expr, conc: Conc, args: &[Expr]) -> Expr {
        let ret = self.abstract_sort(&e.sort());
        let sorts: Vec<Sort> = args.iter().map(|a| a.sort()).collect();
        let mut full = name.to_string();
        for i in 0..e.num_args() {
            full.push('_');
            full.push_str(&sort_name(&e.arg(i).sort()));
        }
        let f = FuncDecl::new_fun(&full, &sorts, &ret);
        self.decls.insert(f.clone(), conc);
        f.apply(args)
    }

    /// An abstract function whose integer parameters (e.g. extract indices)
    /// become leading abstract-constant arguments.
    fn uf_int_params(&mut self, name: &str, e: &Expr, conc: Conc, args: &[Expr]) -> Expr {
        let d = e.decl();
        let mut full = name.to_string();
        for i in 0..d.arity() {
            full.push('_');
            full.push_str(&sort_name(&d.domain(i)));
        }
        full.push('_');
        full.push_str(&sort_name(&d.range()));
        let mut new_args = Vec::new();
        let mut sorts = Vec::new();
        // Constant arrays carry a sort parameter, not an integer; the C++
        // implementation reads it as 0.
        let nparams = d.num_params();
        for i in 0..nparams {
            let p = if e.op() == Op::ConstArray { 0 } else { d.int_param(i) };
            let pbv = Expr::bv_val_u64(p as u64, 32);
            let pabs = self.numeral(&pbv);
            sorts.push(pabs.sort());
            new_args.push(pabs);
        }
        for a in args {
            sorts.push(a.sort());
            new_args.push(a.clone());
        }
        let ret = self.abstract_sort(&d.range());
        let f = FuncDecl::new_fun(&full, &sorts, &ret);
        self.decls.insert(f.clone(), conc);
        f.apply(&new_args)
    }

    fn numeral(&mut self, n: &Expr) -> Expr {
        let w = n.sort().bv_size();
        let name = format!("$K{}_{}", w, n.numeral_string().expect("numeral"));
        let abs = Expr::constant(&name, &self.abstract_sort(&n.sort()));
        self.decls.insert(abs.decl(), Conc::Value(n.clone()));
        self.constants.insert(abs.clone());
        abs
    }

    fn visit(&mut self, e: &Expr, a: &[Expr]) -> Expr {
        if !e.is_app() {
            return rebuild(e, a);
        }
        match e.op() {
            Op::Uninterpreted => {
                if let Some(abs) = self.subst.get(e) {
                    return abs.clone();
                }
                if e.num_args() == 0 {
                    let mut ret = e.clone();
                    if !e.is_bool() {
                        ret = Expr::constant(&format!("^{}", e.name()), &self.abstract_sort(&e.sort()));
                    }
                    if ret != *e {
                        self.add_ground(e, &ret);
                    }
                    ret
                } else {
                    let concrete = e.decl();
                    let abstract_decl = if let Some(d) = self.user_decls.get(&concrete) {
                        d.clone()
                    } else {
                        let domain: Vec<_> = a.iter().map(Expr::sort).collect();
                        let d = FuncDecl::fresh(&domain, &self.abstract_sort(&e.sort()));
                        self.user_decls.insert(concrete.clone(), d.clone());
                        self.decls.insert(d.clone(), Conc::Decl(concrete));
                        d
                    };
                    abstract_decl.apply(a)
                }
            }
            Op::Distinct => expr_distinct(a).simplify(),
            Op::Sgt => self.uf("SGT", e, Conc::Sgt, a),
            Op::Ugt => self.uf("UGT", e, Conc::Ugt, a),
            Op::Sgeq | Op::Slt | Op::Sleq | Op::Ugeq | Op::Ult | Op::Uleq => {
                panic!("comparison should have been normalized: {e}")
            }
            Op::Badd => self.uf("BADD", e, Conc::Assoc(Op::Badd), a),
            Op::Bsub => self.uf("BSUB", e, Conc::Assoc(Op::Bsub), a),
            Op::Bmul => self.uf("BMUL", e, Conc::Assoc(Op::Bmul), a),
            Op::Bor => self.uf("BOR", e, Conc::Assoc(Op::Bor), a),
            Op::Band => self.uf("BAND", e, Conc::Assoc(Op::Band), a),
            Op::Bxor => self.uf("BXOR", e, Conc::Assoc(Op::Bxor), a),
            Op::Budiv | Op::BudivI => self.uf("BUDIV", e, Conc::Binary(Op::Budiv), a),
            Op::Bsdiv | Op::BsdivI => self.uf("BSDIV", e, Conc::Binary(Op::Bsdiv), a),
            Op::Bsmod | Op::BsmodI => self.uf("BSMOD", e, Conc::Binary(Op::Bsmod), a),
            Op::Burem | Op::BuremI => self.uf("BUREM", e, Conc::Binary(Op::Burem), a),
            Op::Bsrem | Op::BsremI => self.uf("BSREM", e, Conc::Binary(Op::Bsrem), a),
            Op::Bneg => self.uf("BNEG", e, Conc::Unary(Op::Bneg), a),
            Op::Bnot => self.uf("BNOT", e, Conc::Unary(Op::Bnot), a),
            Op::Bshl => self.uf("BSHL", e, Conc::Decl(e.decl()), a),
            Op::Blshr => self.uf("BLSHR", e, Conc::Decl(e.decl()), a),
            Op::ExtRotateLeft => self.uf("EXT_ROTATE_LEFT", e, Conc::Decl(e.decl()), a),
            Op::ExtRotateRight => self.uf("EXT_ROTATE_RIGHT", e, Conc::Decl(e.decl()), a),
            Op::Bashr => self.uf("BASHR", e, Conc::Decl(e.decl()), a),
            Op::Bnum => self.numeral(e),
            Op::Extract => self.uf_int_params("EXTRACT", e, Conc::Extract, a),
            Op::Concat => self.uf("CONCAT", e, Conc::Concat, a),
            Op::SignExt => self.uf_int_params("SIGN_EXT", e, Conc::SignExt, a),
            Op::ZeroExt => self.uf_int_params("ZERO_EXT", e, Conc::ZeroExt, a),
            Op::Store => {
                if self.abstract_arrays {
                    self.uf_int_params("STORE", e, Conc::Store, a)
                } else {
                    a[0].store(&a[1], &a[2])
                }
            }
            Op::Select => {
                if self.abstract_arrays {
                    self.uf_int_params("SELECT", e, Conc::Select, a)
                } else {
                    a[0].select(&a[1])
                }
            }
            Op::ConstArray => {
                let domain = e.sort().array_domain();
                if self.abstract_arrays {
                    self.uf_int_params("CONST-ARRAY", e, Conc::ConstArray(domain), a)
                } else {
                    let abs = Expr::const_array(&self.abstract_sort(&domain), &a[0]);
                    self.decls.insert(abs.decl(), Conc::ConstArray(domain));
                    abs
                }
            }
            Op::Not => expr_not(&a[0]),
            Op::Or => mk_or(a),
            Op::And => mk_and(a),
            _ => rebuild(e, a),
        }
    }

    pub fn concretize(&mut self, e: &Expr) -> Expr {
        let mut cache = std::mem::take(&mut self.conc_cache);
        let decls = &self.decls;
        let rsubst = &self.reverse_subst;
        let r = cache.rewrite(e, &mut |n, a| {
            if !n.is_app() {
                return rebuild(n, a);
            }
            match n.op() {
                // An abstract equality may relate terms of different widths,
                // which is false concretely.
                Op::Eq => {
                    if a[0].is_bv() && a[1].is_bv() && a[0].sort().bv_size() != a[1].sort().bv_size() {
                        Expr::bool_val(false)
                    } else {
                        a[0].eq_raw(&a[1])
                    }
                }
                Op::Distinct => {
                    let mut v = Vec::new();
                    for i in 0..a.len() {
                        for j in i + 1..a.len() {
                            let (x, y) = (&a[i], &a[j]);
                            if x.is_bv() && y.is_bv() {
                                if x.sort().bv_size() == y.sort().bv_size() {
                                    v.push(Expr::distinct_raw(&[x.clone(), y.clone()]));
                                }
                            } else {
                                v.push(x.eq_raw(y).not_raw());
                            }
                        }
                    }
                    mk_and(&v)
                }
                _ => {
                    if let Some(c) = decls.get(&n.decl()) {
                        c.apply(a)
                    } else if let Some(c) = rsubst.get(n) {
                        c.clone()
                    } else {
                        rebuild(n, a)
                    }
                }
            }
        });
        self.conc_cache = cache;
        r
    }
}

//^----------------------------------------------------------------------------^

/// The abstract transition system together with the concrete system it
/// abstracts.
pub struct AbstractXsys {
    pub cts: TransitionSystem,
    pub ts: TransitionSystem,
    absman: RefCell<AbstractionManager>,
    /// Top-level equations `v = t` of T where v is a next-state variable or an
    /// input, in discovery order.
    trans_equations: IndexMap<Expr, Expr>,
    /// The rest of T: T is equivalent to trans_rest and the equations.
    trans_rest: Expr,
    simplify_params: Params,
    pub logic: &'static str,
}

impl AbstractXsys {
    pub fn new(cts: TransitionSystem, cfg: &Config) -> AbstractXsys {
        let mut absman = AbstractionManager::new(cfg);
        let mut ts = cts.clone();
        let old_vars: Vec<StateVar> = ts.vars().cloned().collect();
        for v in old_vars {
            if v.current.is_bool() {
                continue;
            }
            let cur = absman.abstract_expr(&v.current);
            let next = absman.abstract_expr(&v.next);
            ts.delete_var(&v.name);
            ts.add_var(StateVar { name: v.name, current: cur, next });
        }
        let old_inputs: Vec<Expr> = ts.inputs().cloned().collect();
        for i in old_inputs {
            if i.is_bool() {
                continue;
            }
            let z = absman.abstract_expr(&i);
            ts.replace_input(&i, z);
        }
        assert_eq!(ts.num_vars(), cts.num_vars());
        ts.init = absman.abstract_expr(&cts.init);
        ts.property = absman.abstract_expr(&cts.property);
        ts.trans = absman.abstract_expr(&cts.trans);
        ts.background = cts.background.as_ref().map(|b| absman.abstract_expr(b));
        ts.prepare();

        let mut simplify_params = Params::new();
        simplify_params.set_bool("expand_select_store", true);
        simplify_params.set_bool("hi_div0", true);

        let mut x = AbstractXsys {
            cts,
            ts,
            absman: RefCell::new(absman),
            trans_equations: IndexMap::new(),
            trans_rest: Expr::bool_val(true),
            simplify_params,
            logic: if cfg.no_abstract_arrays { "QF_AUFBV" } else { "QF_UF" },
        };
        x.partition_trans_equations();
        x
    }

    fn partition_trans_equations(&mut self) {
        let mut rest = Vec::new();
        for c in conjuncts(&self.ts.trans) {
            let e = flatten(&c);
            if let Some(mut eq) = EqualityLiteral::new(&e) {
                let mut added = false;
                if (self.ts.is_next(&eq.lhs) || self.ts.is_input(&eq.lhs))
                    && !self.trans_equations.contains_key(&eq.lhs) {
                        self.trans_equations.insert(eq.lhs.clone(), eq.rhs.clone());
                        added = true;
                    }
                if self.ts.is_next(&eq.rhs) || self.ts.is_input(&eq.rhs) {
                    eq.swap();
                    if !self.trans_equations.contains_key(&eq.lhs) {
                        self.trans_equations.insert(eq.lhs.clone(), eq.rhs.clone());
                        added = true;
                    }
                }
                if added {
                    continue;
                }
            }
            rest.push(e);
        }
        crate::log!(3, "found {} toplevel equations", self.trans_equations.len());
        self.trans_rest = mk_and(&rest);
    }

    /// Static statistics in the C++ version's format: sizes of the system
    /// and of its abstract formulas.
    pub fn static_stats(&self) -> Vec<(&'static str, usize)> {
        let mut decls = std::collections::HashSet::new();
        let mut uconsts = std::collections::HashSet::new();
        let mut uconst_occ = 0;
        let mut distinct = std::collections::HashSet::new();
        let mut nexprs = 0;
        for f in [&self.ts.init, &self.ts.property, &self.ts.trans] {
            for e in crate::expr::df_iter(f) {
                nexprs += 1;
                distinct.insert(e.clone());
                if e.is_app() {
                    let d = e.decl();
                    if self.is_numeral_constant(&e) {
                        uconsts.insert(d.clone());
                        uconst_occ += 1;
                    }
                    decls.insert(d);
                }
            }
        }
        vec![
            ("num_state_vars", self.ts.num_vars()),
            ("num_inputs", self.ts.num_inputs()),
            ("num_decls", decls.len()),
            ("num_uconst_decls", uconsts.len()),
            ("num_uconst_occurrences", uconst_occ),
            ("num_distinct_exprs", distinct.len()),
            ("num_exprs", nexprs),
            ("num_trans_equations", self.trans_equations.len()),
        ]
    }

    pub fn trans_equations(&self) -> &IndexMap<Expr, Expr> {
        &self.trans_equations
    }

    pub fn trans_rest(&self) -> &Expr {
        &self.trans_rest
    }

    pub fn simplify_params(&self) -> &Params {
        &self.simplify_params
    }

    pub fn abstract_expr(&self, e: &Expr) -> Expr {
        self.absman.borrow_mut().abstract_expr(e)
    }

    pub fn concretize(&self, e: &Expr) -> Expr {
        self.absman.borrow_mut().concretize(e)
    }

    pub fn is_abstract_decl(&self, d: &FuncDecl) -> bool {
        self.absman.borrow().is_abstract_decl(d)
    }

    pub(crate) fn is_numeral_constant(&self, e: &Expr) -> bool {
        self.absman.borrow().constants().contains(e)
    }

    pub fn constants(&self) -> ExprSet {
        self.absman.borrow().constants().clone()
    }

    /// The assertion that all abstract constants of each sort are distinct.
    /// It changes when refinement introduces new constants.
    pub fn abstract_background(&self) -> Expr {
        let mut by_sort: IndexMap<Sort, Vec<Expr>> = IndexMap::new();
        for c in self.absman.borrow().constants() {
            by_sort.entry(c.sort()).or_default().push(c.clone());
        }
        let v: Vec<Expr> = by_sort.values().map(|cs| expr_distinct(cs)).collect();
        mk_and(&v)
    }

    pub fn prime(&self, e: &Expr) -> Expr {
        self.ts.prime(e)
    }

    pub fn unprime(&self, e: &Expr) -> Expr {
        self.ts.unprime(e)
    }

    /// The transition relation as asserted in the abstract checker.
    pub fn transition_assertions(&self) -> Vec<Expr> {
        let mut v = Vec::new();
        if let Some(b) = &self.ts.background {
            v.push(b.clone());
            v.push(self.prime(b));
        }
        v.push(self.abstract_background());
        // one-hot constraints are empty for VMT; the C++ adds the distinct
        // constant constraint a second time with them
        v.push(self.abstract_background());
        for (lhs, rhs) in &self.trans_equations {
            v.push(lhs.eq_raw(rhs));
        }
        v.push(self.trans_rest.clone());
        v
    }

    /// Drops `(not (= K1 K2))` and `(distinct K1 ... Kn)` over abstract
    /// constants, which hold by the distinct-constant axiom.
    pub fn simplify_preimage_lit(&self, lit: &Expr) -> Expr {
        crate::expr::rewrite(lit, |n, a| {
            if !n.is_app() {
                return rebuild(n, a);
            }
            match n.op() {
                Op::Not if a[0].op() == Op::Eq => {
                    let (x, y) = (a[0].arg(0), a[0].arg(1));
                    if self.is_numeral_constant(&x) && self.is_numeral_constant(&y) {
                        Expr::bool_val(x != y)
                    } else {
                        rebuild(n, a)
                    }
                }
                Op::Distinct => {
                    let mut seen = std::collections::HashSet::new();
                    if a.iter().any(|x| !seen.insert(x)) {
                        Expr::bool_val(false)
                    } else if a.iter().all(|x| self.is_numeral_constant(x)) {
                        Expr::bool_val(true)
                    } else {
                        rebuild(n, a)
                    }
                }
                _ => rebuild(n, a),
            }
        })
    }
}
