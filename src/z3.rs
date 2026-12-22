//! A thin, reference-counted wrapper over the Z3 C API.
//!
//! Every thread has one Z3 context, created on first use and never destroyed,
//! so terms are plain handles that can be freely cloned and compared. Terms
//! are hash-consed by Z3, which makes pointer equality structural equality.
//!
//! Operator kinds are not read from `z3_sys::DeclKind`: those discriminants are
//! generated from a newer Z3 header than the library we link against, and the
//! numbering of later kinds differs. Instead, [`Op`] values are discovered at
//! context creation by building one sample term per operator and asking the
//! linked library for its kind.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::fmt;
use std::hash::{Hash, Hasher};

use z3_sys::*;

// Z3_get_decl_kind declared with a plain integer return so that kinds unknown
// to z3-sys's enum are not undefined behavior.
extern "C" {
    #[link_name = "Z3_get_decl_kind"]
    fn z3_get_decl_kind_raw(c: Z3_context, d: Z3_func_decl) -> u32;
    #[link_name = "Z3_get_sort_kind"]
    fn z3_get_sort_kind_raw(c: Z3_context, s: Z3_sort) -> u32;
    #[link_name = "Z3_get_ast_kind"]
    fn z3_get_ast_kind_raw(c: Z3_context, a: Z3_ast) -> u32;
}

/// Operators that euforia distinguishes. Anything else is `Other`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    True,
    False,
    Eq,
    Distinct,
    Ite,
    And,
    Or,
    Iff,
    Xor,
    Not,
    Implies,
    Uninterpreted,
    Bnum,
    Bneg,
    Badd,
    Bsub,
    Bmul,
    Bsdiv,
    Budiv,
    Bsrem,
    Burem,
    Bsmod,
    BsdivI,
    BudivI,
    BsremI,
    BuremI,
    BsmodI,
    Uleq,
    Sleq,
    Ugeq,
    Sgeq,
    Ult,
    Slt,
    Ugt,
    Sgt,
    Band,
    Bor,
    Bnot,
    Bxor,
    Bnand,
    Bnor,
    Bxnor,
    Concat,
    SignExt,
    ZeroExt,
    Extract,
    Repeat,
    Bredor,
    Bredand,
    Bcomp,
    Bshl,
    Blshr,
    Bashr,
    RotateLeft,
    RotateRight,
    ExtRotateLeft,
    ExtRotateRight,
    Bit2Bool,
    Store,
    Select,
    ConstArray,
    Other(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SortKind {
    Bool,
    Bv,
    Array,
    Uninterpreted,
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AstKind {
    Numeral,
    App,
    Var,
    Quantifier,
    Other,
}

struct Ctx {
    ctx: Z3_context,
    ops: OnceCell<HashMap<u32, Op>>,
    /// Decl names for the `_i` division variants and bit2bool, which the C API
    /// cannot build directly.
    named_ops: HashMap<&'static str, Op>,
}

thread_local! {
    static CTX: RefCell<Option<&'static Ctx>> = const { RefCell::new(None) };
    static NEXT_INTERNAL_SYMBOL: Cell<i32> = const { Cell::new(0) };
}

unsafe extern "C" fn ignore_errors(_c: Z3_context, _e: ErrorCode) {}

/// Sets Z3 global parameters. Takes effect for contexts created afterwards.
pub fn set_global_param(name: &str, value: &str) {
    let n = CString::new(name).unwrap();
    let v = CString::new(value).unwrap();
    unsafe { Z3_global_param_set(n.as_ptr(), v.as_ptr()) }
}

fn ctx_ref() -> &'static Ctx {
    if let Some(c) = CTX.with(|cell| *cell.borrow()) {
        return c;
    }
    let c: &'static Ctx = Box::leak(Box::new(make_ctx()));
    CTX.with(|cell| *cell.borrow_mut() = Some(c));
    // The sample terms need the context to be registered first.
    c.ops.set(discover_ops()).expect("ops initialized twice");
    c
}

#[inline]
pub(crate) fn ctx() -> Z3_context {
    ctx_ref().ctx
}

fn make_ctx() -> Ctx {
    unsafe {
        let cfg = Z3_mk_config().expect("Z3_mk_config");
        let set = |k: &str, v: &str| {
            let k = CString::new(k).unwrap();
            let v = CString::new(v).unwrap();
            Z3_set_param_value(cfg, k.as_ptr(), v.as_ptr());
        };
        set("model", "true");
        set("proof", "false");
        set("unsat_core", "true");
        let c = Z3_mk_context_rc(cfg).expect("Z3_mk_context_rc");
        Z3_del_config(cfg);
        Z3_set_error_handler(c, Some(ignore_errors));
        Ctx {
            ctx: c,
            ops: OnceCell::new(),
            named_ops: [
                ("bvsdiv_i", Op::BsdivI),
                ("bvudiv_i", Op::BudivI),
                ("bvsrem_i", Op::BsremI),
                ("bvurem_i", Op::BuremI),
                ("bvsmod_i", Op::BsmodI),
                ("bit2bool", Op::Bit2Bool),
            ]
            .into_iter()
            .collect(),
        }
    }
}

fn discover_ops() -> HashMap<u32, Op> {
    let x = Expr::bv_const("__euforia_x", 8);
    let y = Expr::bv_const("__euforia_y", 8);
    let z = Expr::bv_const("__euforia_z", 8);
    let p = Expr::bool_const("__euforia_p");
    let q = Expr::bool_const("__euforia_q");
    let bv8 = Sort::bv(8);
    let a = Expr::constant("__euforia_a", &Sort::array(&bv8, &bv8));
    let samples: Vec<(Expr, Op)> = vec![
        (Expr::bool_val(true), Op::True),
        (Expr::bool_val(false), Op::False),
        (x.eq_raw(&y), Op::Eq),
        (Expr::distinct_raw(&[x.clone(), y.clone(), z.clone()]), Op::Distinct),
        (Expr::ite(&p, &x, &y), Op::Ite),
        (Expr::and_raw(&[p.clone(), q.clone()]), Op::And),
        (Expr::or_raw(&[p.clone(), q.clone()]), Op::Or),
        (p.not_raw(), Op::Not),
        (p.implies(&q), Op::Implies),
        (p.xor(&q), Op::Xor),
        (x.clone(), Op::Uninterpreted),
        (Expr::bv_val_u64(3, 8), Op::Bnum),
        (x.bvneg(), Op::Bneg),
        (x.bvadd(&y), Op::Badd),
        (x.bvsub(&y), Op::Bsub),
        (x.bvmul(&y), Op::Bmul),
        (x.bvsdiv(&y), Op::Bsdiv),
        (x.bvudiv(&y), Op::Budiv),
        (x.bvsrem(&y), Op::Bsrem),
        (x.bvurem(&y), Op::Burem),
        (x.bvsmod(&y), Op::Bsmod),
        (x.bvule(&y), Op::Uleq),
        (x.bvsle(&y), Op::Sleq),
        (x.bvuge(&y), Op::Ugeq),
        (x.bvsge(&y), Op::Sgeq),
        (x.bvult(&y), Op::Ult),
        (x.bvslt(&y), Op::Slt),
        (x.bvugt(&y), Op::Ugt),
        (x.bvsgt(&y), Op::Sgt),
        (x.bvand(&y), Op::Band),
        (x.bvor(&y), Op::Bor),
        (x.bvnot(), Op::Bnot),
        (x.bvxor(&y), Op::Bxor),
        (x.bvnand(&y), Op::Bnand),
        (x.bvnor(&y), Op::Bnor),
        (x.bvxnor(&y), Op::Bxnor),
        (x.concat(&y), Op::Concat),
        (x.sign_ext(2), Op::SignExt),
        (x.zero_ext(2), Op::ZeroExt),
        (x.extract(3, 1), Op::Extract),
        (x.repeat(2), Op::Repeat),
        (x.bvredor(), Op::Bredor),
        (x.bvredand(), Op::Bredand),
        (x.bvcomp(&y), Op::Bcomp),
        (x.bvshl(&y), Op::Bshl),
        (x.bvlshr(&y), Op::Blshr),
        (x.bvashr(&y), Op::Bashr),
        (x.rotate_left(1), Op::RotateLeft),
        (x.rotate_right(1), Op::RotateRight),
        (x.ext_rotate_left(&y), Op::ExtRotateLeft),
        (x.ext_rotate_right(&y), Op::ExtRotateRight),
        (a.store(&x, &y), Op::Store),
        (a.select(&x), Op::Select),
        (Expr::const_array(&bv8, &x), Op::ConstArray),
    ];
    let mut ops = HashMap::new();
    for (e, op) in samples {
        let k = e.decl().raw_kind();
        let prev = ops.insert(k, op);
        assert!(prev.is_none() || prev == Some(op), "duplicate op kind {k}");
    }
    ops
}

fn check<T>(r: Option<T>, what: &str) -> T {
    match r {
        Some(v) => v,
        None => {
            let c = ctx();
            let msg = unsafe {
                let code = Z3_get_error_code(c);
                CStr::from_ptr(Z3_get_error_msg(c, code))
                    .to_string_lossy()
                    .into_owned()
            };
            panic!("z3 error in {what}: {msg}")
        }
    }
}

fn cstr(s: &str) -> CString {
    CString::new(s).expect("string with interior NUL")
}

fn symbol(name: &str) -> Z3_symbol {
    let s = cstr(name);
    unsafe { check(Z3_mk_string_symbol(ctx(), s.as_ptr()), "mk_string_symbol") }
}

fn internal_symbol() -> Z3_symbol {
    // SMT-LIB identifiers enter Z3 as string symbols. Integer symbols are
    // a separate namespace, even when their printed forms match.
    let id = NEXT_INTERNAL_SYMBOL.with(|next| {
        let id = next.get();
        next.set(id + 1);
        id
    });
    unsafe { check(Z3_mk_int_symbol(ctx(), id), "mk_int_symbol") }
}

fn symbol_string(s: Z3_symbol) -> String {
    unsafe {
        let c = ctx();
        match Z3_get_symbol_kind(c, s) {
            SymbolKind::Int => Z3_get_symbol_int(c, s).to_string(),
            _ => CStr::from_ptr(Z3_get_symbol_string(c, s))
                .to_string_lossy()
                .into_owned(),
        }
    }
}

//^----------------------------------------------------------------------------^
// Expr

/// A Z3 term.
pub struct Expr {
    ast: Z3_ast,
}

impl Expr {
    pub(crate) fn wrap(ast: Z3_ast) -> Expr {
        unsafe { Z3_inc_ref(ctx(), ast) };
        Expr { ast }
    }

    fn new(r: Option<Z3_ast>, what: &str) -> Expr {
        Expr::wrap(check(r, what))
    }

    fn raws(v: &[Expr]) -> Vec<Z3_ast> {
        v.iter().map(|e| e.ast).collect()
    }

    pub fn hash32(&self) -> u32 {
        unsafe { Z3_get_ast_hash(ctx(), self.ast) }
    }

    pub fn id(&self) -> u32 {
        unsafe { Z3_get_ast_id(ctx(), self.ast) }
    }

    pub fn ast_kind(&self) -> AstKind {
        match unsafe { z3_get_ast_kind_raw(ctx(), self.ast) } {
            0 => AstKind::Numeral,
            1 => AstKind::App,
            2 => AstKind::Var,
            3 => AstKind::Quantifier,
            _ => AstKind::Other,
        }
    }

    /// The de Bruijn index of a bound variable.
    pub fn var_index(&self) -> Option<u32> {
        if self.ast_kind() == AstKind::Var {
            Some(unsafe { Z3_get_index_value(ctx(), self.ast) })
        } else {
            None
        }
    }

    pub fn is_app(&self) -> bool {
        matches!(self.ast_kind(), AstKind::App | AstKind::Numeral)
    }

    pub fn is_quantifier(&self) -> bool {
        self.ast_kind() == AstKind::Quantifier
    }

    pub fn is_forall(&self) -> bool {
        self.is_quantifier() && unsafe { Z3_is_quantifier_forall(ctx(), self.ast) }
    }

    fn app(&self) -> Z3_app {
        unsafe { check(Z3_to_app(ctx(), self.ast), "to_app") }
    }

    pub fn decl(&self) -> FuncDecl {
        assert!(self.is_app(), "decl() of non-application {self}");
        unsafe { FuncDecl::new(Z3_get_app_decl(ctx(), self.app()), "get_app_decl") }
    }

    /// The operator of an application, or `Other` for non-applications.
    pub fn op(&self) -> Op {
        if !self.is_app() {
            return Op::Other(u32::MAX);
        }
        // Avoids reference counting a transient declaration.
        unsafe {
            let c = ctx_ref();
            let d = check(Z3_get_app_decl(c.ctx, self.app()), "get_app_decl");
            let k = z3_get_decl_kind_raw(c.ctx, d);
            if let Some(op) = c.ops.get().and_then(|ops| ops.get(&k)) {
                return *op;
            }
            let name = symbol_string(Z3_get_decl_name(c.ctx, d).unwrap());
            c.named_ops.get(name.as_str()).copied().unwrap_or(Op::Other(k))
        }
    }

    pub(crate) fn sort_kind_raw(&self) -> u32 {
        unsafe {
            let c = ctx();
            z3_get_sort_kind_raw(c, check(Z3_get_sort(c, self.ast), "get_sort"))
        }
    }

    pub fn num_args(&self) -> usize {
        if self.is_app() {
            unsafe { Z3_get_app_num_args(ctx(), self.app()) as usize }
        } else {
            0
        }
    }

    pub fn arg(&self, i: usize) -> Expr {
        unsafe { Expr::new(Z3_get_app_arg(ctx(), self.app(), i as u32), "get_app_arg") }
    }

    pub fn args(&self) -> Vec<Expr> {
        (0..self.num_args()).map(|i| self.arg(i)).collect()
    }

    pub fn sort(&self) -> Sort {
        unsafe { Sort::new(Z3_get_sort(ctx(), self.ast), "get_sort") }
    }

    pub fn is_bool(&self) -> bool {
        self.sort_kind_raw() == 1
    }

    pub fn is_bv(&self) -> bool {
        self.sort_kind_raw() == 4
    }

    pub fn is_array(&self) -> bool {
        self.sort_kind_raw() == 5
    }

    pub fn is_true(&self) -> bool {
        self.op() == Op::True
    }

    pub fn is_false(&self) -> bool {
        self.op() == Op::False
    }

    pub fn is_numeral(&self) -> bool {
        self.ast_kind() == AstKind::Numeral
    }

    /// Decimal string of a numeral.
    pub fn numeral_string(&self) -> Option<String> {
        if !self.is_numeral() {
            return None;
        }
        unsafe {
            let s = Z3_get_numeral_string(ctx(), self.ast);
            Some(CStr::from_ptr(s).to_string_lossy().into_owned())
        }
    }

    pub fn numeral_u64(&self) -> Option<u64> {
        let mut v: u64 = 0;
        if self.is_numeral() && unsafe { Z3_get_numeral_uint64(ctx(), self.ast, &mut v) } {
            Some(v)
        } else {
            None
        }
    }

    /// An uninterpreted constant: an application of a 0-ary uninterpreted
    /// declaration.
    pub fn is_const(&self) -> bool {
        self.is_app() && self.num_args() == 0 && self.op() == Op::Uninterpreted
    }

    pub fn name(&self) -> String {
        self.decl().name()
    }

    //^------------------------------------------------------------------------^
    // construction

    pub fn bool_val(b: bool) -> Expr {
        unsafe {
            if b {
                Expr::new(Z3_mk_true(ctx()), "mk_true")
            } else {
                Expr::new(Z3_mk_false(ctx()), "mk_false")
            }
        }
    }

    pub fn constant(name: &str, sort: &Sort) -> Expr {
        unsafe { Expr::new(Z3_mk_const(ctx(), symbol(name), sort.raw), "mk_const") }
    }

    pub fn bool_const(name: &str) -> Expr {
        Expr::constant(name, &Sort::bool())
    }

    pub fn bv_const(name: &str, width: u32) -> Expr {
        Expr::constant(name, &Sort::bv(width))
    }

    pub fn fresh_const(_prefix: &str, sort: &Sort) -> Expr {
        unsafe { Expr::new(Z3_mk_const(ctx(), internal_symbol(), sort.raw), "mk_const") }
    }

    pub fn fresh_bool(prefix: &str) -> Expr {
        Expr::fresh_const(prefix, &Sort::bool())
    }

    /// Numeral from a decimal string.
    pub fn numeral(s: &str, sort: &Sort) -> Expr {
        let c = cstr(s);
        unsafe { Expr::new(Z3_mk_numeral(ctx(), c.as_ptr(), sort.raw), "mk_numeral") }
    }

    pub fn bv_val_u64(v: u64, width: u32) -> Expr {
        unsafe { Expr::new(Z3_mk_unsigned_int64(ctx(), v, Sort::bv(width).raw), "mk_uint64") }
    }

    pub fn not_raw(&self) -> Expr {
        unsafe { Expr::new(Z3_mk_not(ctx(), self.ast), "mk_not") }
    }

    pub fn and_raw(v: &[Expr]) -> Expr {
        let r = Expr::raws(v);
        unsafe { Expr::new(Z3_mk_and(ctx(), r.len() as u32, r.as_ptr()), "mk_and") }
    }

    pub fn or_raw(v: &[Expr]) -> Expr {
        let r = Expr::raws(v);
        unsafe { Expr::new(Z3_mk_or(ctx(), r.len() as u32, r.as_ptr()), "mk_or") }
    }

    pub fn eq_raw(&self, o: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_eq(ctx(), self.ast, o.ast), "mk_eq") }
    }

    pub fn distinct_raw(v: &[Expr]) -> Expr {
        let r = Expr::raws(v);
        unsafe { Expr::new(Z3_mk_distinct(ctx(), r.len() as u32, r.as_ptr()), "mk_distinct") }
    }

    pub fn ite(c: &Expr, t: &Expr, e: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_ite(ctx(), c.ast, t.ast, e.ast), "mk_ite") }
    }

    pub fn implies(&self, o: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_implies(ctx(), self.ast, o.ast), "mk_implies") }
    }

    pub fn xor(&self, o: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_xor(ctx(), self.ast, o.ast), "mk_xor") }
    }

    pub fn iff(&self, o: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_iff(ctx(), self.ast, o.ast), "mk_iff") }
    }

    pub fn select(&self, i: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_select(ctx(), self.ast, i.ast), "mk_select") }
    }

    pub fn store(&self, i: &Expr, v: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_store(ctx(), self.ast, i.ast, v.ast), "mk_store") }
    }

    pub fn const_array(domain: &Sort, v: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_const_array(ctx(), domain.raw, v.ast), "mk_const_array") }
    }

    pub fn concat(&self, o: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_concat(ctx(), self.ast, o.ast), "mk_concat") }
    }

    pub fn extract(&self, hi: u32, lo: u32) -> Expr {
        unsafe { Expr::new(Z3_mk_extract(ctx(), hi, lo, self.ast), "mk_extract") }
    }

    pub fn sign_ext(&self, n: u32) -> Expr {
        unsafe { Expr::new(Z3_mk_sign_ext(ctx(), n, self.ast), "mk_sign_ext") }
    }

    pub fn zero_ext(&self, n: u32) -> Expr {
        unsafe { Expr::new(Z3_mk_zero_ext(ctx(), n, self.ast), "mk_zero_ext") }
    }

    pub fn repeat(&self, n: u32) -> Expr {
        unsafe { Expr::new(Z3_mk_repeat(ctx(), n, self.ast), "mk_repeat") }
    }

    pub fn rotate_left(&self, n: u32) -> Expr {
        unsafe { Expr::new(Z3_mk_rotate_left(ctx(), n, self.ast), "mk_rotate_left") }
    }

    pub fn rotate_right(&self, n: u32) -> Expr {
        unsafe { Expr::new(Z3_mk_rotate_right(ctx(), n, self.ast), "mk_rotate_right") }
    }

    pub fn ext_rotate_left(&self, o: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_ext_rotate_left(ctx(), self.ast, o.ast), "mk_ext_rotate_left") }
    }

    pub fn ext_rotate_right(&self, o: &Expr) -> Expr {
        unsafe { Expr::new(Z3_mk_ext_rotate_right(ctx(), self.ast, o.ast), "mk_ext_rotate_right") }
    }

    pub fn bvredor(&self) -> Expr {
        unsafe { Expr::new(Z3_mk_bvredor(ctx(), self.ast), "mk_bvredor") }
    }

    pub fn bvredand(&self) -> Expr {
        unsafe { Expr::new(Z3_mk_bvredand(ctx(), self.ast), "mk_bvredand") }
    }

    pub fn bvcomp(&self, o: &Expr) -> Expr {
        // Z3's C API has no bvcomp constructor; build it through the parser's
        // builtin declaration by applying the decl of a parsed sample.
        let w = self.sort().bv_size();
        let src = format!(
            "(declare-const a (_ BitVec {w})) (declare-const b (_ BitVec {w})) (assert (= #b1 (bvcomp a b)))"
        );
        let v = parse_smtlib2(&src).expect("parse bvcomp sample");
        let comp = v[0].arg(1);
        comp.decl().apply(&[self.clone(), o.clone()])
    }

    pub fn bvnot(&self) -> Expr {
        unsafe { Expr::new(Z3_mk_bvnot(ctx(), self.ast), "mk_bvnot") }
    }

    pub fn bvneg(&self) -> Expr {
        unsafe { Expr::new(Z3_mk_bvneg(ctx(), self.ast), "mk_bvneg") }
    }

    pub fn substitute(&self, from: &[Expr], to: &[Expr]) -> Expr {
        assert_eq!(from.len(), to.len());
        if from.is_empty() {
            return self.clone();
        }
        let f = Expr::raws(from);
        let t = Expr::raws(to);
        unsafe {
            Expr::new(
                Z3_substitute(ctx(), self.ast, f.len() as u32, f.as_ptr(), t.as_ptr()),
                "substitute",
            )
        }
    }

    /// Replaces the de Bruijn variables of a quantifier body.
    pub fn substitute_vars(&self, to: &[Expr]) -> Expr {
        let t = Expr::raws(to);
        unsafe {
            Expr::new(
                Z3_substitute_vars(ctx(), self.ast, t.len() as u32, t.as_ptr()),
                "substitute_vars",
            )
        }
    }

    /// Rebuilds an application or quantifier with new arguments (body).
    pub fn update_term(&self, args: &[Expr]) -> Expr {
        let r = Expr::raws(args);
        unsafe { Expr::new(Z3_update_term(ctx(), self.ast, r.len() as u32, r.as_ptr()), "update_term") }
    }

    pub fn simplify(&self) -> Expr {
        unsafe { Expr::new(Z3_simplify(ctx(), self.ast), "simplify") }
    }

    pub fn simplify_with(&self, p: &Params) -> Expr {
        unsafe { Expr::new(Z3_simplify_ex(ctx(), self.ast, p.raw), "simplify_ex") }
    }

    pub(crate) fn binder_sorts(&self) -> Vec<Sort> {
        assert!(self.is_quantifier());
        unsafe {
            (0..Z3_get_quantifier_num_bound(ctx(), self.ast))
                .map(|i| Sort::new(Z3_get_quantifier_bound_sort(ctx(), self.ast, i), "get_quantifier_bound_sort"))
                .collect()
        }
    }

    pub fn quantifier_body(&self) -> Expr {
        unsafe { Expr::new(Z3_get_quantifier_body(ctx(), self.ast), "get_quantifier_body") }
    }

    pub fn forall(vars: &[Expr], body: &Expr) -> Expr {
        Expr::quantify(true, vars, body)
    }

    pub fn exists(vars: &[Expr], body: &Expr) -> Expr {
        Expr::quantify(false, vars, body)
    }

    fn quantify(forall: bool, vars: &[Expr], body: &Expr) -> Expr {
        if vars.is_empty() {
            return body.clone();
        }
        let apps: Vec<Z3_app> = vars.iter().map(|v| v.app()).collect();
        unsafe {
            Expr::new(
                Z3_mk_quantifier_const(
                    ctx(),
                    forall,
                    0,
                    apps.len() as u32,
                    apps.as_ptr(),
                    0,
                    std::ptr::null(),
                    body.ast,
                ),
                "mk_quantifier_const",
            )
        }
    }

    /// SMT-LIB2 rendering.
    pub fn to_smt2(&self) -> String {
        unsafe {
            CStr::from_ptr(Z3_ast_to_string(ctx(), self.ast))
                .to_string_lossy()
                .into_owned()
        }
    }
}

macro_rules! bv_binops {
    ($($name:ident => $f:ident),* $(,)?) => {
        impl Expr {
            $(
                pub fn $name(&self, o: &Expr) -> Expr {
                    unsafe { Expr::new($f(ctx(), self.ast, o.ast), stringify!($f)) }
                }
            )*
        }
    };
}

bv_binops! {
    bvadd => Z3_mk_bvadd, bvsub => Z3_mk_bvsub, bvmul => Z3_mk_bvmul,
    bvsdiv => Z3_mk_bvsdiv, bvudiv => Z3_mk_bvudiv, bvsrem => Z3_mk_bvsrem,
    bvurem => Z3_mk_bvurem, bvsmod => Z3_mk_bvsmod,
    bvule => Z3_mk_bvule, bvsle => Z3_mk_bvsle, bvuge => Z3_mk_bvuge, bvsge => Z3_mk_bvsge,
    bvult => Z3_mk_bvult, bvslt => Z3_mk_bvslt, bvugt => Z3_mk_bvugt, bvsgt => Z3_mk_bvsgt,
    bvand => Z3_mk_bvand, bvor => Z3_mk_bvor, bvxor => Z3_mk_bvxor,
    bvnand => Z3_mk_bvnand, bvnor => Z3_mk_bvnor, bvxnor => Z3_mk_bvxnor,
    bvshl => Z3_mk_bvshl, bvlshr => Z3_mk_bvlshr, bvashr => Z3_mk_bvashr,
}

impl Clone for Expr {
    fn clone(&self) -> Expr {
        Expr::wrap(self.ast)
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        // The context outlives every thread's terms (it is leaked), except at
        // thread teardown, where the thread-local slot may already be gone.
        let _ = CTX.try_with(|cell| {
            if let Ok(b) = cell.try_borrow() {
                if let Some(c) = *b {
                    unsafe { Z3_dec_ref(c.ctx, self.ast) };
                }
            }
        });
    }
}

impl PartialEq for Expr {
    fn eq(&self, o: &Expr) -> bool {
        self.ast == o.ast
    }
}

impl Eq for Expr {}

impl Hash for Expr {
    fn hash<H: Hasher>(&self, h: &mut H) {
        (self.ast.as_ptr() as usize).hash(h)
    }
}

/// Arbitrary but stable order: by Z3 hash, then by id.
impl Ord for Expr {
    fn cmp(&self, o: &Expr) -> std::cmp::Ordering {
        (self.hash32(), self.id()).cmp(&(o.hash32(), o.id()))
    }
}

impl PartialOrd for Expr {
    fn partial_cmp(&self, o: &Expr) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_smt2())
    }
}

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_smt2())
    }
}

//^----------------------------------------------------------------------------^
// Sort

pub struct Sort {
    raw: Z3_sort,
}

impl Sort {
    fn new(r: Option<Z3_sort>, what: &str) -> Sort {
        let raw = check(r, what);
        unsafe { Z3_inc_ref(ctx(), Z3_sort_to_ast(ctx(), raw).unwrap()) };
        Sort { raw }
    }

    fn ast(&self) -> Z3_ast {
        unsafe { Z3_sort_to_ast(ctx(), self.raw).unwrap() }
    }

    pub fn bool() -> Sort {
        unsafe { Sort::new(Z3_mk_bool_sort(ctx()), "mk_bool_sort") }
    }

    pub fn bv(width: u32) -> Sort {
        unsafe { Sort::new(Z3_mk_bv_sort(ctx(), width), "mk_bv_sort") }
    }

    pub fn array(domain: &Sort, range: &Sort) -> Sort {
        unsafe { Sort::new(Z3_mk_array_sort(ctx(), domain.raw, range.raw), "mk_array_sort") }
    }

    pub fn uninterpreted(name: &str) -> Sort {
        unsafe { Sort::new(Z3_mk_uninterpreted_sort(ctx(), symbol(name)), "mk_uninterpreted_sort") }
    }

    pub fn kind(&self) -> SortKind {
        match unsafe { z3_get_sort_kind_raw(ctx(), self.raw) } {
            0 => SortKind::Uninterpreted,
            1 => SortKind::Bool,
            4 => SortKind::Bv,
            5 => SortKind::Array,
            _ => SortKind::Other,
        }
    }

    pub fn is_bool(&self) -> bool {
        self.kind() == SortKind::Bool
    }

    pub fn bv_size(&self) -> u32 {
        unsafe { Z3_get_bv_sort_size(ctx(), self.raw) }
    }

    pub fn array_domain(&self) -> Sort {
        unsafe { Sort::new(Z3_get_array_sort_domain(ctx(), self.raw), "get_array_sort_domain") }
    }

    pub fn array_range(&self) -> Sort {
        unsafe { Sort::new(Z3_get_array_sort_range(ctx(), self.raw), "get_array_sort_range") }
    }

    pub fn name(&self) -> String {
        unsafe { symbol_string(Z3_get_sort_name(ctx(), self.raw).unwrap()) }
    }
}

impl Clone for Sort {
    fn clone(&self) -> Sort {
        unsafe { Z3_inc_ref(ctx(), self.ast()) };
        Sort { raw: self.raw }
    }
}

impl Drop for Sort {
    fn drop(&mut self) {
        let _ = CTX.try_with(|cell| {
            if let Ok(b) = cell.try_borrow() {
                if let Some(c) = *b {
                    unsafe { Z3_dec_ref(c.ctx, Z3_sort_to_ast(c.ctx, self.raw).unwrap()) };
                }
            }
        });
    }
}

impl PartialEq for Sort {
    fn eq(&self, o: &Sort) -> bool {
        self.raw == o.raw
    }
}

impl Eq for Sort {}

impl Hash for Sort {
    fn hash<H: Hasher>(&self, h: &mut H) {
        (self.raw.as_ptr() as usize).hash(h)
    }
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = unsafe { CStr::from_ptr(Z3_sort_to_string(ctx(), self.raw)) };
        f.write_str(&s.to_string_lossy())
    }
}

impl fmt::Debug for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

//^----------------------------------------------------------------------------^
// FuncDecl

pub struct FuncDecl {
    raw: Z3_func_decl,
}

impl FuncDecl {
    fn new(r: Option<Z3_func_decl>, what: &str) -> FuncDecl {
        let raw = check(r, what);
        unsafe { Z3_inc_ref(ctx(), Z3_func_decl_to_ast(ctx(), raw).unwrap()) };
        FuncDecl { raw }
    }

    fn ast(&self) -> Z3_ast {
        unsafe { Z3_func_decl_to_ast(ctx(), self.raw).unwrap() }
    }

    pub fn new_fun(name: &str, domain: &[Sort], range: &Sort) -> FuncDecl {
        Self::with_symbol(symbol(name), domain, range)
    }

    pub(crate) fn fresh(domain: &[Sort], range: &Sort) -> FuncDecl {
        Self::with_symbol(internal_symbol(), domain, range)
    }

    fn with_symbol(name: Z3_symbol, domain: &[Sort], range: &Sort) -> FuncDecl {
        let d: Vec<Z3_sort> = domain.iter().map(|s| s.raw).collect();
        unsafe {
            FuncDecl::new(
                Z3_mk_func_decl(ctx(), name, d.len() as u32, d.as_ptr(), range.raw),
                "mk_func_decl",
            )
        }
    }

    fn raw_kind(&self) -> u32 {
        unsafe { z3_get_decl_kind_raw(ctx(), self.raw) }
    }

    pub fn op(&self) -> Op {
        let c = ctx_ref();
        let k = self.raw_kind();
        if let Some(op) = c.ops.get().and_then(|ops| ops.get(&k)) {
            return *op;
        }
        if let Some(op) = c.named_ops.get(self.name().as_str()) {
            return *op;
        }
        Op::Other(k)
    }

    pub fn name(&self) -> String {
        unsafe { symbol_string(Z3_get_decl_name(ctx(), self.raw).unwrap()) }
    }

    pub fn arity(&self) -> usize {
        unsafe { Z3_get_arity(ctx(), self.raw) as usize }
    }

    pub fn domain(&self, i: usize) -> Sort {
        unsafe { Sort::new(Z3_get_domain(ctx(), self.raw, i as u32), "get_domain") }
    }

    pub fn range(&self) -> Sort {
        unsafe { Sort::new(Z3_get_range(ctx(), self.raw), "get_range") }
    }

    pub fn num_params(&self) -> usize {
        unsafe { Z3_get_decl_num_parameters(ctx(), self.raw) as usize }
    }

    pub fn int_param(&self, i: usize) -> i32 {
        unsafe { Z3_get_decl_int_parameter(ctx(), self.raw, i as u32) }
    }

    pub fn apply(&self, args: &[Expr]) -> Expr {
        let r = Expr::raws(args);
        unsafe { Expr::new(Z3_mk_app(ctx(), self.raw, r.len() as u32, r.as_ptr()), "mk_app") }
    }
}

impl Clone for FuncDecl {
    fn clone(&self) -> FuncDecl {
        unsafe { Z3_inc_ref(ctx(), self.ast()) };
        FuncDecl { raw: self.raw }
    }
}

impl Drop for FuncDecl {
    fn drop(&mut self) {
        let _ = CTX.try_with(|cell| {
            if let Ok(b) = cell.try_borrow() {
                if let Some(c) = *b {
                    unsafe { Z3_dec_ref(c.ctx, Z3_func_decl_to_ast(c.ctx, self.raw).unwrap()) };
                }
            }
        });
    }
}

impl PartialEq for FuncDecl {
    fn eq(&self, o: &FuncDecl) -> bool {
        self.raw == o.raw
    }
}

impl Eq for FuncDecl {}

impl Hash for FuncDecl {
    fn hash<H: Hasher>(&self, h: &mut H) {
        (self.raw.as_ptr() as usize).hash(h)
    }
}

impl fmt::Display for FuncDecl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = unsafe { CStr::from_ptr(Z3_func_decl_to_string(ctx(), self.raw)) };
        f.write_str(&s.to_string_lossy())
    }
}

impl fmt::Debug for FuncDecl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

//^----------------------------------------------------------------------------^
// Params

pub struct Params {
    raw: Z3_params,
}

impl Params {
    pub fn new() -> Params {
        unsafe {
            let raw = check(Z3_mk_params(ctx()), "mk_params");
            Z3_params_inc_ref(ctx(), raw);
            Params { raw }
        }
    }

    pub fn set_bool(&mut self, k: &str, v: bool) -> &mut Params {
        unsafe { Z3_params_set_bool(ctx(), self.raw, symbol(k), v) };
        self
    }

    pub fn set_u32(&mut self, k: &str, v: u32) -> &mut Params {
        unsafe { Z3_params_set_uint(ctx(), self.raw, symbol(k), v) };
        self
    }

    pub fn set_symbol(&mut self, k: &str, v: &str) -> &mut Params {
        unsafe { Z3_params_set_symbol(ctx(), self.raw, symbol(k), symbol(v)) };
        self
    }
}

impl Default for Params {
    fn default() -> Self {
        Params::new()
    }
}

impl Drop for Params {
    fn drop(&mut self) {
        let _ = CTX.try_with(|cell| {
            if let Ok(b) = cell.try_borrow() {
                if let Some(c) = *b {
                    unsafe { Z3_params_dec_ref(c.ctx, self.raw) };
                }
            }
        });
    }
}

//^----------------------------------------------------------------------------^
// Model

pub struct Model {
    raw: Z3_model,
}

impl Model {
    fn new(raw: Z3_model) -> Model {
        unsafe { Z3_model_inc_ref(ctx(), raw) };
        Model { raw }
    }

    /// Evaluates e in the model. With `completion`, unassigned constants get
    /// default values.
    pub fn eval(&self, e: &Expr, completion: bool) -> Expr {
        let mut out: Option<Z3_ast> = None;
        let ok = unsafe {
            Z3_model_eval(
                ctx(),
                self.raw,
                e.ast,
                completion,
                &mut out as *mut Option<Z3_ast> as *mut Z3_ast,
            )
        };
        if !ok {
            panic!("model evaluation failed for {e}");
        }
        Expr::new(out, "model_eval")
    }

    /// Constants (0-ary declarations) interpreted by the model.
    pub fn const_decls(&self) -> Vec<FuncDecl> {
        unsafe {
            let n = Z3_model_get_num_consts(ctx(), self.raw);
            (0..n)
                .map(|i| FuncDecl::new(Z3_model_get_const_decl(ctx(), self.raw, i), "model_get_const_decl"))
                .collect()
        }
    }
}

impl Clone for Model {
    fn clone(&self) -> Model {
        Model::new(self.raw)
    }
}

impl Drop for Model {
    fn drop(&mut self) {
        let _ = CTX.try_with(|cell| {
            if let Ok(b) = cell.try_borrow() {
                if let Some(c) = *b {
                    unsafe { Z3_model_dec_ref(c.ctx, self.raw) };
                }
            }
        });
    }
}

impl fmt::Display for Model {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = unsafe { CStr::from_ptr(Z3_model_to_string(ctx(), self.raw)) };
        f.write_str(&s.to_string_lossy())
    }
}

//^----------------------------------------------------------------------------^
// Solver

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckResult {
    Sat,
    Unsat,
    Unknown,
}

impl fmt::Display for CheckResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            CheckResult::Sat => "sat",
            CheckResult::Unsat => "unsat",
            CheckResult::Unknown => "unknown",
        })
    }
}

fn lbool(r: Z3_lbool) -> CheckResult {
    match r {
        1 => CheckResult::Sat,
        -1 => CheckResult::Unsat,
        _ => CheckResult::Unknown,
    }
}

pub struct RawSolver {
    raw: Z3_solver,
}

impl RawSolver {
    fn from_raw(raw: Option<Z3_solver>) -> RawSolver {
        let raw = check(raw, "mk_solver");
        unsafe { Z3_solver_inc_ref(ctx(), raw) };
        RawSolver { raw }
    }

    pub fn new() -> RawSolver {
        unsafe { RawSolver::from_raw(Z3_mk_solver(ctx())) }
    }

    pub fn for_logic(logic: &str) -> RawSolver {
        unsafe { RawSolver::from_raw(Z3_mk_solver_for_logic(ctx(), symbol(logic))) }
    }

    pub fn from_tactic(t: &Tactic) -> RawSolver {
        unsafe { RawSolver::from_raw(Z3_mk_solver_from_tactic(ctx(), t.raw)) }
    }

    pub fn set_params(&self, p: &Params) {
        unsafe { Z3_solver_set_params(ctx(), self.raw, p.raw) }
    }

    pub fn push(&self) {
        unsafe { Z3_solver_push(ctx(), self.raw) }
    }

    pub fn pop(&self) {
        unsafe { Z3_solver_pop(ctx(), self.raw, 1) }
    }

    pub fn add(&self, e: &Expr) {
        self.try_add(e).expect("invalid solver assertion");
    }

    pub fn try_add(&self, e: &Expr) -> Result<(), String> {
        if !e.is_bool() {
            return Err(format!("expected a Boolean assertion, got {e}"));
        }
        let c = ctx();
        unsafe {
            Z3_solver_assert(c, self.raw, e.ast);
            let code = Z3_get_error_code(c);
            if code != ErrorCode::Ok {
                let msg = CStr::from_ptr(Z3_get_error_msg(c, code)).to_string_lossy().into_owned();
                Z3_set_error(c, ErrorCode::Ok);
                return Err(msg);
            }
        }
        Ok(())
    }

    pub fn check(&self, assumptions: &[Expr]) -> CheckResult {
        let r = Expr::raws(assumptions);
        let res = unsafe {
            if r.is_empty() {
                Z3_solver_check(ctx(), self.raw)
            } else {
                Z3_solver_check_assumptions(ctx(), self.raw, r.len() as u32, r.as_ptr())
            }
        };
        lbool(res)
    }

    pub fn model(&self) -> Model {
        unsafe { Model::new(check(Z3_solver_get_model(ctx(), self.raw), "solver_get_model")) }
    }

    pub fn unsat_core(&self) -> Vec<Expr> {
        unsafe { AstVector::new(Z3_solver_get_unsat_core(ctx(), self.raw)).to_vec() }
    }

    pub fn assertions(&self) -> Vec<Expr> {
        unsafe { AstVector::new(Z3_solver_get_assertions(ctx(), self.raw)).to_vec() }
    }

    pub fn reason_unknown(&self) -> String {
        unsafe {
            CStr::from_ptr(Z3_solver_get_reason_unknown(ctx(), self.raw))
                .to_string_lossy()
                .into_owned()
        }
    }

    pub fn to_smt2(&self) -> String {
        unsafe {
            CStr::from_ptr(Z3_solver_to_string(ctx(), self.raw))
                .to_string_lossy()
                .into_owned()
        }
    }
}

impl Default for RawSolver {
    fn default() -> Self {
        RawSolver::new()
    }
}

impl Drop for RawSolver {
    fn drop(&mut self) {
        let _ = CTX.try_with(|cell| {
            if let Ok(b) = cell.try_borrow() {
                if let Some(c) = *b {
                    unsafe { Z3_solver_dec_ref(c.ctx, self.raw) };
                }
            }
        });
    }
}

//^----------------------------------------------------------------------------^
// AstVector (internal)

struct AstVector {
    raw: Z3_ast_vector,
}

impl AstVector {
    fn new(r: Option<Z3_ast_vector>) -> AstVector {
        let raw = check(r, "ast_vector");
        unsafe { Z3_ast_vector_inc_ref(ctx(), raw) };
        AstVector { raw }
    }

    fn to_vec(&self) -> Vec<Expr> {
        unsafe {
            let n = Z3_ast_vector_size(ctx(), self.raw);
            (0..n)
                .map(|i| Expr::new(Z3_ast_vector_get(ctx(), self.raw, i), "ast_vector_get"))
                .collect()
        }
    }
}

impl Drop for AstVector {
    fn drop(&mut self) {
        unsafe { Z3_ast_vector_dec_ref(ctx(), self.raw) }
    }
}

//^----------------------------------------------------------------------------^
// Tactic, Goal

pub struct Tactic {
    raw: Z3_tactic,
}

impl Tactic {
    fn from_raw(r: Option<Z3_tactic>, what: &str) -> Tactic {
        let raw = check(r, what);
        unsafe { Z3_tactic_inc_ref(ctx(), raw) };
        Tactic { raw }
    }

    pub fn new(name: &str) -> Tactic {
        let n = cstr(name);
        unsafe { Tactic::from_raw(Z3_mk_tactic(ctx(), n.as_ptr()), "mk_tactic") }
    }

    pub fn and_then(&self, o: &Tactic) -> Tactic {
        unsafe { Tactic::from_raw(Z3_tactic_and_then(ctx(), self.raw, o.raw), "tactic_and_then") }
    }

    pub fn repeat(&self, max: u32) -> Tactic {
        unsafe { Tactic::from_raw(Z3_tactic_repeat(ctx(), self.raw, max), "tactic_repeat") }
    }

    /// Applies the tactic to a goal containing the given formulas and returns
    /// the resulting subgoals, each as a single formula.
    pub fn apply(&self, formulas: &[Expr]) -> Vec<Expr> {
        unsafe {
            let c = ctx();
            let g = check(Z3_mk_goal(c, false, false, false), "mk_goal");
            Z3_goal_inc_ref(c, g);
            for f in formulas {
                Z3_goal_assert(c, g, f.ast);
            }
            let r = check(Z3_tactic_apply(c, self.raw, g), "tactic_apply");
            Z3_apply_result_inc_ref(c, r);
            let n = Z3_apply_result_get_num_subgoals(c, r);
            let mut out = Vec::new();
            for i in 0..n {
                let sg = check(Z3_apply_result_get_subgoal(c, r, i), "get_subgoal");
                Z3_goal_inc_ref(c, sg);
                let sz = Z3_goal_size(c, sg);
                let fs: Vec<Expr> = (0..sz)
                    .map(|j| Expr::new(Z3_goal_formula(c, sg, j), "goal_formula"))
                    .collect();
                out.push(crate::expr::mk_and(&fs));
                Z3_goal_dec_ref(c, sg);
            }
            Z3_apply_result_dec_ref(c, r);
            Z3_goal_dec_ref(c, g);
            out
        }
    }
}

impl Drop for Tactic {
    fn drop(&mut self) {
        let _ = CTX.try_with(|cell| {
            if let Ok(b) = cell.try_borrow() {
                if let Some(c) = *b {
                    unsafe { Z3_tactic_dec_ref(c.ctx, self.raw) };
                }
            }
        });
    }
}

//^----------------------------------------------------------------------------^
// Fixedpoint

pub struct Fixedpoint {
    raw: Z3_fixedpoint,
}

impl Fixedpoint {
    pub fn new() -> Fixedpoint {
        unsafe {
            let raw = check(Z3_mk_fixedpoint(ctx()), "mk_fixedpoint");
            Z3_fixedpoint_inc_ref(ctx(), raw);
            Fixedpoint { raw }
        }
    }

    pub fn set_params(&self, p: &Params) {
        unsafe { Z3_fixedpoint_set_params(ctx(), self.raw, p.raw) }
    }

    pub fn register_relation(&self, f: &FuncDecl) {
        unsafe { Z3_fixedpoint_register_relation(ctx(), self.raw, f.raw) }
    }

    pub fn add_rule(&self, rule: &Expr, name: &str) {
        unsafe { Z3_fixedpoint_add_rule(ctx(), self.raw, rule.ast, Some(symbol(name))) }
    }

    pub fn query(&self, q: &Expr) -> CheckResult {
        lbool(unsafe { Z3_fixedpoint_query(ctx(), self.raw, q.ast) })
    }

    pub fn answer(&self) -> Expr {
        unsafe { Expr::new(Z3_fixedpoint_get_answer(ctx(), self.raw), "fixedpoint_get_answer") }
    }

    pub fn reason_unknown(&self) -> String {
        unsafe {
            CStr::from_ptr(Z3_fixedpoint_get_reason_unknown(ctx(), self.raw))
                .to_string_lossy()
                .into_owned()
        }
    }

    pub fn to_smt2(&self) -> String {
        unsafe {
            CStr::from_ptr(Z3_fixedpoint_to_string(ctx(), self.raw, 0, std::ptr::null_mut()))
                .to_string_lossy()
                .into_owned()
        }
    }
}

impl Default for Fixedpoint {
    fn default() -> Self {
        Fixedpoint::new()
    }
}

impl Drop for Fixedpoint {
    fn drop(&mut self) {
        let _ = CTX.try_with(|cell| {
            if let Ok(b) = cell.try_borrow() {
                if let Some(c) = *b {
                    unsafe { Z3_fixedpoint_dec_ref(c.ctx, self.raw) };
                }
            }
        });
    }
}

//^----------------------------------------------------------------------------^
// Parsing and misc

/// Parses SMT-LIB2 text and returns the asserted formulas.
pub fn parse_smtlib2(src: &str) -> Result<Vec<Expr>, String> {
    let s = cstr(src);
    let c = ctx();
    unsafe {
        let r = Z3_parse_smtlib2_string(
            c,
            s.as_ptr(),
            0,
            std::ptr::null(),
            std::ptr::null(),
            0,
            std::ptr::null(),
            std::ptr::null(),
        );
        let code = Z3_get_error_code(c);
        if r.is_none() || code != ErrorCode::Ok {
            let msg = CStr::from_ptr(Z3_get_error_msg(c, code))
                .to_string_lossy()
                .into_owned();
            Z3_set_error(c, ErrorCode::Ok);
            return Err(msg);
        }
        Ok(AstVector::new(r).to_vec())
    }
}

/// Renders assertions as an SMT-LIB2 benchmark.
pub fn benchmark_to_smtlib(name: &str, logic: &str, assertions: &[Expr]) -> String {
    let (rest, last) = match assertions.split_last() {
        Some((l, r)) => (r.to_vec(), l.clone()),
        None => (vec![], Expr::bool_val(true)),
    };
    let r = Expr::raws(&rest);
    let n = cstr(name);
    let l = cstr(logic);
    let st = cstr("unknown");
    let attr = cstr("");
    unsafe {
        CStr::from_ptr(Z3_benchmark_to_smtlib_string(
            ctx(),
            n.as_ptr(),
            l.as_ptr(),
            st.as_ptr(),
            attr.as_ptr(),
            r.len() as u32,
            r.as_ptr(),
            last.ast,
        ))
        .to_string_lossy()
        .into_owned()
    }
}

pub fn version() -> (u32, u32, u32) {
    let (mut a, mut b, mut c, mut d) = (0, 0, 0, 0);
    unsafe { Z3_get_version(&mut a, &mut b, &mut c, &mut d) };
    (a, b, c)
}
