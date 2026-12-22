//! VMT parsing.
//!
//! VMT is SMT-LIB2 in which `define-fun` bodies carry annotations:
//! `(! x :next x+)` declares state variable x with next-state copy x+, and
//! `:init`, `:trans`, and `:invar-property 0` mark the initial states,
//! transition relation, and invariant property.
//!
//! The C++ euforia parsed VMT with MathSAT, which is lenient (it ignores the
//! declared sort of a `define-fun`, and skips stray tokens between commands)
//! and normalizes terms as it builds them. This parser mimics both: terms are
//! built directly in the operator subset that MathSAT produces, e.g. `bvugt`
//! becomes `bvult` with swapped arguments and `distinct` becomes pairwise
//! disequalities.

use std::collections::HashMap;
use std::fmt;

use crate::expr::{df_iter, mk_and, mk_or};
use crate::z3::{Expr, FuncDecl, Sort};

#[derive(Debug)]
pub struct ParseError(pub String);

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "VMT parse error: {}", self.0)
    }
}

impl std::error::Error for ParseError {}

type Result<T> = std::result::Result<T, ParseError>;

fn err<T>(msg: impl Into<String>) -> Result<T> {
    Err(ParseError(msg.into()))
}

//^----------------------------------------------------------------------------^
// s-expressions

#[derive(Clone, Debug)]
pub enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

impl Sexp {
    fn atom(&self) -> Option<&str> {
        match self {
            Sexp::Atom(s) => Some(s),
            _ => None,
        }
    }

    fn list(&self) -> Option<&[Sexp]> {
        match self {
            Sexp::List(v) => Some(v),
            _ => None,
        }
    }
}

impl fmt::Display for Sexp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sexp::Atom(s) => f.write_str(s),
            Sexp::List(v) => {
                f.write_str("(")?;
                for (i, s) in v.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" ")?;
                    }
                    write!(f, "{s}")?;
                }
                f.write_str(")")
            }
        }
    }
}

enum Tok {
    Open,
    Close,
    Atom(String),
}

fn tokenize(src: &str) -> Result<Vec<Tok>> {
    let b = src.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        match c {
            b'(' => {
                toks.push(Tok::Open);
                i += 1;
            }
            b')' => {
                toks.push(Tok::Close);
                i += 1;
            }
            b';' => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            c if c.is_ascii_whitespace() => i += 1,
            b'|' => {
                let start = i;
                i += 1;
                while i < b.len() && b[i] != b'|' {
                    i += 1;
                }
                if i >= b.len() {
                    return err("unterminated |quoted symbol|");
                }
                i += 1;
                toks.push(Tok::Atom(src[start..i].to_string()));
            }
            b'"' => {
                let start = i;
                i += 1;
                loop {
                    if i >= b.len() {
                        return err("unterminated string literal");
                    }
                    if b[i] == b'"' {
                        if i + 1 < b.len() && b[i + 1] == b'"' {
                            i += 2;
                            continue;
                        }
                        i += 1;
                        break;
                    }
                    i += 1;
                }
                toks.push(Tok::Atom(src[start..i].to_string()));
            }
            _ => {
                let start = i;
                while i < b.len() {
                    let c = b[i];
                    if c.is_ascii_whitespace() || c == b'(' || c == b')' || c == b';' {
                        break;
                    }
                    i += 1;
                }
                toks.push(Tok::Atom(src[start..i].to_string()));
            }
        }
    }
    Ok(toks)
}

/// Parses the top-level commands. Stray atoms and unmatched closing
/// parentheses between commands are skipped, and an unterminated final
/// command is dropped, as MathSAT does.
pub fn parse_commands(src: &str) -> Result<Vec<Sexp>> {
    let toks = tokenize(src)?;
    let mut out = Vec::new();
    let mut stack: Vec<Vec<Sexp>> = Vec::new();
    for t in toks {
        match t {
            Tok::Open => stack.push(Vec::new()),
            Tok::Close => {
                if let Some(done) = stack.pop() {
                    let s = Sexp::List(done);
                    match stack.last_mut() {
                        Some(parent) => parent.push(s),
                        None => out.push(s),
                    }
                }
            }
            Tok::Atom(a) => {
                if let Some(parent) = stack.last_mut() {
                    parent.push(Sexp::Atom(a));
                }
            }
        }
    }
    Ok(out)
}

fn strip_bars(s: &str) -> &str {
    if s.len() >= 2 && s.starts_with('|') && s.ends_with('|') {
        &s[1..s.len() - 1]
    } else {
        s
    }
}

//^----------------------------------------------------------------------------^
// term building

/// An annotated term found while parsing, e.g. `(! t :next x)` yields
/// `(t, "next", "x")`.
pub struct Annotation {
    pub term: Expr,
    pub key: String,
    pub value: String,
}

/// Local bindings from `let`, quantifiers, and macro parameters.
type Scope = HashMap<String, std::result::Result<Expr, String>>;

enum Binding {
    Const(Expr),
    Fun(FuncDecl),
    /// A parameterized `define-fun`: parameter names and sorts, and body.
    Macro(Vec<(String, Sort)>, Sexp),
}

pub struct Builder {
    globals: HashMap<String, Binding>,
    /// Cache of 0-ary `define-fun` bodies, which must be built only once.
    defs: HashMap<String, Sexp>,
    def_cache: HashMap<String, Expr>,
    sorts: HashMap<String, Sort>,
    pub annotations: Vec<Annotation>,
}

impl Default for Builder {
    fn default() -> Self {
        Builder::new()
    }
}

impl Builder {
    pub fn new() -> Builder {
        Builder {
            globals: HashMap::new(),
            defs: HashMap::new(),
            def_cache: HashMap::new(),
            sorts: HashMap::new(),
            annotations: Vec::new(),
        }
    }

    pub fn run(&mut self, cmds: &[Sexp]) -> Result<()> {
        for cmd in cmds {
            self.command(cmd)?;
        }
        // Build every 0-ary definition so that annotations inside them are
        // recorded, in file order.
        let mut names: Vec<(usize, String)> = Vec::new();
        for (i, cmd) in cmds.iter().enumerate() {
            if let Some(v) = cmd.list() {
                if v.first().and_then(|s| s.atom()) == Some("define-fun") && v.len() >= 5 {
                    if let (Some(n), Some(p)) = (v[1].atom(), v[2].list()) {
                        if p.is_empty() {
                            names.push((i, strip_bars(n).to_string()));
                        }
                    }
                }
            }
        }
        for (_, n) in names {
            self.get_def(&n)?;
        }
        Ok(())
    }

    fn command(&mut self, cmd: &Sexp) -> Result<()> {
        let v = match cmd.list() {
            Some(v) if !v.is_empty() => v,
            _ => return Ok(()),
        };
        let head = v[0].atom().unwrap_or("");
        match head {
            "declare-fun" => {
                if v.len() < 4 {
                    return err(format!("malformed declare-fun: {cmd}"));
                }
                let name = strip_bars(v[1].atom().unwrap_or("")).to_string();
                let params = v[2].list().ok_or_else(|| ParseError(format!("bad declare-fun: {cmd}")))?;
                let range = self.sort(&v[3])?;
                if params.is_empty() {
                    self.globals.insert(name.clone(), Binding::Const(Expr::constant(&name, &range)));
                } else {
                    let dom: Vec<Sort> = params.iter().map(|p| self.sort(p)).collect::<Result<_>>()?;
                    self.globals
                        .insert(name.clone(), Binding::Fun(FuncDecl::new_fun(&name, &dom, &range)));
                }
            }
            "declare-const" => {
                if v.len() < 3 {
                    return err(format!("malformed declare-const: {cmd}"));
                }
                let name = strip_bars(v[1].atom().unwrap_or("")).to_string();
                let s = self.sort(&v[2])?;
                self.globals.insert(name.clone(), Binding::Const(Expr::constant(&name, &s)));
            }
            "define-fun" => {
                if v.len() < 5 {
                    return err(format!("malformed define-fun: {cmd}"));
                }
                let name = strip_bars(v[1].atom().unwrap_or("")).to_string();
                let params = v[2].list().ok_or_else(|| ParseError(format!("bad define-fun: {cmd}")))?;
                // The declared result sort (v[3]) is ignored, as MathSAT does.
                if params.is_empty() {
                    self.defs.insert(name, v[4].clone());
                } else {
                    let mut ps = Vec::new();
                    for p in params {
                        let pv = p.list().ok_or_else(|| ParseError(format!("bad parameter in {cmd}")))?;
                        if pv.len() != 2 {
                            return err(format!("bad parameter in {cmd}"));
                        }
                        ps.push((strip_bars(pv[0].atom().unwrap_or("")).to_string(), self.sort(&pv[1])?));
                    }
                    self.globals.insert(name, Binding::Macro(ps, v[4].clone()));
                }
            }
            "define-sort"
                if v.len() >= 4 => {
                    if let (Some(n), Some(p)) = (v[1].atom(), v[2].list()) {
                        if p.is_empty() {
                            let s = self.sort(&v[3])?;
                            self.sorts.insert(strip_bars(n).to_string(), s);
                        }
                    }
                }
            // Assertions and solver commands carry no VMT meaning.
            _ => {}
        }
        Ok(())
    }

    fn get_def(&mut self, name: &str) -> Result<Option<Expr>> {
        if let Some(e) = self.def_cache.get(name) {
            return Ok(Some(e.clone()));
        }
        let body = match self.defs.get(name) {
            Some(b) => b.clone(),
            None => return Ok(None),
        };
        let mut env = Vec::new();
        let e = self.term(&body, &mut env)?;
        self.def_cache.insert(name.to_string(), e.clone());
        Ok(Some(e))
    }

    fn sort(&self, s: &Sexp) -> Result<Sort> {
        match s {
            Sexp::Atom(a) => match strip_bars(a) {
                "Bool" => Ok(Sort::bool()),
                "Int" | "Real" => err(format!("unsupported sort {a} (euforia handles Bool, BitVec, Array)")),
                other => self
                    .sorts
                    .get(other)
                    .cloned()
                    .ok_or_else(|| ParseError(format!("unknown sort {a}"))),
            },
            Sexp::List(v) => {
                let h = v.first().and_then(|x| x.atom()).unwrap_or("");
                if h == "_" && v.len() == 3 && v[1].atom() == Some("BitVec") {
                    let w = parse_u32(&v[2])?;
                    Ok(Sort::bv(w))
                } else if h == "Array" && v.len() == 3 {
                    Ok(Sort::array(&self.sort(&v[1])?, &self.sort(&v[2])?))
                } else {
                    err(format!("unsupported sort {s}"))
                }
            }
        }
    }

    fn lookup(&mut self, name: &str, env: &mut [Scope]) -> Result<Expr> {
        for scope in env.iter().rev() {
            if let Some(e) = scope.get(name) {
                return e.clone().map_err(ParseError);
            }
        }
        if let Some(e) = self.get_def(name)? {
            return Ok(e);
        }
        match self.globals.get(name) {
            Some(Binding::Const(e)) => Ok(e.clone()),
            Some(Binding::Fun(_)) | Some(Binding::Macro(..)) => {
                err(format!("function {name} used without arguments"))
            }
            None => match name {
                "true" => Ok(Expr::bool_val(true)),
                "false" => Ok(Expr::bool_val(false)),
                _ => err(format!("unknown symbol {name}")),
            },
        }
    }

    fn term(&mut self, s: &Sexp, env: &mut Vec<Scope>) -> Result<Expr> {
        match s {
            Sexp::Atom(a) => self.atom_term(a, env),
            Sexp::List(v) => {
                if v.is_empty() {
                    return err("empty application");
                }
                match &v[0] {
                    Sexp::Atom(h) => {
                        let h = h.as_str();
                        match h {
                            "!" => {
                                let t = self.term(&v[1], env)?;
                                let mut i = 2;
                                while i < v.len() {
                                    let key = v[i].atom().unwrap_or("").trim_start_matches(':').to_string();
                                    let value = if i + 1 < v.len() && !v[i + 1].atom().is_some_and(|a| a.starts_with(':')) {
                                        i += 1;
                                        v[i].to_string()
                                    } else {
                                        String::new()
                                    };
                                    self.annotations.push(Annotation { term: t.clone(), key, value });
                                    i += 1;
                                }
                                Ok(t)
                            }
                            "let" => {
                                let binds = v[1].list().ok_or_else(|| ParseError(format!("bad let: {s}")))?;
                                let mut scope = HashMap::new();
                                for b in binds {
                                    let bv = b.list().ok_or_else(|| ParseError(format!("bad let binding: {s}")))?;
                                    let name = strip_bars(bv[0].atom().unwrap_or("")).to_string();
                                    // An unbuildable binding (e.g. an integer) is an
                                    // error only if it is used.
                                    let val = self.term(&bv[1], env).map_err(|e| e.0);
                                    scope.insert(name, val);
                                }
                                env.push(scope);
                                let r = self.term(&v[2], env);
                                env.pop();
                                r
                            }
                            "exists" | "forall" => {
                                let binds = v[1].list().ok_or_else(|| ParseError(format!("bad quantifier: {s}")))?;
                                let mut scope = HashMap::new();
                                let mut vars = Vec::new();
                                for b in binds {
                                    let bv = b.list().ok_or_else(|| ParseError(format!("bad binder: {s}")))?;
                                    let name = strip_bars(bv[0].atom().unwrap_or("")).to_string();
                                    let srt = self.sort(&bv[1])?;
                                    let c = Expr::fresh_const(&name, &srt);
                                    scope.insert(name, Ok(c.clone()));
                                    vars.push(c);
                                }
                                env.push(scope);
                                let body = self.term(&v[2], env);
                                env.pop();
                                let body = body?;
                                Ok(if h == "exists" { Expr::exists(&vars, &body) } else { Expr::forall(&vars, &body) })
                            }
                            "_" => self.indexed_constant(v),
                            _ => {
                                let args: Vec<Expr> =
                                    v[1..].iter().map(|a| self.term(a, env)).collect::<Result<_>>()?;
                                self.apply(strip_bars(h), &args, s)
                            }
                        }
                    }
                    Sexp::List(hv) => {
                        let args: Vec<Expr> = v[1..].iter().map(|a| self.term(a, env)).collect::<Result<_>>()?;
                        let hh = hv.first().and_then(|x| x.atom()).unwrap_or("");
                        if hh == "_" {
                            self.indexed_apply(hv, &args, s)
                        } else if hh == "as" && hv.len() == 3 && hv[1].atom() == Some("const") {
                            let srt = self.sort(&hv[2])?;
                            if args.len() != 1 {
                                return err(format!("bad const array: {s}"));
                            }
                            Ok(Expr::const_array(&srt.array_domain(), &args[0]))
                        } else {
                            err(format!("unsupported application head in {s}"))
                        }
                    }
                }
            }
        }
    }

    fn atom_term(&mut self, a: &str, env: &mut [Scope]) -> Result<Expr> {
        if let Some(bits) = a.strip_prefix("#b") {
            return bv_from_radix(bits, 2, bits.len() as u32);
        }
        if let Some(hex) = a.strip_prefix("#x") {
            return bv_from_radix(hex, 16, 4 * hex.len() as u32);
        }
        // Declared symbols may start with a digit, as MathSAT allows.
        match self.lookup(strip_bars(a), env) {
            Err(_) if a.bytes().all(|c| c.is_ascii_digit() || c == b'.') => {
                err(format!("integer literal {a} is not supported (euforia handles Bool, BitVec, Array)"))
            }
            r => r,
        }
    }

    /// `(_ bvN w)`
    fn indexed_constant(&self, v: &[Sexp]) -> Result<Expr> {
        if v.len() == 3 {
            if let Some(n) = v[1].atom().and_then(|a| a.strip_prefix("bv")) {
                let w = parse_u32(&v[2])?;
                return Ok(Expr::numeral(&normalize_numeral(n, w)?, &Sort::bv(w)));
            }
        }
        err(format!("unsupported indexed constant {}", Sexp::List(v.to_vec())))
    }

    fn indexed_apply(&self, head: &[Sexp], args: &[Expr], s: &Sexp) -> Result<Expr> {
        let name = head.get(1).and_then(|x| x.atom()).unwrap_or("");
        let idx: Vec<u32> = head[2..].iter().map(parse_u32).collect::<Result<_>>()?;
        let one = |args: &[Expr]| -> Result<Expr> {
            if args.len() == 1 {
                Ok(args[0].clone())
            } else {
                err(format!("wrong number of arguments in {s}"))
            }
        };
        match (name, idx.as_slice()) {
            ("extract", [hi, lo]) => Ok(one(args)?.extract(*hi, *lo)),
            ("zero_extend", [n]) => Ok(if *n == 0 { one(args)? } else { one(args)?.zero_ext(*n) }),
            ("sign_extend", [n]) => Ok(if *n == 0 { one(args)? } else { one(args)?.sign_ext(*n) }),
            ("repeat", [n]) => {
                let a = one(args)?;
                let mut r = a.clone();
                for _ in 1..*n {
                    r = r.concat(&a);
                }
                Ok(r)
            }
            ("rotate_left", [n]) => Ok(crate::expr::rotate_left(&one(args)?, *n)),
            ("rotate_right", [n]) => {
                let a = one(args)?;
                let w = a.sort().bv_size();
                Ok(crate::expr::rotate_left(&a, (w - (*n % w)) % w))
            }
            _ => err(format!("unsupported indexed operator in {s}")),
        }
    }

    fn apply(&mut self, h: &str, args: &[Expr], s: &Sexp) -> Result<Expr> {
        if self.globals.contains_key(h) {
            return self.apply_declared(h, args, s);
        }
        let n = args.len();
        let arity = |k: usize| -> Result<()> {
            if n == k {
                Ok(())
            } else {
                err(format!("{h} expects {k} arguments: {s}"))
            }
        };
        let left_chain = |f: &dyn Fn(&Expr, &Expr) -> Expr| -> Result<Expr> {
            if n < 2 {
                return err(format!("{h} expects at least 2 arguments: {s}"));
            }
            let mut r = args[0].clone();
            for a in &args[1..] {
                r = f(&r, a);
            }
            Ok(r)
        };
        Ok(match h {
            "not" => {
                arity(1)?;
                crate::expr::expr_not(&args[0])
            }
            "and" => mk_and(&by_id(args)),
            "or" => mk_or(&by_id(args)),
            "=>" => {
                if n < 2 {
                    return err(format!("=> expects at least 2 arguments: {s}"));
                }
                // right associative: a => (b => c)
                let mut r = args[n - 1].clone();
                for a in args[..n - 1].iter().rev() {
                    r = mk_or(&[a.not_raw(), r]);
                }
                r
            }
            "xor" => left_chain(&|a, b| a.eq_raw(b).not_raw())?,
            "=" => {
                if n < 2 {
                    return err(format!("= expects at least 2 arguments: {s}"));
                }
                let sort = args[0].sort();
                if args[1..].iter().any(|arg| arg.sort() != sort) {
                    return err(format!("= expects arguments of the same sort: {s}"));
                }
                let eqs: Vec<Expr> = args.windows(2).map(|w| w[0].eq_raw(&w[1])).collect();
                mk_and(&eqs)
            }
            "distinct" => {
                let mut v = Vec::new();
                for i in 0..n {
                    for j in i + 1..n {
                        v.push(args[i].eq_raw(&args[j]).not_raw());
                    }
                }
                mk_and(&v)
            }
            "ite" => {
                arity(3)?;
                if !args[0].is_bool() || args[1].sort() != args[2].sort() {
                    return err(format!("ite expects a Boolean condition and branches of the same sort: {s}"));
                }
                if args[1] == args[2] || args[0].is_true() {
                    args[1].clone()
                } else if args[0].is_false() {
                    args[2].clone()
                } else {
                    Expr::ite(&args[0], &args[1], &args[2])
                }
            }
            "bvnot" => {
                arity(1)?;
                args[0].bvnot()
            }
            "bvneg" => {
                arity(1)?;
                args[0].bvneg()
            }
            "bvand" => left_chain(&|a, b| commute(a, b, Expr::bvand))?,
            "bvor" => left_chain(&|a, b| commute(a, b, Expr::bvor))?,
            "bvxor" => left_chain(&|a, b| commute(a, b, Expr::bvxor))?,
            "bvnand" => { arity(2)?; commute(&args[0], &args[1], Expr::bvand).bvnot() },
            "bvnor" => { arity(2)?; commute(&args[0], &args[1], Expr::bvor).bvnot() },
            "bvxnor" => { arity(2)?; commute(&args[0], &args[1], Expr::bvxor).bvnot() },
            "bvadd" => left_chain(&|a, b| commute(a, b, Expr::bvadd))?,
            "bvsub" => left_chain(&|a, b| a.bvsub(b))?,
            "bvmul" => left_chain(&|a, b| commute(a, b, Expr::bvmul))?,
            "bvudiv" => left_chain(&|a, b| a.bvudiv(b))?,
            "bvsdiv" => left_chain(&|a, b| a.bvsdiv(b))?,
            "bvurem" => left_chain(&|a, b| a.bvurem(b))?,
            "bvsrem" => left_chain(&|a, b| a.bvsrem(b))?,
            "bvsmod" => left_chain(&|a, b| a.bvsmod(b))?,
            "bvshl" => left_chain(&|a, b| a.bvshl(b))?,
            "bvlshr" => left_chain(&|a, b| a.bvlshr(b))?,
            "bvashr" => left_chain(&|a, b| a.bvashr(b))?,
            "concat" => left_chain(&|a, b| a.concat(b))?,
            "bvult" => {
                arity(2)?;
                args[0].bvult(&args[1])
            }
            "bvule" => {
                arity(2)?;
                args[0].bvule(&args[1])
            }
            "bvugt" => {
                arity(2)?;
                args[1].bvult(&args[0])
            }
            "bvuge" => {
                arity(2)?;
                args[1].bvule(&args[0])
            }
            "bvslt" => {
                arity(2)?;
                args[0].bvslt(&args[1])
            }
            "bvsle" => {
                arity(2)?;
                args[0].bvsle(&args[1])
            }
            "bvsgt" => {
                arity(2)?;
                args[1].bvslt(&args[0])
            }
            "bvsge" => {
                arity(2)?;
                args[1].bvsle(&args[0])
            }
            "bvcomp" => {
                arity(2)?;
                Expr::ite(&args[0].eq_raw(&args[1]), &Expr::bv_val_u64(1, 1), &Expr::bv_val_u64(0, 1))
            }
            "bvredor" => {
                arity(1)?;
                let w = args[0].sort().bv_size();
                Expr::ite(
                    &args[0].eq_raw(&Expr::bv_val_u64(0, w)),
                    &Expr::bv_val_u64(0, 1),
                    &Expr::bv_val_u64(1, 1),
                )
            }
            "bvredand" => {
                arity(1)?;
                let w = args[0].sort().bv_size();
                let ones = Expr::bv_val_u64(0, w).bvnot().simplify();
                Expr::ite(&args[0].eq_raw(&ones), &Expr::bv_val_u64(1, 1), &Expr::bv_val_u64(0, 1))
            }
            "select" => {
                arity(2)?;
                args[0].select(&args[1])
            }
            "store" => {
                arity(3)?;
                args[0].store(&args[1], &args[2])
            }
            _ => return err(format!("unsupported operator {h} in {s}")),
        })
    }

    fn apply_declared(&mut self, h: &str, args: &[Expr], s: &Sexp) -> Result<Expr> {
        let n = args.len();
        if let Some(b) = self.globals.get(h) {
            match b {
                Binding::Fun(f) => {
                    if f.arity() != n {
                        return err(format!("wrong number of arguments to {h}: {s}"));
                    }
                    return Ok(f.apply(args));
                }
                Binding::Macro(params, body) => {
                    if params.len() != n {
                        return err(format!("wrong number of arguments to {h}: {s}"));
                    }
                    let body = body.clone();
                    let scope: Scope =
                        params.iter().map(|(p, _)| p.clone()).zip(args.iter().cloned().map(Ok)).collect();
                    let mut env = vec![scope];
                    return self.term(&body, &mut env);
                }
                Binding::Const(_) => {}
            }
        }
        err(format!("unsupported operator {h} in {s}"))
    }
}

/// Operands of a Boolean connective in creation order, which puts declared
/// variables in declaration order, as MathSAT orders them. The model-based
/// justifier picks the first true disjunct, so this order matters.
fn by_id(args: &[Expr]) -> Vec<Expr> {
    let mut v = args.to_vec();
    v.sort_by_key(|e| e.id());
    v
}

/// Applies a commutative operator with its operands in a canonical order,
/// numerals first, so that `x + 1` and `1 + x` are the same term (as in
/// MathSAT).
fn commute(a: &Expr, b: &Expr, f: fn(&Expr, &Expr) -> Expr) -> Expr {
    let key = |e: &Expr| (!e.is_numeral(), e.id());
    if key(b) < key(a) {
        f(b, a)
    } else {
        f(a, b)
    }
}

fn parse_u32(s: &Sexp) -> Result<u32> {
    s.atom()
        .and_then(|a| a.parse().ok())
        .ok_or_else(|| ParseError(format!("expected a numeral, got {s}")))
}

/// Reduces a decimal numeral modulo 2^w, returning its decimal string.
fn normalize_numeral(n: &str, w: u32) -> Result<String> {
    if !n.bytes().all(|c| c.is_ascii_digit()) || n.is_empty() {
        return err(format!("bad bit-vector numeral bv{n}"));
    }
    // Z3 reduces numerals modulo the sort size itself.
    let _ = w;
    Ok(n.to_string())
}

fn bv_from_radix(digits: &str, radix: u32, width: u32) -> Result<Expr> {
    if width == 0 {
        return err("empty bit-vector literal");
    }
    // Convert to decimal by repeated multiplication on a digit vector.
    let mut dec: Vec<u8> = vec![0];
    for ch in digits.chars() {
        let d = ch
            .to_digit(radix)
            .ok_or_else(|| ParseError(format!("bad digit {ch} in bit-vector literal")))?;
        let mut carry = d;
        for x in dec.iter_mut().rev() {
            let v = *x as u32 * radix + carry;
            *x = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            dec.insert(0, (carry % 10) as u8);
            carry /= 10;
        }
    }
    let s: String = dec.iter().map(|d| char::from(b'0' + d)).collect();
    Ok(Expr::numeral(&s, &Sort::bv(width)))
}

//^----------------------------------------------------------------------------^
// VMT

/// The parts of a VMT model checking problem.
pub struct Vmt {
    /// (current, next) state variable pairs, in file order.
    pub state_vars: Vec<(Expr, Expr)>,
    pub init: Expr,
    pub trans: Expr,
    pub property: Expr,
    /// Background assertion, already instantiated with its arguments.
    pub background: Option<Expr>,
}

pub fn parse_vmt(src: &str) -> Result<Vmt> {
    let cmds = parse_commands(src)?;
    let mut b = Builder::new();
    b.run(&cmds)?;
    let mut constraints = Vec::new();
    let mut init = Vec::new();
    let mut trans = Vec::new();
    let mut property = None;
    let mut background = None;
    let mut background_args = HashMap::new();
    let mut state_vars: Vec<(Expr, Expr)> = Vec::new();
    let mut seen_next: HashMap<Expr, ()> = HashMap::new();
    for a in &b.annotations {
        match a.key.as_str() {
            "init" | "trans" => {
                if !a.term.is_bool() {
                    return err(format!(":{} annotation requires a Boolean term", a.key));
                }
                let terms = if a.key == "init" { &mut init } else { &mut trans };
                terms.push(a.term.clone());
            }
            "invar" => constraints.push(a.term.clone()),
            "invar-property" => {
                let idx: i64 = a
                    .value
                    .parse()
                    .map_err(|_| ParseError(format!("invalid property index {}", a.value)))?;
                if idx < 0 {
                    return err(format!("invalid property index {}", a.value));
                }
                if idx == 0 {
                    property = Some(a.term.clone());
                }
            }
            "next" => {
                if seen_next.insert(a.term.clone(), ()).is_some() {
                    continue;
                }
                let name = strip_bars(&a.value).to_string();
                let next = Expr::constant(&name, &a.term.sort());
                if !a.term.is_const() {
                    return err(format!(":next annotation on non-variable {}", a.term));
                }
                state_vars.push((a.term.clone(), next));
            }
            "background" => {
                if background.replace(a.term.clone()).is_some() {
                    return err("multiple :background assertions");
                }
            }
            "background-arg" => {
                let idx: usize = a
                    .value
                    .parse()
                    .map_err(|_| ParseError(format!("invalid background-arg index {}", a.value)))?;
                if background_args.insert(idx, a.term.clone()).is_some() {
                    return err(format!("duplicate :background-arg {idx}"));
                }
            }
            _ => {}
        }
    }
    if init.is_empty() {
        return err(":init not found");
    }
    if trans.is_empty() {
        return err(":trans not found");
    }
    let init = crate::expr::mk_and(&init);
    let trans = crate::expr::mk_and(&trans);
    let property = property.ok_or_else(|| ParseError(":invar-property not found".into()))?;
    if !background_args.is_empty() {
        let Some(bg) = background.as_ref().filter(|b| b.is_quantifier()) else {
            return err(":background-arg requires a quantified :background");
        };
        // Simplification can discard unused binders, changing argument positions.
        let sorts = bg.binder_sorts();
        if background_args.len() != sorts.len() {
            return err("wrong number of :background-arg annotations");
        }
        let mut args = Vec::new();
        for (i, sort) in sorts.iter().enumerate().rev() {
            let arg = background_args.remove(&i).ok_or_else(|| ParseError(format!("missing :background-arg {i}")))?;
            if arg.sort() != *sort {
                return err(format!("wrong sort for :background-arg {i}"));
            }
            args.push(arg);
        }
        background = Some(bg.quantifier_body().substitute_vars(&args));
    }
    if background.as_ref().is_some_and(|bg| !bg.is_bool()) {
        return err(":background requires a Boolean term");
    }
    let background = background.map(|bg| bg.simplify());
    for (annotation, term) in [
        (":init", Some(&init)),
        (":trans", Some(&trans)),
        (":invar-property", Some(&property)),
        (":background", background.as_ref()),
    ] {
        if term.is_some_and(|e| df_iter(e).iter().any(Expr::is_quantifier)) {
            return err(format!("quantified formulas are unsupported in {annotation}"));
        }
    }
    let current: std::collections::HashSet<_> = state_vars.iter().map(|(x, _)| x).collect();
    let validate = |name: &str, e: &Expr| {
        crate::xsys::validate_state_predicate(e, |x| current.contains(x))
            .map_err(|msg| ParseError(format!("{name}: {msg}")))
    };
    validate(":invar-property", &property)?;
    for constraint in &constraints {
        validate(":invar", constraint)?;
    }
    constraints.extend(background);
    let background = (!constraints.is_empty()).then(|| mk_and(&constraints));
    Ok(Vmt { state_vars, init, trans, property, background })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_simple_vmt() {
        let src = "(declare-fun x () (_ BitVec 8)) (declare-fun |x+| () (_ BitVec 8))
            (define-fun .s () (_ BitVec 8) (! x :next |x+|))
            (define-fun .i () Bool (! (= x #x00) :init true))
            (define-fun .t () Bool (! (= |x+| (bvadd x (_ bv1 8))) :trans true))
            (define-fun .p () Bool (! (bvugt x #b00000001) :invar-property 0))";
        let v = parse_vmt(src).unwrap();
        assert_eq!(v.state_vars.len(), 1);
        assert_eq!(v.state_vars[0].1.name(), "x+");
        assert_eq!(v.property.to_string(), "(bvult #x01 x)");
    }

    #[test]
    fn skips_stray_tokens_and_ignores_define_fun_sorts() {
        let src = "(declare-fun a () (_ BitVec 32)) BitVec 2)) (declare-fun |a+| () (_ BitVec 32))
            (define-fun .s () (_ BitVec 2) (! a :next |a+|))
            (define-fun .i () Bool (! (= .s (_ bv5 32)) :init true))
            (define-fun .t () Bool (! (= |a+| a) :trans true))
            (define-fun .p () Bool (! (= a a) :invar-property 0))";
        let v = parse_vmt(src).unwrap();
        assert_eq!(v.init.to_string(), "(= a #x00000005)");
    }

    #[test]
    fn quoted_builtins_resolve_without_declarations() {
        let vmt = parse_vmt(
            "(declare-fun x () Bool)
             (define-fun .i () Bool (! (|not| x) :init true))
             (define-fun .t () Bool (! true :trans true))
             (define-fun .p () Bool (! (= (|bvadd| #b01 #b01) #b10) :invar-property 0))",
        ).unwrap();
        assert_eq!(vmt.init.op(), crate::z3::Op::Not);
        assert!(vmt.property.simplify().is_true());
    }

    #[test]
    fn declared_function_shadows_builtin() {
        for (declaration, head) in [("bvadd", "bvadd"), ("|bvadd|", "bvadd"), ("bvadd", "|bvadd|")] {
            let src = format!("(declare-fun {declaration} ((_ BitVec 3) (_ BitVec 3)) (_ BitVec 3))
                (define-fun .i () Bool (! true :init true))
                (define-fun .t () Bool (! true :trans true))
                (define-fun .p () Bool (! (= ({head} #b001 #b001) #b010) :invar-property 0))");
            let vmt = parse_vmt(&src).unwrap();
            assert_eq!(vmt.property.arg(0).op(), crate::z3::Op::Uninterpreted);
        }
    }

    #[test]
    fn rejects_quantified_system_formulas() {
        let quantified = "(forall ((i (_ BitVec 3))) (= (bvand i i) i))";
        let plain = ["true"; 3];
        for (i, annotation) in [":init", ":trans", ":invar-property"].into_iter().enumerate() {
            let mut terms = plain;
            terms[i] = quantified;
            let [init, trans, property] = terms;
            let src = format!("(define-fun .i () Bool (! {init} :init true))
                (define-fun .t () Bool (! {trans} :trans true))
                (define-fun .p () Bool (! {property} :invar-property 0))");
            let error = parse_vmt(&src).err().expect("quantifier should be rejected");
            assert_eq!(error.0, format!("quantified formulas are unsupported in {annotation}"));
        }
    }
}
