# Semantic audit, round 2 (fan-out)

Second semantic audit of the Rust euforia port (branch `fix/semantic-audit`, release
binary rebuilt from the working tree). Four agents fanned out on four strategies:
SMT-LIB/VMT parser semantics, EUF abstraction/concretization round trip,
IC3/PDR checker + refinement core, and differential/black-box fuzzing against an
exact reachability oracle. Every finding below was re-confirmed by an independent run
of the release binary; every wrong verdict was checked against an exact oracle (state
enumeration) or the C++ reference (MathSAT-based), and every printed counterexample
was re-verified as a real concrete path in Z3.

Round 1 (SEMANTIC_AUDIT.md) fixed six bugs; this audit found four new confirmed
bugs and several observations. Verdict-soundness under the *default* invocation held
across ~15k oracle-compared runs; the new bugs are crashes, a spurious failure of the
`safety` net flag, and a parser name-collision, not false verdicts.

## Confirmed findings

### 1. Quantified formulas over bit-vector/array variables crash the tool (any mode)

A legal `(forall ((i (_ BitVec n))) …)` or `(exists …)` in the property, transition,
or init makes the tool panic during abstraction and exit 42:

```
z3 error in mk_eq: Sorts UBV3 and (_ BitVec 3) are incompatible
```

Reproducer `Agent1/quant.vmt` (property `(forall ((i (_ BitVec 3))) (= (bvand i i) i))`):

```
(declare-fun x () (_ BitVec 8)) (declare-fun xp () (_ BitVec 8))
(define-fun .s () (_ BitVec 8) (! x :next xp))
(define-fun .i () Bool (! (= x (_ bv0 8)) :init true))
(define-fun .t () Bool (! (= xp (bvadd x (_ bv1 8))) :trans true))
(define-fun .p () Bool (! (forall ((i (_ BitVec 3))) (= (bvand i i) i)) :invar-property 0))
```

The parser builds the quantifier correctly; the crash is in `src/abstraction.rs`: the
rewriter recurses into the quantifier body and abstracts the bound variable to the
uninterpreted `UBV3` sort, then rebuilds the quantifier with the original `(_ BitVec 3)`
binder — the next term construction mixes `UBV3` with `BV3` and the Z3 layer panics
(`src/z3.rs:269`). Boolean-bound quantifiers do not crash; the crash is specific to BV-/
array-sorted binders, the standard encoding for quantified BV/array properties. The
reference parses the same file without crashing. Fix belongs in the abstraction
(abstract-and-rebind quantifier bound variables), or the parser could reject quantified
formulas with a clean message.

### 2. `--no-abstract-arrays` panics on any system that must concretize a `store`

With `--no-abstract-arrays`, array sorts stay concrete but indices/values are still
abstracted to `UBV`, so any refinement query that concretizes a `store` dies with a Z3
sort mismatch and exit 42:

```
z3 error in mk_app: Sort mismatch at argument #1 for function
(declare-fun store ((Array UBV3 UBV3) UBV3 UBV3) (Array UBV3 UBV3))
supplied sort is (Array (_ BitVec 3) (_ BitVec 3))
```

Minimal reproducer `Agent2/noarr-store-crash.vmt` (array `a`, index `i`, an
`outp = select ap i` alongside `ap = store a …`): it is genuinely UNSAFE, returns
`false(unreach-call)` in default mode and in the C++ reference under *both* modes;
the Rust port's `--no-abstract-arrays` mode panics 3/3; a 40-run random array battery
crashed in 27/40 cases, and Agent 4's corpus reproduced it in 144/144. Root cause:
`src/abstraction.rs` `Op::Store` no-array branch (`:304`) builds `a[0].store(…)`
without registering the declaration for concretization (unlike the same file's no-array
`Op::ConstArray` branch at `:318`, and unlike C++ `visitSTORE`), and `rebuild` in
`src/expr.rs` handles `Op::Select` but not `Op::Store`, so concretize re-applies the
abstract-sort `store` decl. Fix: register `Conc::Decl(e.decl())` for the no-array store,
or add an `Op::Store` case to `rebuild`.

### 3. `--verify-invariant` spuriously fails on safe programs with a `:background` assertion

A safe program whose `:background` restricts the successor state space is proved
`true(unreach-call)` in plain mode (and by the reference) but fails verification with
exit 42:

```
euforia: invariant verification failed: consecution check (Inv & T & !Inv') is sat
```

Reproducer `Agent4/repro/bug2-background-verify-42.vmt` — init `x=0`, `x'=x+1`,
property `x != 2`, background `x < 2` (states are only {0,1}, so `x=2` is unreachable —
SAFE). Plain run: `true(unreach-call)` exit 0; the reference agrees in both modes. Root
cause: `src/lib.rs:95-113` `verify_invariant` adds the background unprimed, so the
consecution check is `bg ∧ Inv ∧ T ∧ ¬Inv'`; it must also prime the background
(`bg ∧ Inv ∧ T ∧ ¬(bg' ∧ Inv')`). Because the background is what rules out the successor
`x'=2`, the check is satisfiable and the safety net fails on genuinely-safe programs.
Agent 4's corpus reproduced it 44/44. (The plain checker verdict is correct — the bug is
in the verification mode only.)

### 4. User declarations whose names collide with builtins are silently discarded by the parser

The unquoted mirror of round 1's quoted-name fix. `apply` (`src/vmt.rs`) matches its
hard-coded builtin list (`bvadd`, `bvult`, `select`, `concat`, `not`, `and`, `=`, …)
before consulting user declarations, so

```
(declare-fun bvadd ((_ BitVec 8) (_ BitVec 8)) (_ BitVec 8))
…
(define-fun .t () Bool (! (= xp (bvadd x (_ bv0 8))) :trans true))
```

silently means builtin addition, not the user's function. With builtin semantics the
system is SAFE (`true(unreach-call)`); under the user's uninterpreted `bvadd` it is
UNSAFE. Tool comparison: Z3 accepts the redeclaration and honors the shadowing (the term
means the user's function); MathSAT/reference rejects the file (`bvadd' is a built-in
function`); the Rust port accepts the file and silently uses the builtin — matching
neither. Quoting only at the *use site* routes to the user function; quoting only the
*declaration* does not. Legality caveat: redeclaring a theory-builtin name violates
strict SMT-LIB, so this is "accepted-and-reinterpreted" rather than "legal construct
misread" — but it is exactly the class of the round-1 fix and the parser should either
reject builtin-name redefinitions (like MathSAT) or route user heads first (like Z3).
Reproducers `Agent1/shadow-unq.vmt`, `shadow-qdecl.vmt`, `shadow-quoted.vmt`, `clean.vmt`.

## Observations (not confirmed verdict bugs)

- **Shared-slow instance.** A 128-state system (`Agent4/repro/two156-f0.vmt`; 3-bit x,
  3-bit y, 1-bit b, ite/bvslt), oracle-proven UNSAFE, on which both the Rust port and the
  C++ reference fail to produce a verdict promptly (rs >15 s; the ref crashed on rerun,
  previously observed spinning >40 s). An inherited IC3+refinement performance pathology
  on that shape, not a port-vs-reference discrepancy.
- **Overflowing numerals** `(_ bv300 8)` wrap mod 2^8 (44), matching Z3 ground truth; the
  MathSAT-based reference rejects the input. The Rust port follows the language here.
- **Panic on ill-formed input.** 1-bit BV used as an `ite` condition, or an ill-typed
  `=` across widths, panics in the Z3 layer instead of a clean parse/type error
  (robustness nit; the input is not legal SMT-LIB).
- **`--use-only-bmc-refinement` slowdown.** On a 4-bit counter (~0.5 s default) this
  non-default flag takes ~43 s; it terminates with the correct verdict.
- **`--abstract-selects-freshly` is a silent no-op** — still parsed/printed but no longer
  read by `abstraction.rs` (leftover from round 1's removal).

## Where the tool held (negative results)

- **No wrong verdict under default invocation.** Across this audit's ~15k oracle-compared
  runs (round 1's 600 boolean graphs + BV arithmetic at widths 1–8, every div/rem/mod/
  shift/comparison, width-changing ops, arrays in default abstraction, inputs, guards,
  macros/let/define-fun, quoted names, background programs, alias spellings) every verdict
  matched the exact oracle; `--verify-invariant` never failed on a genuinely-safe
  non-background program; and no false counterexample (oracle-safe / tool-`false`) was
  observed — Agent 3 independently re-verified ~250 printed counterexamples as real
  concrete paths in Z3.
- **Checker/refinement core** (solve_relative, generalize_with_core, add_blocked_cube,
  propagate_blocked_cubes, get_bad_cube, preimage construction, BMC per-step renaming,
  Spacer interpolation, generalized_mus/EqualityResolver, model justifier) was port-diffed
  against the C++ source and differentially tested; no semantic divergence found on the
  tested space. The one deliberate divergence (preimage intersecting init treated as
  initial instead of C++'s `unknown`) is analyzed sound and never fired; it remains the
  widest-blast-radius spot if a per-step renaming error ever slipped in.

## Suggested fixes (one line each)

1. abstraction.rs: abstract/rebind quantifier bound variables (or reject quantified
   subformulas with a clean error).
2. abstraction.rs `Op::Store` no-array branch: register the concretization decl
   (`Conc::Decl(e.decl())`), or add `Op::Store` to `expr::rebuild`.
3. lib.rs `verify_invariant`: assert `prime(background)` in the consecution check.
4. vmt.rs `apply`: consult user `globals` for the head before the builtin match (or
   reject redefinitions of builtin names like MathSAT).

All reproducers, corpus scripts and per-strategy reports are in
`tmp/euforia-bug-hunt/` on the build volume (`Agent1..4/`, `AgentN-REPORT.md`).
