# Correctness review follow-up checklist

Validated against `61ad018` in release mode with linked Z3 4.16.0. The report used
`3833f5d` and identified its solver as 5.4.1. The linked runner and probes were
absent, so I reconstructed the Rust examples and VMT inputs from the report.
This checks the current checkout only. It does not establish a general absence
of incorrect default verdicts.

**17 examples reproduced, 1 required a variant (#18), and 4 passed (#13, #15,
#16, #19).** Reproduction includes unsupported inputs and inconclusive results.
Each number below matches the original report.

## Proof and input boundaries

- [x] **1. Candidate vocabulary.** Reject inputs, next variables, undeclared constants and non-Boolean clauses before initiation. The candidate a ⇒ ¬b′ can no longer hide the second transition of 00 → 10 → 11. See `src/lib.rs:124` and `tests/api.rs:210`.
- [x] **2. Priming.** Reject verification with pending variable edits in all profiles. After preparation, the system I = ¬a, T = a′, P = ¬a fails consecution. See `src/xsys.rs:157` and `tests/api.rs:227`.
- [x] **17. Background arguments.** Validate count, positions and sorts before simplification. The unused trailing binder in ∀a,b. f(a) no longer causes arguments x, ¬x to produce f(¬x). See `src/vmt.rs:880` and `tests/api.rs:368`.
- [x] **20. Assertion errors.** Reject #b01 as an assertion and surface Z3 errors immediately. Fallible insertion returns an error. Ordinary insertion fails at the call site. See `src/z3.rs:1233` and `tests/api.rs:196`.
- [x] **21. State-only properties.** Reject the property ¬(x ∧ i) when i is an input, through both VMT and Rust. See `src/vmt.rs:913`, `src/lib.rs:72` and `tests/api.rs:399`.
- [x] **22. State constraints.** Conjoin all `:invar` terms with the background. A constraint x excludes an initial state violating x and a successor violating x. See `src/vmt.rs:915` and `tests/api.rs:410`.

## Local reasoning

- [x] **3. Partial disjunction.** Complete the model consistently and preserve the expression if no witness branch is found. For (a ∧ b) ∨ ¬b with a true, the cube implies the goal.
- [x] **4. Boolean equality.** Fold a = a. For other Boolean equalities, fix one side to its model value and use the corresponding polarity of the other. See `src/justify.rs:226`.
- [x] **5. Cache reuse.** Reset traversal state for each output. The second justification of a ∧ b retains both literals. Tests for #3–5 check model satisfaction and UNSAT of C ∧ ¬G in a fresh solver. See `src/justify.rs:47` and `tests/api.rs:243`.
- [x] **6. Numeral identity.** Use the abstraction manager’s registered constants for preimage folding. Ordinary Booleans $Key and $Kind may coincide.
- [x] **7. Duplicates.** Fold repeated arguments of distinct to false. For #6–7 check UNSAT of the abstract background conjoined with original XOR simplified. See `src/abstraction.rs:605` and `tests/api.rs:280`.
- [x] **8. Solver scopes.** Restore both maps on pop. Test nested shadowing, inner-only entries and core decoding at `src/solver.rs:70` and `tests/api.rs:173`.
- [x] **9. Cyclic paths.** Reject self-loops and two-cube cycles before installing a path. An acyclic path ends without a successor. See `src/reach.rs:92` and `tests/api.rs:344`.

## Abstraction and refinement

- [x] **10. XOR.** Justify Rust XOR as negated equality. Two true stuttering bits violate XOR at step zero. See `src/justify.rs:170` and `tests/api.rs:270`.
- [x] **11. Rotations.** Lower indexed rotations before abstraction and handle variable counts. Verify the successor 001 → 010 at `src/abstraction.rs:103` and `tests/api.rs:299`.
- [x] **12. Native reads.** Retain the Boolean read even with a negated index. Check that projection implies a[true] and prove both index variants safe with redundant-lemma checks. See `src/model.rs:143` and `tests/api.rs:314`.
- [x] **14. Interpolation.** Fold addition of zero before abstraction. The reported f(x + 0) example now proves safe. A variant with x = 0, f(1) = 0 and property f(x + 1) = 0 still returns unknown on this Z3 build. The diagnostic names f. See `src/refine.rs:610` and `tests/api.rs:447`.
- [x] **18. Empty cores.** Detect an inconsistent background before refinement and return vacuous safety. The original Boolean example and the two-bit variant below both verify with zero refinements. See `src/lib.rs:72` and `tests/api.rs:426`.

During regression testing, `tests/lit/uautomizer_pex1_safe.c.vmt:1` repeated a
four-state path with no new lemma. When the same path stalls twice without
a new lemma or background fact, `src/refine.rs:86` now checks the whole
path. Both this benchmark and `tests/lit/uautomizer_pex1_safe.c.smt2.vmt:1`
produced verified invariants in targeted release runs.

### Reproducing #18

The unsigned inequalities have no simultaneous two-bit solution. Abstraction
allowed a candidate state on the baseline, so the concrete solver needed no state assumptions.

```smt2
(declare-fun x () (_ BitVec 2))
(declare-fun xn () (_ BitVec 2))
(define-fun .x () (_ BitVec 2) (! x :next xn))
(define-fun .b () Bool (! (and (bvult x #b10) (bvugt x #b01)) :background true))
(define-fun .i () Bool (! true :init true))
(define-fun .t () Bool (! (= xn x) :trans true))
(define-fun .p () Bool (! (= x #b00) :invar-property 0))
```

## Passing regressions retained from the baseline

- [x] **13. Native store.** Replay the one-step array write against the concrete initial condition, transition and property violation in both array modes. See `src/expr.rs:384` and `tests/api.rs:461`.
- [x] **15. Successor background.** With B = I = P = ¬x and T = x′, the successor violates B′. Verified true is correct under the current contract. See `src/lib.rs:124` and `tests/api.rs:46`.
- [x] **16. BMC renaming.** Constrain every renamed state with B. Force a violation of B separately at each of three time points and require UNSAT. See `src/refine.rs:479` and `src/refine.rs:754`.
- [x] **19. Quantified properties.** Require a specific unsupported-quantifier parse error before abstraction. See `src/vmt.rs:905` and `tests/api.rs:486`.

## Repeat the checks

```sh
direnv exec . cargo test --lib --bins --test api --test lit
direnv exec . cargo test --release --lib --bins --test api --test lit
```

The lit suite checks expected verdicts and verifies returned invariants.
For J = P ∧ clauses, initiation and consecution require UNSAT of
B ∧ I ∧ ¬J and B ∧ J ∧ T ∧ B′ ∧ ¬J′. For witnesses, check I, B at every
state, T with fresh inputs per edge, and final ¬P. Keep fixed function
interpretations shared across frames. A single infeasible trace cannot
establish safety.
