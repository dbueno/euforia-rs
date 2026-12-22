# Semantic audit

Audited the existing release binary (Z3 4.16.0) and source at 3833f5d. Generated 600 two-Boolean-state transition systems under `tmp/euforia-rs-semantic-audit` on the build volume, computed exact reachability by graph closure, and compared verdicts with `--verify-invariant`. All completed verdicts agreed with the oracle. The run exposed failures to produce verdicts, detailed below.

## Findings

1. **Empty initial set causes a panic.** A system with `:init false`, `:trans (= xp x)`, and `:invar-property false` is vacuously safe but exits 42 after `negation of empty cube`. The checker can construct an empty bad-state cube and `Cube::negation` asserts it is nonempty (src/cube.rs:105-109). This occurred in 105 generated safe systems. The minimal reproducer is `empty-init.vmt`.

2. **An empty unsat core is treated as a fatal error.** For a transition relation that forbids predecessors of the bad state, `solve_relative` can be UNSAT independently of assumptions. It prints `core is empty (T inconsistent? cores disabled?)` and exits 1 (src/checker.rs:439-445). Reproducer `graph-081.vmt` is safe by exact graph reachability. This also occurred in `graph-177.vmt`.

3. **Some finite, safe systems do not converge promptly.** `terminal-bad.vmt` has initial `!x`, the only transition `!x & xp`, and property `!x`. It is unsafe with a one-step trace, but generated bad cubes repeat indefinitely until the two-second guard fires. `false-trans.vmt` is safe, yet repeats bad cubes under the same guard. The generated graph run had 27 one-second timeouts. These are bounded observations, so they establish pathological progress, not nontermination.

4. **The fresh array-select option can produce a false safe verdict.** `fresh-select.vmt` initializes `select(a,0)=0`, updates `a' = store(a,0,1)`, and asks whether `select(a,0)=0` always holds. The default run correctly reports a one-step counterexample. With `--abstract-selects-freshly`, the checker reports `true(unreach-call)`. With `--verify-invariant`, its proposed invariant fails concrete consecution. The fresh select is a 0-ary constant (src/abstraction.rs:313-318,341-352), which loses the dependency on its array and index. This is a confirmed unsound verdict for that option.

5. **Quoted operator names are parsed as builtins.** The parser strips `|...|` from an application head before operator dispatch (src/vmt.rs:393-459). A user-defined function named `|bvadd|` therefore becomes addition. `quoted-function.vmt` is unsafe because an unconstrained function can return a nonzero value, but the checker reports safe. Z3 independently returns SAT for `(distinct (|bvadd| #b00 #b00) #b00)`.

6. **Certain legal SMT-LIB bit-vector operators are parsed with incorrect arity.** `bvnand`, `bvnor`, and `bvxnor` use `left_chain` (src/vmt.rs:600-602), although each is binary. A three-argument `bvnand` is accepted and computes a left fold, changing the model instead of rejecting the input. This is a parser semantic error. It was identified by code inspection and has no checker verdict reproducer in this audit.

## Limits and disk use

The 600-model run was restricted to two Boolean state variables and used a one-second per-instance timeout. Its oracle did not exercise bit-vectors, arrays, or background assertions. The release binary predates any source changes, and no code was modified. The audit directory peaked at 2.8 MiB. Bulk generated cases were removed after preserving the named reproducers.

## Final follow-up

All six original findings now have fixes on `fix/semantic-audit`. The progress failure came from asserting `trans_rest` in the blocked-state solver. That caused reachable states without outgoing transitions to appear blocked. The solver now uses frame constraints and background assertions.

The release unit, API, and lit tests pass. The continued audit reran all 600 exact-reachability Boolean graphs against the patched binary with `--verify-invariant`. All 600 completed within the one-second per-case guard and matched the oracle. The named reproducers also return the expected verdicts. The generated suite covers two Boolean state variables with partial, total, and deterministic transitions. Its result does not establish correctness for larger state spaces, bit-vectors, arrays, or background assertions.

Build output occupied 53 MiB on Shampoo. The audit directory peaked at 5.4 MiB during the continued run.
