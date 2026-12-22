# euforia-rs

A Rust port of [euforia](https://github.com/dbueno/euforia), a model checker
for VMT transition systems over bit-vectors and arrays. euforia abstracts the
bit-vector operators of a system into uninterpreted functions, runs IC3/PDR
on the abstraction, and refines it lazily with lemmas learned from spurious
abstract counterexamples (Bueno and Sakallah, "euforia: Complete Software
Model Checking with Uninterpreted Functions", VMCAI 2019).

## Building

Everything comes from the Nix flake:

```sh
nix develop          # Rust toolchain, Z3 4.16, the C++ reference, lit
cargo build --release
```

or `nix build` for the binary alone. `nix build .#euforia-ref` builds the
C++ euforia from upstream source (pinned to the commit in `./euforia`),
patched for current compilers (`nix/euforia-ref.patch`).

## Usage

```sh
euforia [options] FILE.vmt
```

It prints `true(unreach-call)` if the invariant property holds and
`false(unreach-call)` if it fails. Useful options:

- `-w`: print the invariant or the counterexample
- `--verify-invariant`: check that the invariant found is inductive on the
  concrete (bit-level) system; exit 42 if not. The check is bit-precise and
  can take far longer than the search itself, e.g. on multiplier circuits.
- `--true-exit-status=N`, `--false-exit-status=N`: exit codes for the two
  verdicts
- `-v N`: log progress to stderr

## Input and proof semantics

The selected property (`:invar-property 0`) and each `:invar` constraint
must be Boolean predicates over current state variables. Inputs may occur
in transitions. A property that mentions an input or next-state variable
is rejected. Quantified state formulas are unsupported.

Every `:invar` constraint is conjoined with the optional `:background`
assertion. The resulting predicate must hold initially and at each
successor. An inconsistent background gives an empty state space, so
every safety property holds vacuously. For a quantified background template,
supply one `:background-arg` per binder, numbered from zero in declaration
order, including unused binders. Instantiation precedes simplification.

User-defined functions are supported, though Spacer may be unable to
interpolate a particular query. If refinement exhausts its interpolation
modes without a valid interpolant, the CLI reports `unknown` and exits 42.

Rust callers can use `try_check` to handle invalid properties and
`Solver::try_add` to handle invalid assertions. The convenience wrappers
`check` and `Solver::add` panic on those errors. Call `prepare()` after
changing state variables before calling `verify_invariant` or priming terms.
`ReachabilityGraph::set_init` returns an error for a cyclic path.

## Tests

```sh
cargo test --release
```

runs the unit tests, the tests ported from the C++ `tstest` and
`tests/testmarco` programs, and euforia's lit suite (`tests/lit`, whose
`; CHECK:` lines give expected verdicts) with `--verify-invariant`.

## Differential testing

`scripts/difftest.py` runs one or more binaries over benchmark manifests (TSV
files with `path` and `expected` columns) and reports wrong verdicts,
disagreements between binaries, and unsolved instances:

```sh
nix develop -c python3 scripts/difftest.py \
    bench/inrepo.tsv:$EUFORIA_SRC \
    --bin ref=$EUFORIA_REF --bin rs=target/release/euforia \
    --timeout 300 -j 8
```

`bench/README.md` describes the benchmark sets (the C++ repository's
examples, Griggio's IC3IA benchmarks, and HWMCC'19/'20 and CHC-COMP converted
to VMT) and has a status section listing which instances have not finished.
`scripts/difftest-all.sh` runs every set.

## Differences from the C++ version

- VMT files are parsed by a built-in parser instead of MathSAT. It mimics
  MathSAT's leniency (declared `define-fun` sorts are ignored, stray tokens
  between commands are skipped) and its normal form (e.g. `bvugt` becomes
  `bvult` with swapped arguments, operands of commutative operators are
  ordered canonically).
- Only the default refinement pipeline is implemented: state, step, and
  one-shot BMC refinement with Z3, with Spacer interpolation. Options for the
  Boolector refinement solver, layered refinement, and query dumping are
  rejected.
- `--verify-invariant` checks the invariant; the C++ version accepts the flag
  but ignores it.
- When a preimage computed during backward reachability intersects the
  initial states (possible because of inputs), the C++ version gives up and
  prints `unknown`; the port treats the preimage as initial, so refinement
  either confirms the counterexample by BMC or rules it out with lemmas.
- Z3 4.16's Spacer crashes in its default hypothesis reducer on some
  interpolation queries, so the old reducer is used. Its answers can violate
  the fixedpoint rules, so each interpolant-derived lemma core is checked to
  be unsatisfiable; if none is, Spacer is rerun with the other unsat-core
  interpolation modes (`spacer.iuc=0`, then `2`), and if those fail too the
  run ends with `unknown` (exit 42).
- Like the C++ version, results are not fully deterministic from run to run:
  Z3's models vary, which changes the abstract search.

## License

MIT, like the C++ euforia; see `LICENSE.txt`.
