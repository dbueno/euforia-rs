# Benchmarks

Benchmark sets with known verdicts, used to test the port against the C++
euforia (the reference) with `scripts/difftest.py`. Each manifest is a TSV file
whose `path` column is relative to a root directory given on the command line
(`MANIFEST:ROOT`) and whose `expected` column is `safe` or `unsafe`.

| Manifest | Instances | Root | Source of verdicts |
|---|---|---|---|
| `inrepo.tsv` | 150 | `$EUFORIA_SRC` | `; CHECK:` lines and file names in the C++ repository |
| `ic3ia-bv.tsv` | 145 | `$IC3IA_BENCHMARKS` | CHC-COMP results for Griggio's IC3IA VMT benchmarks |
| `converted/hwmcc19-btor2.tsv` | 512 | `$BENCH_CONVERTED` | HWMCC'19, solvers unanimous |
| `converted/hwmcc20-btor2.tsv` | 583 | `$BENCH_CONVERTED` | HWMCC'20, solvers unanimous |
| `converted/chc-comp-bv.tsv` | 732 | `$BENCH_CONVERTED` | CHC-COMP'26 BV-Lin majority vote |

`nix develop` sets `EUFORIA_SRC` (the C++ source tree), `IC3IA_BENCHMARKS` (a
fixed-output download of the IC3IA benchmarks) and `EUFORIA_REF` (the C++
binary). `scripts/difftest-all.sh` runs every set; it includes the converted
sets only when `BENCH_CONVERTED` is set.

## Converted sets

HWMCC and CHC-COMP do not distribute VMT, so the instances were converted and
the converted files are not in this repository. Paths in `converted/*.tsv` are
`<set>/vmt/...`, relative to a directory holding one subdirectory per set.

- HWMCC'19 and '20 BTOR2 instances (all of them have one `bad` property and no
  justice or fairness) are converted with vmt-tools' `btor2vmt`
  (`nix build .#btor2vmt`, which uses MathSAT's Python bindings).
- CHC-COMP BV instances go through `scripts/convert/chc_prep.py`, then the
  reference's `horn2vmt`. The pre-pass routes every query through a fresh
  nullary predicate (`horn2vmt` mishandles queries with variables and keeps
  only the last query), splits n-ary `concat`, and rejects nonlinear clauses,
  which `horn2vmt` translates wrongly. 784 of the 1519 instances are nonlinear
  and 3 more fail in `horn2vmt`, leaving 732.

Besides `path` and `expected`, the converted manifests record where the verdict
came from (`source_of_truth`), the logic, and the reference's verdict and time
with a 300 s limit (`ref_verdict`, `ref_secs`).

Nine CHC-COMP instances are labelled `unsafe`, but both the reference and the
port prove them safe, and the invariants are valid models of the original Horn
clauses: `reve/003-horn`, `reve/003b-horn`, `dillig_tacas13/benchmark1.-O0`,
`invgen/gulwani_cegar1.-O2`, `invgen/half.-O2`,
`loop-invgen/half_2_true-unreach-call….-O2`, `pie/ICE/d12.-O0`,
`pie/hola/12.-O0_0` and `demo/25.-O0_1`. The labels are wrong; difftest reports
them as `WRONG`.

## Status

All runs used a 300 s limit per instance and 6 parallel jobs, and the port ran
with `--verify-invariant`. **Across every instance either version solved, the
port and the reference give the same verdict, and every invariant the port
reported was verified.** Unfinished instances are listed per set in
`status/<set>.tsv`, with a note on each.

| Set | Reference solved | Port solved | Port unsolved, reference solved | Neither solved / not run |
|---|---|---|---|---|
| in-repo | 134 | 134 | 0 | 16 unsolved by either |
| IC3IA | 86 | 86 | 6 | 53 (3 of them `unknown`, see below) |
| HWMCC'19 | 112 | 104 | 8 | 400 not run |
| HWMCC'20 | 126 | 110 | 16 | 457 not run |
| CHC-COMP BV | 384 | 362 | 22 | 348 not run |

What has not finished:

- **The port has not been run on the converted instances the reference did not
  solve** (1205 instances: 1164 reference timeouts, 39 `unknown`, 2 crashes).
  At 300 s each this is about 16 hours with 6 jobs. These are listed with
  `rs` = `not run`.
- **Instances the reference solves and the port does not** (46 in the
  converted sets, 6 in IC3IA):
  - 7 are solved by the port in 0–79 s without `--verify-invariant`; the
    bit-level invariant check (mostly on multiplier circuits) is what runs out
    of time. The reference performs no such check.
  - 2 exceed the 6 GiB memory cap.
  - The rest time out. Several, such as the `zipcpu` instances, vary from run
    to run for both versions, since Z3's models differ between runs.
    `dillig/46.c-bv_000` is a consistent gap: the reference takes about 10 s and
    the port times out, because the search takes a different refinement path
    after which its IC3 queries become slow.
- **IC3IA `byte_add_1_safe`, `byte_add_2_safe` and `byte_add_unsafe`**: the port
  answers `unknown` (exit 42) because Z3's Spacer interpolants fail validation
  under every `spacer.iuc` mode tried. The reference times out or crashes on
  these.
- **CHC-COMP nonlinear instances** (784) are not converted at all.
