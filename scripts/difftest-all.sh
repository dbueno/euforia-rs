#!/usr/bin/env bash
# Runs the C++ reference and the Rust port on every benchmark set with known
# verdicts and compares them. Run inside `nix develop`, which provides
# EUFORIA_REF, EUFORIA_SRC, and IC3IA_BENCHMARKS.
#
# usage: scripts/difftest-all.sh [RUST_BINARY] [extra difftest.py args...]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
rs=${1:-$root/target/release/euforia}
shift || true
: "${EUFORIA_REF:?run inside nix develop}"
: "${EUFORIA_SRC:?run inside nix develop}"
: "${IC3IA_BENCHMARKS:?run inside nix develop}"
manifests=(
  "$root/bench/inrepo.tsv:$EUFORIA_SRC"
  "$root/bench/ic3ia-bv.tsv:$IC3IA_BENCHMARKS"
)
# Converted HWMCC and CHC-COMP sets (see README.md), if BENCH_CONVERTED
# points at the directory holding them.
if [ -n "${BENCH_CONVERTED:-}" ]; then
  for m in "$root"/bench/converted/*.tsv; do
    manifests+=("$m:$BENCH_CONVERTED")
  done
fi
exec python3 "$here/difftest.py" "${manifests[@]}" \
  --bin ref="$EUFORIA_REF" --bin rs="$rs" --timeout 300 "$@"
