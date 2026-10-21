#!/usr/bin/env python3
"""Differential tester for euforia implementations.

Runs one or more euforia binaries over benchmark manifests and compares each
verdict with the manifest's expected verdict and with the other binaries.

A manifest is a TSV file with a header row containing at least the columns
`path` and `expected` (safe | unsafe | unknown). Manifest arguments take the
form MANIFEST[:ROOT]; paths are resolved against ROOT, or against the
manifest's directory when ROOT is omitted.

Exit status is 1 if any binary gives a verdict contradicting the expected one
or if two binaries disagree, and 0 otherwise. Timeouts and crashes are
reported but do not fail the run unless --strict is given.
"""

import argparse
import concurrent.futures as cf
import csv
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

VERDICTS = {"true(unreach-call)": "safe", "false(unreach-call)": "unsafe"}


def parse_bin(spec):
    name, sep, path = spec.partition("=")
    if not sep:
        raise argparse.ArgumentTypeError(f"expected NAME=PATH, got {spec!r}")
    return name, path


def load_manifest(spec):
    manifest, sep, root = spec.partition(":")
    manifest = Path(manifest)
    root = Path(root) if sep else manifest.parent
    with open(manifest, newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    return [
        (manifest.stem, str(root / r["path"]), r["path"], r.get("expected", "unknown"))
        for r in rows
        if r.get("path")
    ]


def run_one(binary, extra_args, path, timeout):
    start = time.monotonic()
    # Own process group, so a timeout also kills anything the binary started
    # (e.g. when it is a wrapper script). The C++ euforia can ignore SIGTERM.
    p = subprocess.Popen(
        [binary, *extra_args, path],
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        text=True,
        errors="replace",
        start_new_session=True,
    )
    try:
        out, _ = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return "timeout", time.monotonic() - start
    elapsed = time.monotonic() - start
    for line in out.splitlines():
        v = VERDICTS.get(line.strip())
        if v:
            return v, elapsed
    return f"error({p.returncode})", elapsed


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("manifests", nargs="+", metavar="MANIFEST[:ROOT]")
    ap.add_argument(
        "--bin",
        dest="bins",
        action="append",
        type=parse_bin,
        required=True,
        metavar="NAME=PATH",
        help="binary to test; repeat to compare several",
    )
    ap.add_argument("--timeout", type=float, default=60.0)
    ap.add_argument("-j", "--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    ap.add_argument("--arg", dest="extra_args", action="append", default=[],
                    help="extra argument passed to every binary")
    ap.add_argument("--filter", default="", help="only run paths containing this string")
    ap.add_argument("--out", help="write per-instance results as TSV here")
    ap.add_argument("--strict", action="store_true",
                    help="also fail on timeouts and errors")
    args = ap.parse_args()

    instances = [i for m in args.manifests for i in load_manifest(m) if args.filter in i[2]]
    jobs = {}
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        for inst in instances:
            for name, binary in args.bins:
                fut = ex.submit(run_one, binary, args.extra_args, inst[1], args.timeout)
                jobs[fut] = (inst, name)
        results = {}
        for n, fut in enumerate(cf.as_completed(jobs), 1):
            inst, name = jobs[fut]
            results[(inst, name)] = fut.result()
            print(f"\r[{n}/{len(jobs)}]", end="", file=sys.stderr, flush=True)
    print(file=sys.stderr)

    names = [n for n, _ in args.bins]
    wrong, disagree, unsolved = [], [], []
    rows = []
    for inst in instances:
        set_name, _, rel, expected = inst
        verdicts = {n: results[(inst, n)] for n in names}
        for n, (v, _) in verdicts.items():
            if v in ("safe", "unsafe"):
                if expected in ("safe", "unsafe") and v != expected:
                    wrong.append((set_name, rel, n, expected, v))
            else:
                unsolved.append((set_name, rel, n, v))
        decided = {v for v, _ in verdicts.values() if v in ("safe", "unsafe")}
        if len(decided) > 1:
            disagree.append((set_name, rel, {n: v for n, (v, _) in verdicts.items()}))
        rows.append([set_name, rel, expected]
                    + [x for n in names for x in (verdicts[n][0], f"{verdicts[n][1]:.2f}")])

    if args.out:
        with open(args.out, "w", newline="") as f:
            w = csv.writer(f, delimiter="\t")
            w.writerow(["set", "path", "expected"]
                       + [x for n in names for x in (n, f"{n}_secs")])
            w.writerows(rows)

    print(f"{len(instances)} instances, binaries: {', '.join(names)}")
    for n in names:
        rs = [results[(i, n)] for i in instances]
        solved = sum(1 for v, _ in rs if v in ("safe", "unsafe"))
        total = sum(t for _, t in rs)
        print(f"  {n}: solved {solved}/{len(rs)}, total time {total:.1f}s")
    for set_name, rel, n, exp, got in wrong:
        print(f"WRONG     {n}: {set_name}/{rel}: expected {exp}, got {got}")
    for set_name, rel, vs in disagree:
        print(f"DISAGREE  {set_name}/{rel}: {vs}")
    for set_name, rel, n, v in unsolved:
        print(f"UNSOLVED  {n}: {set_name}/{rel}: {v}")
    failed = wrong or disagree or (args.strict and unsolved)
    print("FAIL" if failed else "OK")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
