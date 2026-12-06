#!/usr/bin/env python3
"""
Fast End-to-End Verification Runner for the Characteristic-2 Chowla Collapse Suite.

Executes the fast verification profiles across all 12 pure-stdlib scripts in isolated mode
(`python -B -I`) in parallel (under 90s wall clock) and exits 0 iff every script passes
with 0 mismatches. Pass `--sequential` to run one script at a time.

Scope note: this is a SMOKE suite.  The rank-landscape step runs
`wave78b_char2_rank_probe.py --section selftest` (an arithmetic self-test, not the
exhaustive census) and the exhaustive E[g_P] spectrum census is run at suite `s1` only.
The heavier suites `s2`, `s3`, `s4` of `wave82b_full_chowla_audit_4pt_probe.py`, the
default-parameter F_2 rank census and the odd-dual census are NOT part of this runner
and must be invoked explicitly.
"""

import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def _run_step(step):
    idx, label, args, py_dir = step
    cmd = [sys.executable, "-B", "-I"] + [str(a) for a in args]
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=str(py_dir), capture_output=True, text=True)
    dt = time.perf_counter() - t0
    return idx, label, proc.returncode, dt, proc.stdout, proc.stderr


def main() -> int:
    py_dir = Path(__file__).resolve().parent
    sequential = "--sequential" in sys.argv[1:]
    t_all = time.perf_counter()

    raw_steps = [
        ("Part 1: Quadratic Collapse & Dickson Bounds", [py_dir / "wave78a_char2_collapse_probe.py"]),
        ("Part 1B: Rank Landscape Arithmetic Selftest", [py_dir / "wave78b_char2_rank_probe.py", "--section", "selftest"]),
        ("Part 2: Double-Frobenius & 2D Walsh Cubic-Root", [py_dir / "wave80_char2_full_m2m_probe.py"]),
        ("Part 3: Even-Order 2s-Point Collapse & Moments", [py_dir / "wave81a_char2_2s_chowla_probe.py"]),
        ("Part 4: Full-Space L1-Plancherel & 4-Point Dichotomy", [py_dir / "wave82a_full_char2_chowla_probe.py"]),
        ("Part 4B: Exhaustive L1 Spectrum Census (Suite 1)", [py_dir / "wave82b_full_chowla_audit_4pt_probe.py", "s1"]),
        ("Part 4C: Odd-Shift Cases C & D (h = T, T^3)", [py_dir / "verify_odd_shifts_caseCD.py"]),
        ("Part 4D: Exact 5/9 Walsh Mean & Full-Modulus Parseval", [py_dir / "verify_exact_walsh_and_full_parseval.py"]),
        ("Part 4E: Exponent-1 Cases B-D & Hypercubes W_d", [py_dir / "verify_exponent_one_and_hypercubes.py"]),
        ("Part 5: R2 Audit Fix Re-Verification", [py_dir / "verify_fruit1_r2_fixes.py"]),
        ("Part 6: Sharp Odd-Order & Mixed-Shift Selberg O(m^-2)", [py_dir / "verify_odd_order_and_mixed_slices.py"]),
        ("Part 7: Supercritical 2-Step VdC & Double-Frobenius Odd-Order", [py_dir / "verify_supercritical_and_doublefrob.py"]),
        ("Part 8: Complete Arbitrary-Shift Char-2 Chowla (3-Step FN)", [py_dir / "verify_arbitrary_shift_chowla.py"]),
    ]
    steps = [(i, lbl, args, py_dir) for i, (lbl, args) in enumerate(raw_steps)]

    print("=" * 78)
    print("CHAR-2 FULL CHOWLA COLLAPSE — FAST VERIFICATION SUITE")
    print("=" * 78)

    if sequential:
        results = [_run_step(s) for s in steps]
    else:
        workers = min(len(steps), max(2, min(4, os.cpu_count() or 2)))
        with ThreadPoolExecutor(max_workers=workers) as ex:
            results = list(ex.map(_run_step, steps))

    results.sort(key=lambda r: r[0])
    failed = 0
    for _, label, rc, dt, out, err in results:
        status = "PASS" if rc == 0 else f"FAIL (rc={rc})"
        print(f"[{status:4s}] {label:54s} ({dt:5.2f}s)")
        if rc != 0:
            failed += 1
            print("--- STDOUT (tail) ---")
            print("\n".join(out.splitlines()[-40:]))
            print("--- STDERR (tail) ---")
            print("\n".join(err.splitlines()[-40:]))

    total_dt = time.perf_counter() - t_all
    print("-" * 78)
    if failed == 0:
        print(f"ALL {len(results)}/{len(results)} FAST SUITES PASSED | Wall time: {total_dt:.2f}s | EXIT=0")
        print("=" * 78)
        return 0
    print(f"{failed}/{len(results)} SUITES FAILED | Wall time: {total_dt:.2f}s")
    print("=" * 78)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
