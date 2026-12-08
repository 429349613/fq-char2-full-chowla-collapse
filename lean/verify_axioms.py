#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_axioms.py -- release gate for the ``lean/Char2Chowla`` Lean 4 project.

The gate checks the ``#print axioms`` audit commands of
``Char2Chowla/AxiomsCheck.lean``. It uses the compiled local project after Lake
confirms its targets are up to date. With an external Mathlib project or a
missing local build, it elaborates the merged sources instead. It exits
``0`` **only if all** of the following hold:

  1. the audit elaboration terminates with exit code 0 and emits no
     ``error:`` / ``warning:`` diagnostic;
  2. no source part contains the token ``sorry`` (or ``admit``) outside
     comments;
  3. ``#print axioms`` resolves for **every** headline theorem listed in
     ``AxiomsCheck.lean``;
  4. every reported axiom set is a subset of
     ``{"propext", "Classical.choice", "Quot.sound"}``;
  5. ``sorryAx`` never occurs in any reported axiom set.

In merged mode, the gate orders the parts by their local imports, hoists
their external imports, and elaborates the resulting source in one Lean
process. ``lake --wfail build`` inside ``lean/`` verifies the canonical build
with warnings treated as failures.

Usage
-----
    python -B -I verify_axioms.py --mathlib-project <path-to-built-lake-project>

If ``--mathlib-project`` is omitted the environment variable
``CHAR2CHOWLA_MATHLIB_PROJECT`` is used, and failing that the directory
containing this script (i.e. ``lean/``) is used.

Exit codes: 0 = gate passed, 1 = gate failed, 2 = usage / environment error.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")

PART_GLOB = "Part*.lean"
AXIOMS_FILE = Path("Char2Chowla") / "AxiomsCheck.lean"

# `sorryAx` is Lean's marker for an incomplete proof; `Lean.ofReduceBool` and
# `Lean.trustCompiler` are the two compiler-trust axioms that `native_decide`
# introduces.  All three are forbidden.
FORBIDDEN_AXIOMS = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")
PART26_DECLARATION = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?"
    r"(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_]+)\b",
    re.MULTILINE,
)


# --------------------------------------------------------------------------- #
# helpers
# --------------------------------------------------------------------------- #
def strip_bom(text: str) -> str:
    """Remove a leading UTF-8 byte-order mark if present."""
    return text[1:] if text.startswith("﻿") else text


def strip_lean_comments(text: str) -> str:
    """Remove ``/- ... -/`` block comments and ``-- ...`` line comments.

    Deliberately simple: it is only used to decide whether the *token* ``sorry``
    or ``admit`` occurs in live code, never to reformat anything.
    """
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        two = text[i:i + 2]
        if depth == 0 and two == "/-":
            depth = 1
            i += 2
            continue
        if depth:
            if two == "/-":
                depth += 1
                i += 2
                continue
            if two == "-/":
                depth -= 1
                i += 2
                continue
            i += 1
            continue
        if two == "--":
            j = text.find("\n", i)
            if j < 0:
                break
            i = j
            continue
        if text[i] == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == '"':
                    break
                j += 1
            out.append(text[i:j + 1])
            i = j + 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


IMPORT_LINE = re.compile(r"^\s*import\s+\S")


def split_imports_and_body(text: str):
    """Return ``(import_lines, body)`` for a Lean source file.

    Lean requires every ``import`` to appear in the file header, but a module
    docstring (``/-! ... -/``) may legally precede it.  We therefore hoist
    *every* top-level ``import`` line out of the source and delete it from the
    body, rather than assuming the imports come first.
    """
    imports = []
    body_lines = []
    for raw in text.splitlines():
        stripped = raw.strip()
        if IMPORT_LINE.match(raw):
            if stripped not in imports:
                imports.append(stripped)
            continue
        body_lines.append(raw)
    return imports, "\n".join(body_lines)


def part_sort_key(path: Path):
    m = re.match(r"Part(\d+)", path.name)
    return (int(m.group(1)), path.name) if m else (10**9, path.name)


def find_parts(lean_dir: Path):
    parts = sorted((lean_dir / "Char2Chowla").glob(PART_GLOB), key=part_sort_key)
    if not parts:
        raise SystemExit(f"[verify_axioms] no {PART_GLOB} found under "
                         f"{lean_dir / 'Char2Chowla'}")
    by_module = {f"Char2Chowla.{part.stem}": part for part in parts}
    ordered = []
    visiting, done = set(), set()

    def visit(part):
        if part in done:
            return
        if part in visiting:
            raise SystemExit(f"[verify_axioms] cyclic local import at {part.name}")
        visiting.add(part)
        imports, _ = split_imports_and_body(part.read_text(encoding="utf-8-sig"))
        for line in imports:
            module = line.split()[1]
            if module == "Char2Chowla" or module.startswith("Char2Chowla."):
                dependency = by_module.get(module)
                if dependency is None:
                    raise SystemExit(f"[verify_axioms] {part.name} imports missing {module}")
                visit(dependency)
        visiting.remove(part)
        done.add(part)
        ordered.append(part)

    for part in parts:
        visit(part)
    return ordered


def read_axioms_names(lean_dir: Path):
    path = lean_dir / AXIOMS_FILE
    if not path.is_file():
        raise SystemExit(f"[verify_axioms] missing {AXIOMS_FILE}")
    text = strip_bom(path.read_text(encoding="utf-8"))
    names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", text,
                       flags=re.MULTILINE)
    if not names:
        raise SystemExit("[verify_axioms] no `#print axioms` lines found")
    # de-duplicate, preserving order
    seen = set()
    uniq = []
    for nm in names:
        if nm not in seen:
            seen.add(nm)
            uniq.append(nm)
    return uniq


def missing_part26_axioms_checks(parts, axiom_names):
    """Require a transitive axiom check for each public Part 26 declaration."""
    checked = set(axiom_names)
    missing = []
    for part in parts:
        if part_sort_key(part)[0] != 26:
            continue
        code = strip_lean_comments(part.read_text(encoding="utf-8-sig"))
        for name in PART26_DECLARATION.findall(code):
            qualified = f"Char2Chowla.Part26.{name}"
            if qualified not in checked:
                missing.append(qualified)
    return missing


def build_merged_source(parts, axiom_names):
    imports = []
    bodies = []
    for part in parts:
        text = strip_bom(part.read_text(encoding="utf-8"))
        imp, body = split_imports_and_body(text)
        for line in imp:
            mod_name = line.split()[1] if len(line.split()) >= 2 else ""
            if mod_name == "Char2Chowla" or mod_name.startswith("Char2Chowla."):
                continue
            if line not in imports:
                imports.append(line)
        bodies.append(f"/-! ===== {part.name} ===== -/\n{body}")
    tail = "\n".join(f"#print axioms {nm}" for nm in axiom_names)
    return ("\n".join(imports) + "\n\n"
            + "\n\n".join(bodies) + "\n\n"
            + "/-! ===== axiom audit ===== -/\n" + tail + "\n")


def project_build_is_current(lean_dir: Path, project: Path, timeout: float) -> bool:
    """Reuse only the local Lake build after its normal dependency check."""
    olean = lean_dir / ".lake" / "build" / "lib" / "lean" / "Char2Chowla.olean"
    if project.resolve() != lean_dir.resolve() or not olean.is_file():
        return False
    try:
        check = subprocess.run(
            ["lake", "-d", str(project), "--no-build", "--wfail", "build"],
            capture_output=True, timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return False
    return check.returncode == 0


# --------------------------------------------------------------------------- #
# output parsing
# --------------------------------------------------------------------------- #
AXIOM_RE = re.compile(r"'([A-Za-z0-9_.']+)' depends on axioms: \[([^\]]*)\]")
NO_AXIOM_RE = re.compile(r"'([A-Za-z0-9_.']+)' does not depend on any axioms")


def parse_axiom_report(stdout: str):
    """Return ``resolved: dict[str, tuple[str, ...]]``.

    Lean's pretty-printer wraps long ``#print axioms`` lines, so the report is
    whitespace-normalized before matching.
    """
    flat = re.sub(r"\s+", " ", stdout)
    resolved = {}
    for m in AXIOM_RE.finditer(flat):
        name = m.group(1)
        axioms = tuple(a.strip() for a in m.group(2).split(",") if a.strip())
        resolved[name] = axioms
    for m in NO_AXIOM_RE.finditer(flat):
        resolved.setdefault(m.group(1), ())
    return resolved


def collect_diagnostics(text: str):
    errors, warnings = [], []
    for raw in text.splitlines():
        line = raw.rstrip()
        if re.match(r"^\s*error(:|\s)", line) or ": error:" in line:
            errors.append(line)
        elif re.match(r"^\s*warning(:|\s)", line) or ": warning:" in line:
            warnings.append(line)
    return errors, warnings


# --------------------------------------------------------------------------- #
# main
# --------------------------------------------------------------------------- #
def main(argv=None) -> int:
    here = Path(__file__).resolve().parent
    default_project = os.environ.get("CHAR2CHOWLA_MATHLIB_PROJECT", str(here))

    ap = argparse.ArgumentParser(
        description="Compile Char2Chowla Parts and verify the axiom audit.")
    ap.add_argument("--mathlib-project", default=default_project,
                    help="path to a Lake project whose Mathlib dependency is "
                         "already built (default: $CHAR2CHOWLA_MATHLIB_PROJECT "
                         "or the directory of this script)")
    ap.add_argument("--timeout", type=float, default=1800.0,
                    help="wall-clock timeout in seconds for the Lean run")
    ap.add_argument("--keep-temp", action="store_true",
                    help="keep the generated merged Lean file")
    ap.add_argument("--verbose", action="store_true",
                    help="echo the merged source path and the raw Lean output")
    args = ap.parse_args(argv)

    project = Path(args.mathlib_project).expanduser()
    if not project.is_dir():
        print(f"[verify_axioms] FAIL: mathlib project not found: {project}")
        return 2
    if shutil.which("lake") is None:
        print("[verify_axioms] FAIL: `lake` is not on PATH")
        return 2

    parts = find_parts(here)
    axiom_names = read_axioms_names(here)
    missing = missing_part26_axioms_checks(parts, axiom_names)
    if missing:
        print("[verify_axioms] FAIL: missing Part 26 axiom checks")
        for name in missing:
            print(f"    {name}")
        return 1

    print("=" * 78)
    print("Char2Chowla -- Lean release gate (compile + #print axioms)")
    print("=" * 78)
    print(f"parts           : {len(parts)}")
    for p in parts:
        print(f"                  - {p.name}")
    print(f"headline checks : {len(axiom_names)}")
    print("allowed axioms  : " + ", ".join(ALLOWED_AXIOMS))
    print("forbidden axioms: " + ", ".join(FORBIDDEN_AXIOMS))
    print("-" * 78)

    # ---- 1. static `sorry` / `admit` scan ------------------------------- #
    bad_tokens = []
    for p in parts:
        code = strip_lean_comments(strip_bom(p.read_text(encoding="utf-8")))
        for tok in ("sorry", "admit"):
            if re.search(rf"\b{tok}\b", code):
                bad_tokens.append(f"{p.name}: contains `{tok}`")
    if bad_tokens:
        for b in bad_tokens:
            print("[verify_axioms] FAIL: " + b)
        return 1
    print(f"[PASS] static scan: 0 occurrences of `sorry`/`admit` in "
          f"{len(parts)} part file(s)")

    # ---- 2. prepare the audit source ------------------------------------ #
    if project_build_is_current(here, project, args.timeout):
        source = "import Char2Chowla\n\n" + "".join(
            f"#print axioms {name}\n" for name in axiom_names
        )
        print("audit mode      : current local Lake build")
    else:
        source = build_merged_source(parts, axiom_names)
        print("audit mode      : merged sources")
    tmpdir = Path(tempfile.mkdtemp(prefix="char2chowla_axioms_"))
    audit_path = tmpdir / "ReleaseAxiomsCheck.lean"
    audit_path.write_text(source, encoding="utf-8", newline="\n")
    if args.verbose:
        print(f"audit source    : {audit_path}")

    # ---- 3. elaborate ----------------------------------------------------- #
    cmd = ["lake", "-d", str(project), "env", "lean", str(audit_path)]
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8",
                              timeout=args.timeout)
        rc = proc.returncode
        stdout = proc.stdout or ""
        stderr = proc.stderr or ""
    except subprocess.TimeoutExpired:
        print(f"[verify_axioms] FAIL: Lean run timed out after "
              f"{args.timeout:.0f}s")
        if not args.keep_temp:
            shutil.rmtree(tmpdir, ignore_errors=True)
        return 1
    wall = time.perf_counter() - t0

    if args.verbose:
        print("--- raw stdout ---")
        print(stdout)
        print("--- raw stderr ---")
        print(stderr)

    # ---- 4. diagnostics --------------------------------------------------- #
    errors, warnings = collect_diagnostics(stdout + "\n" + stderr)
    if rc != 0 or errors:
        print(f"[verify_axioms] FAIL: elaboration rc={rc}, "
              f"{len(errors)} error line(s)")
        for line in errors[:40]:
            print("    " + line)
        if not errors:
            print("--- stderr (tail) ---")
            print("\n".join(stderr.splitlines()[-40:]))
        if not args.keep_temp:
            shutil.rmtree(tmpdir, ignore_errors=True)
        return 1
    if warnings:
        print(f"[verify_axioms] FAIL: {len(warnings)} warning line(s)")
        for line in warnings[:40]:
            print("    " + line)
        if not args.keep_temp:
            shutil.rmtree(tmpdir, ignore_errors=True)
        return 1
    print(f"[PASS] elaboration: rc=0, 0 errors, 0 warnings, wall {wall:.2f}s")

    # ---- 5. axiom audit --------------------------------------------------- #
    resolved = parse_axiom_report(stdout)
    unresolved = [nm for nm in axiom_names if nm not in resolved]
    if unresolved:
        print(f"[verify_axioms] FAIL: {len(unresolved)} headline theorem(s) "
              f"did not resolve:")
        for nm in unresolved:
            print("    " + nm)
        if not args.keep_temp:
            shutil.rmtree(tmpdir, ignore_errors=True)
        return 1
    print(f"[PASS] axiom audit: all {len(axiom_names)} headline theorems "
          f"resolved")

    offenders = []
    histogram = {}
    for nm in axiom_names:
        axioms = resolved[nm]
        histogram[axioms] = histogram.get(axioms, 0) + 1
        for ax in axioms:
            if ax in FORBIDDEN_AXIOMS or ax not in ALLOWED_AXIOMS:
                offenders.append((nm, ax))
    if offenders:
        print(f"[verify_axioms] FAIL: {len(offenders)} non-standard axiom "
              f"dependency(ies):")
        for nm, ax in offenders:
            print(f"    {nm}  ->  {ax}")
        if not args.keep_temp:
            shutil.rmtree(tmpdir, ignore_errors=True)
        return 1
    print("[PASS] axiom audit: every dependency set is a subset of "
          + "{" + ", ".join(ALLOWED_AXIOMS) + "}; 0 occurrences of "
          + ", ".join(FORBIDDEN_AXIOMS))

    print("-" * 78)
    print("axiom-set histogram (headline theorems):")
    for axioms, count in sorted(histogram.items(), key=lambda kv: -kv[1]):
        label = "{" + ", ".join(axioms) + "}" if axioms else "{} (none)"
        print(f"    {count:4d}   {label}")
    print("-" * 78)
    print(f"ALL LEAN GATE CHECKS PASSED | parts={len(parts)} | "
          f"headline={len(axiom_names)} | wall={wall:.2f}s | EXIT=0")
    print("=" * 78)

    if not args.keep_temp:
        shutil.rmtree(tmpdir, ignore_errors=True)
    else:
        print(f"[verify_axioms] audit source kept at {audit_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
