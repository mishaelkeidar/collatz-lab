#!/usr/bin/env python3
"""Proof-integrity gate for the Collatz Lean formalization.

`lake build` alone does NOT catch `sorry` (it only warns), so this script
is the real gate. It fails (exit 1) if any of the following hold:

1. Forbidden tokens appear in Lean *code* (comments and string literals
   are stripped first, line numbers preserved):
   sorry, admit, axiom (declaration), native_decide, unsafe, sorryAx.
   Scans collatz-lean/CollatzLean.lean, collatz-lean/CollatzLean/*.lean,
   plus the standalone lean/ and reports/audit_bridge_2026-12-30/ .lean files.

2. `#print axioms` for each headline theorem reports anything other than
   a subset of {propext, Classical.choice, Quot.sound} (in particular
   sorryAx), or a headline theorem is missing / fails to elaborate.
   This runs `lake env lean` on a generated file importing CollatzLean,
   so the project must be built first (`cd collatz-lean && lake build`).

Usage:
    python3 scripts/check_proof_integrity.py [--skip-lean] [--timeout SECONDS]

--skip-lean runs only the token scan (fast, no build needed).
Exit code 0 = gate passed.
"""

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "collatz-lean"

# Headline theorems whose axiom footprint is gated. Names verified against
# the existing `#print axioms` lines at the ends of the module files.
HEADLINE_THEOREMS = [
    "CollatzFormal.m_loc_ge_93_of_standardVerification",        # Composition93
    "CollatzFormal.m_loc_ge_93_of_cited",                       # KqExclusion
    "CollatzFormal.m92_Kq_false_of_blocks",                     # KqExclusion
    "CollatzFormal.m_loc_ge_92_of_cited_inputs",                # Extra5ChainsA
    "CollatzFormal.m_loc_ge_92_of_cited",                       # MlocChain
    "CollatzFormal.assembly_m_loc_ge_92_of_verification_and_chains",  # Extra5Assembly
    "CollatzFormal.citedVerification_two_pow_71_of_standard",   # VerificationConversion
    "HercherSegment.hercher_segment_bound",                     # SegmentBound
    "CollatzFormal.hercher_lemma9_twentythree",                 # HercherLemma9
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom declaration", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
]


def strip_comments_and_strings(src: str) -> str:
    """Blank out Lean comments (nested /- -/, /-- -/, -- line) and string
    literals, preserving newlines so line numbers stay accurate."""
    out = list(src)
    i, n = 0, len(src)

    def blank(a: int, b: int) -> None:
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        if src.startswith("/-", i):  # block comment (incl. doc /-- and /-!)
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth += 1
                    j += 2
                elif src.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            blank(i, j)
            i = j
        elif src.startswith("--", i):  # line comment
            j = src.find("\n", i)
            j = n if j == -1 else j
            blank(i, j)
            i = j
        elif src[i] == '"':  # string literal
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    break
                j += 1
            blank(i, j)
            i = j
        else:
            i += 1
    return "".join(out)


def lean_source_files() -> list[Path]:
    # Recurse through every project source root so a nested module cannot
    # bypass the proof-token scan. Exclude Lake's downloaded package/build
    # tree: those dependencies are pinned separately by lake-manifest.json.
    files = []
    for base in (LEAN_DIR, ROOT / "lean",
                 ROOT / "reports" / "audit_bridge_2026-12-30"):
        if base.is_dir():
            files.extend(
                path for path in base.rglob("*.lean")
                if ".lake" not in path.parts and path.is_file()
            )
    return sorted(set(files))


def token_scan() -> list[str]:
    problems = []
    files = lean_source_files()
    for f in files:
        code = strip_comments_and_strings(f.read_text(encoding="utf-8"))
        for label, pat in FORBIDDEN:
            for m in pat.finditer(code):
                line = code.count("\n", 0, m.start()) + 1
                problems.append(
                    f"{f.relative_to(ROOT)}:{line}: forbidden token: {label}"
                )
    print(f"[gate] token scan: {len(files)} Lean files, "
          f"{len(problems)} forbidden-token hit(s) in code")
    return problems


def axiom_check(timeout: int) -> list[str]:
    problems = []
    body = "import CollatzLean\n\n" + "\n".join(
        f"#print axioms {t}" for t in HEADLINE_THEOREMS
    ) + "\n"
    with tempfile.TemporaryDirectory() as td:
        probe = Path(td) / "AxiomGate.lean"
        probe.write_text(body, encoding="utf-8")
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", str(probe)],
                cwd=LEAN_DIR, capture_output=True, text=True, timeout=timeout,
            )
        except FileNotFoundError:
            return ["`lake` not found on PATH (install elan / add ~/.elan/bin)"]
        except subprocess.TimeoutExpired:
            return [f"axiom check timed out after {timeout}s"]
    out = proc.stdout + proc.stderr
    if proc.returncode != 0:
        tail = "\n".join(out.strip().splitlines()[-20:])
        return [f"`lake env lean` axiom probe failed (exit {proc.returncode}); "
                f"is the project built? Last output:\n{tail}"]
    for thm in HEADLINE_THEOREMS:
        m = re.search(
            r"'" + re.escape(thm) + r"' (?:depends on axioms: \[([^\]]*)\]"
            r"|does not depend on any axioms)",
            out,
        )
        if not m:
            problems.append(f"{thm}: no `#print axioms` output found")
            continue
        axioms = {a.strip() for a in (m.group(1) or "").split(",") if a.strip()}
        bad = axioms - ALLOWED_AXIOMS
        status = "OK" if not bad else "FAIL"
        print(f"[gate] axioms {status}: {thm} -> "
              f"{sorted(axioms) if axioms else '(none)'}")
        if bad:
            problems.append(f"{thm}: disallowed axioms {sorted(bad)}")
    if "sorryAx" in out:
        problems.append("sorryAx appears in axiom probe output")
    return problems


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--skip-lean", action="store_true",
                    help="only run the forbidden-token scan")
    ap.add_argument("--timeout", type=int, default=900,
                    help="seconds for the lake env lean probe (default 900)")
    args = ap.parse_args()

    problems = token_scan()
    # Compile-performance gate: no HIGH perf findings (e.g. kernel
    # `decide` on Coprime/gcd of huge literals, full Mathlib import).
    # See scripts/lean_perf_guard.py; incident 2026-12-30 (3h+ compile).
    perf = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "lean_perf_guard.py"),
         "--check"], capture_output=True, text=True)
    if perf.returncode != 0:
        problems.append("lean perf guard HIGH findings:\n" +
                        "\n".join(l for l in perf.stdout.splitlines()
                                  if l.startswith("[HIGH]")))
    else:
        print("[gate] lean perf guard: PASS (no HIGH findings)")
    if args.skip_lean:
        print("[gate] axiom check skipped (--skip-lean)")
    else:
        problems += axiom_check(args.timeout)

    if problems:
        print("\nPROOF-INTEGRITY GATE: FAIL")
        for p in problems:
            print(f"  - {p}")
        return 1
    print("\nPROOF-INTEGRITY GATE: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
