#!/usr/bin/env python3
"""Lean compile-performance guard for the Collatz project.

Permanent infrastructure (not a one-off fix): no Lean file may cause an
unbounded compilation without detection, warning, and a way to stop it.

Motivating incident (2026-12-30): a kernel `by decide` proving
`Nat.Coprime` of ~10^20 literals in PaperInputs93.lean compiled for
3+ hours without finishing.  Kernel `decide` evaluates by reduction in
the kernel and is catastrophically slow on large literals; the same
statement follows in milliseconds from a determinant/Bezout argument.

What this tool does
-------------------
1. Static scan of every .lean file (comments/strings stripped):
   - `decide` / `native_decide`, rated by the size of numeric literals
     in the surrounding declaration: a `decide` whose statement mentions
     literals with >= 12 digits (or exponentiations like 10^41) is HIGH
     severity; small-literal `decide` is informational.
   - full `import Mathlib` (76-minute import incident, 2026-12-29): HIGH.
   - `set_option maxRecDepth / exponentiation.threshold / maxHeartbeats`
     raised above defaults: MEDIUM (often a smell of heavy kernel work).
   - huge literal ranges (`List.range N`, `Finset.range N`, `Fin N`
     with N >= 10^6) and giant literals (>= 30 digits) anywhere: MEDIUM.
   Each finding carries file, line, reason, severity and a concrete
   fix recommendation.  A per-file risk score aggregates severities.
   Heavy computational components that should live in their own module
   (so editing core files does not recompile them) are flagged in the
   report; the tool never moves or edits proof code automatically.

2. Controlled build (`--build [TARGET ...]`): runs `lake build` under a
   hard wall-clock timeout and a sampled process-tree memory watchdog (PSS,
   with RSS fallback; sampled every 5 seconds). It runs in its own process
   group so a detected overrun can be killed as a group. The memory watchdog
   is sampled, not an OS-enforced hard cgroup limit. Times each target,
   writes a performance report to `$RUNNER_TEMP` (or `/tmp` outside CI),
   and compares against data/lean_perf_baseline.json when present,
   flagging material regressions (>3x slower AND >120 s additional time).
   `--update-baseline` records the current timings as the new baseline.

The guard NEVER modifies, removes or weakens proofs.  It only detects,
warns, recommends, and stops over-limit compile processes.  Every
optimisation must preserve the statement and formalisation level, and
is applied by a human/agent explicitly, then re-verified by the build
plus scripts/check_proof_integrity.py.

Usage:
    python3 scripts/lean_perf_guard.py              # scan + report
    python3 scripts/lean_perf_guard.py --check      # exit 1 on HIGH
    python3 scripts/lean_perf_guard.py --build [TARGET ...]
        [--timeout SECONDS] [--mem-gb GB] [--update-baseline]
    python3 scripts/lean_perf_guard.py --json       # machine-readable scan
"""

import argparse
import json
import os
import re
import signal
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "collatz-lean"
BASELINE = ROOT / "data" / "lean_perf_baseline.json"
REPORT_JSON = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "collatz-lean-perf-report.json"

SEVERITY_WEIGHT = {"HIGH": 25, "MEDIUM": 5, "LOW": 1, "INFO": 0}

# A kernel `decide` is only as fast as kernel reduction of the goal.
# Coprime/gcd/equality on literals of this many digits is already
# dangerous; the 2026-12-30 incident was ~21 digits and never finished.
DECIDE_HIGH_DIGITS = 12
DECIDE_MEDIUM_DIGITS = 8
GIANT_LITERAL_DIGITS = 30
HUGE_RANGE = 10**6


def strip_comments_and_strings(text: str) -> str:
    """Blank out Lean comments/strings, preserving line numbers."""
    out = []
    i, n = 0, len(text)
    depth = 0  # block-comment nesting
    in_line = in_str = False
    while i < n:
        c = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            out.append("\n" if c == "\n" else " ")
            if c == "\n":
                in_line = False
            i += 1
        elif in_str:
            out.append("\n" if c == "\n" else " ")
            if c == "\\":
                out.append(" ")
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
        elif depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif c == "-" and nxt == "-":
            in_line = True
            out.append("  ")
            i += 2
        elif c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif c == '"':
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def lean_files() -> list[Path]:
    files = []
    for base in (LEAN_DIR, ROOT / "lean"):
        if base.exists():
            files += [p for p in base.rglob("*.lean")
                      if ".lake" not in p.parts]
    return sorted(files)


def declaration_window(lines: list[str], idx: int) -> str:
    """Text of the declaration containing line idx (rough boundaries)."""
    start = idx
    while start > 0 and not re.match(
            r"\s*(theorem|lemma|def|instance|example|private|protected)\b",
            lines[start]):
        start -= 1
    end = idx
    while end + 1 < len(lines) and not re.match(
            r"\s*(theorem|lemma|def|instance|example|private|protected|end|namespace)\b",
            lines[end + 1]):
        end += 1
    return "\n".join(lines[start:end + 1])


def max_literal_digits(text: str) -> int:
    """Largest decimal literal (digits, ignoring underscores) in text,
    also accounting for exponentiation a^b as ~b*log10(a) digits."""
    best = 0
    for m in re.finditer(r"\b(\d[\d_]*)\s*\^\s*(\d[\d_]*)", text):
        base = int(m.group(1).replace("_", ""))
        exp = int(m.group(2).replace("_", ""))
        if base > 1:
            import math
            best = max(best, int(exp * math.log10(base)) + 1)
    for m in re.finditer(r"\b\d[\d_]{3,}\b", text):
        best = max(best, len(m.group(0).replace("_", "")))
    return best


def scan_file(path: Path) -> list[dict]:
    raw = path.read_text(encoding="utf-8", errors="replace")
    code = strip_comments_and_strings(raw)
    lines = code.splitlines()
    rel = str(path.relative_to(ROOT))
    findings = []

    def add(line, severity, kind, reason, fix):
        findings.append({"file": rel, "line": line, "severity": severity,
                         "kind": kind, "reason": reason, "fix": fix})

    for i, line in enumerate(lines, start=1):
        if re.match(r"\s*import\s+Mathlib\s*$", line):
            add(i, "HIGH", "full-mathlib-import",
                "importing all of Mathlib took 76 minutes here (2026-12-29)",
                "import only the specific Mathlib modules needed")
        for m in re.finditer(r"\b(native_decide|decide)\b", line):
            # Local window only: the goal a decide discharges is stated
            # near it; whole-declaration windows false-positive on
            # unrelated big constants elsewhere in long proofs.
            window = "\n".join(lines[max(0, i - 9):i + 2])
            digits = max_literal_digits(window)
            if m.group(1) == "native_decide":
                add(i, "HIGH", "native_decide",
                    "native_decide trusts the compiler (also banned by the "
                    "integrity gate) and can hide huge computations",
                    "prove it with norm_num / a mathematical argument; "
                    "never native_decide")
            elif digits >= DECIDE_HIGH_DIGITS and re.search(
                    r"\b(Coprime|gcd|Nat\.Prime|Prime)\b", window) \
                    and not re.search(r"decide\s*\(", line):
                # Term-mode `decide (...)` inside a Bool checker def is
                # evaluated only when a certificate is checked; that is
                # the MEDIUM certificate class below, not this one.
                # The dangerous class: kernel reduction of gcd/Coprime/
                # primality on huge literals (unary-ish recursion).
                add(i, "HIGH", "decide-gcd-large-literals",
                    f"kernel decide on Coprime/gcd/Prime with ~{digits}-digit "
                    "literals; kernel gcd reduction may not terminate in "
                    "reasonable time (3h+ incident 2026-12-30)",
                    "replace with a mathematical proof (e.g. Coprime from a "
                    "determinant/Bezout identity) preserving the exact "
                    "statement")
            elif digits >= DECIDE_HIGH_DIGITS and re.search(
                    r"decide\s*\(?\s*(∀|∃)|List\.range|Finset\.range", window):
                add(i, "HIGH", "decide-exhaustive-large",
                    f"kernel decide of a quantified/range goal near "
                    f"~{digits}-digit literals; exhaustive kernel search",
                    "prove by induction/bounds or a segmented Bool "
                    "certificate with measured build time")
            elif digits >= DECIDE_MEDIUM_DIGITS:
                # Pure Nat literal equality/inequality decide is fast
                # (kernel Nat literals are GMP-backed); Bool-checker
                # certificates are bounded but must be measured.
                add(i, "MEDIUM", "decide-large-literals",
                    f"kernel decide near ~{digits}-digit literals; fast for "
                    "pure Nat comparisons, but Bool-certificate checks "
                    "must stay segmented and measured",
                    "prefer norm_num for arithmetic; keep certificates "
                    "segmented and watch the guarded build time")
            else:
                add(i, "INFO", "decide-small",
                    "kernel decide on small literals (fine)",
                    "none")
        if re.search(r"\bomega\b", line):
            window = "\n".join(lines[max(0, i - 9):i + 2])
            if max_literal_digits(window) >= DECIDE_HIGH_DIGITS:
                add(i, "MEDIUM", "omega-huge-coefficients",
                    "omega scans the whole context; with ~10^20 "
                    "coefficients nearby it can run for hours "
                    "(PaperInputs93 incident, 2026-12-30)",
                    "replace with an explicit case split / calc / "
                    "linarith on named hypotheses")
        m = re.search(r"set_option\s+(maxRecDepth|exponentiation\.threshold|"
                      r"maxHeartbeats|maxSynthPending)\s+(\d+)", line)
        if m:
            add(i, "MEDIUM", "raised-limit",
                f"set_option {m.group(1)} {m.group(2)} raises a compile "
                "limit; often masks heavy kernel computation",
                "justify in a comment; check the guarded build time")
        for m in re.finditer(r"\b(?:List\.range|Finset\.range|Fin)\s+"
                             r"\(?\s*(\d[\d_]*)", line):
            if int(m.group(1).replace("_", "")) >= HUGE_RANGE:
                add(i, "MEDIUM", "huge-range",
                    f"range/Fin over {m.group(1)} elements may be "
                    "enumerated by decide/rfl",
                    "prove by induction/bounds instead of enumeration")
        for m in re.finditer(r"\b\d[\d_]{%d,}\b" % (GIANT_LITERAL_DIGITS - 1),
                             line):
            if "decide" not in line:
                add(i, "LOW", "giant-literal",
                    f"{len(m.group(0).replace('_',''))}-digit literal; "
                    "fine for norm_num, fatal for kernel decide",
                    "keep away from decide; norm_num only")
                break
    return findings


def scan() -> dict:
    all_findings, per_file = [], {}
    for path in lean_files():
        fs = scan_file(path)
        rel = str(path.relative_to(ROOT))
        score = sum(SEVERITY_WEIGHT[f["severity"]] for f in fs)
        per_file[rel] = {"risk_score": score,
                         "findings": len(fs),
                         "high": sum(1 for f in fs if f["severity"] == "HIGH")}
        all_findings += fs
    # Isolation advice: files whose risk is concentrated in heavy
    # computation should be their own module (they already are, one
    # module per file) and should not be imported by core files unless
    # needed -- flag high-risk files that many others import.
    imported_by = {}
    for path in lean_files():
        for m in re.finditer(r"^\s*import\s+CollatzLean\.(\w+)",
                             path.read_text(errors="replace"), re.M):
            imported_by[m.group(1)] = imported_by.get(m.group(1), 0) + 1
    isolation = []
    for rel, info in per_file.items():
        mod = Path(rel).stem
        if info["risk_score"] >= 25 and imported_by.get(mod, 0) >= 3:
            isolation.append(
                f"{rel}: risk {info['risk_score']}, imported by "
                f"{imported_by[mod]} modules -- consider isolating the "
                "heavy computation so core edits do not recompile it")
    return {"findings": all_findings, "per_file": per_file,
            "isolation_advice": isolation}


def print_scan_report(result: dict) -> None:
    findings = result["findings"]
    shown = [f for f in findings if f["severity"] != "INFO"]
    info = len(findings) - len(shown)
    print(f"Lean perf scan: {len(result['per_file'])} files, "
          f"{len(shown)} findings above INFO ({info} small decide, fine)")
    for f in sorted(shown, key=lambda f: -SEVERITY_WEIGHT[f["severity"]]):
        print(f"[{f['severity']}] {f['file']}:{f['line']} {f['kind']}\n"
              f"    {f['reason']}\n    fix: {f['fix']}")
    risky = {k: v for k, v in result["per_file"].items()
             if v["risk_score"] > 0}
    if risky:
        print("\nPer-file risk scores (nonzero):")
        for k, v in sorted(risky.items(),
                           key=lambda kv: -kv[1]["risk_score"]):
            print(f"  {v['risk_score']:>4}  {k}  ({v['high']} HIGH)")
    for advice in result["isolation_advice"]:
        print(f"ISOLATION: {advice}")
    high = sum(1 for f in findings if f["severity"] == "HIGH")
    print(f"\n{'FAIL' if high else 'PASS'}: {high} HIGH finding(s)")


def controlled_build(targets: list[str], timeout: int, mem_gb: float,
                     update_baseline: bool, log_path: Path) -> int:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")

    def limits():
        # NOTE: RLIMIT_AS breaks Lean (it mmaps gigabytes of oleans);
        # memory is enforced by the PSS process-tree watchdog below instead.
        os.setsid()

    def tree_memory_kb(root_pid: int) -> int:
        """Sum proportional set size (PSS) for the full descendant tree.

        PSS apportions shared mmap pages, avoiding the large over-count
        produced by summing RSS for Lean workers that share oleans.  Build
        the parent map first, then expand descendants to a fixed point so
        /proc iteration order cannot omit grandchildren.
        """
        proc_root = Path("/proc")
        if not proc_root.is_dir():
            raise RuntimeError("Linux /proc is required for build memory monitoring")
        parents = {}
        for entry in proc_root.iterdir():
            if not entry.name.isdigit():
                continue
            try:
                raw = (entry / "stat").read_text()
                # comm is parenthesized and may itself contain spaces.
                fields = raw[raw.rfind(")") + 2:].split()
                parents[int(entry.name)] = int(fields[1])  # field 4: PPID
            except (OSError, ValueError, IndexError):
                continue

        descendants = {root_pid}
        changed = True
        while changed:
            changed = False
            for pid, ppid in parents.items():
                if ppid in descendants and pid not in descendants:
                    descendants.add(pid)
                    changed = True

        total = 0
        for pid in descendants:
            proc = proc_root / str(pid)
            try:
                text = (proc / "smaps_rollup").read_text()
                match = re.search(r"(?m)^Pss:\s+(\d+)\s+kB$", text)
                if match:
                    total += int(match.group(1))
                    continue
            except OSError:
                pass
            try:
                for line in (proc / "status").read_text().splitlines():
                    if line.startswith("VmRSS:"):
                        total += int(line.split()[1])
                        break
            except (OSError, ValueError, IndexError):
                continue
        return total

    if timeout <= 0 or mem_gb <= 0:
        raise ValueError("timeout and mem-gb must be positive")
    if not Path("/proc").is_dir():
        raise RuntimeError("controlled build requires Linux /proc for memory monitoring")
    log_path.parent.mkdir(parents=True, exist_ok=True)
    log_path.write_text("", encoding="utf-8")
    runs = []
    ok = True
    termination_signal: int | None = None

    def handle_termination(signum, _frame):
        nonlocal termination_signal
        termination_signal = signum
        # Ignore repeat termination signals while the active process group is
        # being reaped; otherwise a second signal could interrupt cleanup.
        signal.signal(signum, signal.SIG_IGN)
        raise SystemExit(128 + signum)

    old_sigint = signal.signal(signal.SIGINT, handle_termination)
    old_sigterm = signal.signal(signal.SIGTERM, handle_termination)
    try:
        for target in targets or [None]:
            cmd = ["lake", "build"] + ([target] if target else [])
            label = target or "(whole project)"
            print(f"Building {label} (timeout {timeout}s, mem {mem_gb} GB) ...",
                  flush=True)
            start = time.monotonic()
            proc = subprocess.Popen(cmd, cwd=LEAN_DIR, env=env,
                                    stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True,
                                    preexec_fn=limits)
            status = None
            out = ""
            try:
                while True:
                    try:
                        out, _ = proc.communicate(timeout=5)
                        status = "ok" if proc.returncode == 0 \
                            else f"exit {proc.returncode}"
                        break
                    except subprocess.TimeoutExpired:
                        if time.monotonic() - start > timeout:
                            try:
                                os.killpg(proc.pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                            out, _ = proc.communicate()
                            status = f"TIMEOUT after {timeout}s (killed)"
                            break
                        if tree_memory_kb(proc.pid) > mem_gb * 1024**2:
                            try:
                                os.killpg(proc.pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                            out, _ = proc.communicate()
                            status = f"MEMORY LIMIT {mem_gb} GB exceeded (killed)"
                            break
            except BaseException:
                # GitHub cancellation sends SIGINT/SIGTERM to the step. The
                # Lean process has its own session, so explicitly kill that
                # process group or grandchildren can outlive the runner step.
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                try:
                    out, _ = proc.communicate(timeout=10)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    out, _ = proc.communicate()

                elapsed = time.monotonic() - start
                status = (f"INTERRUPTED by signal {termination_signal}"
                          if termination_signal is not None
                          else "INTERRUPTED by exception")
                with log_path.open("a", encoding="utf-8") as log:
                    log.write(f"\n===== {label}: {status} ({elapsed:.1f}s) =====\n")
                    log.write(out)
                    if not out.endswith("\n"):
                        log.write("\n")
                runs.append({"target": label, "seconds": round(elapsed, 1),
                             "status": status})
                REPORT_JSON.parent.mkdir(exist_ok=True)
                REPORT_JSON.write_text(json.dumps(
                    {"runs": runs, "regressions": [],
                     "timeout_s": timeout, "mem_gb": mem_gb}, indent=2))
                raise

            elapsed = time.monotonic() - start
            with log_path.open("a", encoding="utf-8") as log:
                log.write(f"\n===== {label}: {status} ({elapsed:.1f}s) =====\n")
                log.write(out)
                if not out.endswith("\n"):
                    log.write("\n")
            runs.append({"target": label, "seconds": round(elapsed, 1),
                         "status": status})
            print(f"  {label}: {elapsed:.1f}s, {status}")
            if status != "ok":
                ok = False
                print("\n".join(out.splitlines()[-30:]))
    finally:
        signal.signal(signal.SIGINT, old_sigint)
        signal.signal(signal.SIGTERM, old_sigterm)

    baseline = {}
    if BASELINE.exists():
        baseline = json.loads(BASELINE.read_text())
    regressions = []
    for run in runs:
        base = baseline.get(run["target"])
        # CI runners have noisy cold-build timings. Fail only on a
        # material slowdown: more than 3x baseline AND at least 120s
        # additional wall time. Hard timeout and memory limits remain strict.
        if base and run["status"] == "ok" and run["seconds"] > base * 3.0 \
                and run["seconds"] - base > 120:
            regressions.append(
                f"{run['target']}: {run['seconds']}s vs baseline {base}s "
                f"({run['seconds']/base:.1f}x slower)")
    for r in regressions:
        print(f"REGRESSION: {r}")

    REPORT_JSON.parent.mkdir(exist_ok=True)
    REPORT_JSON.write_text(json.dumps(
        {"runs": runs, "regressions": regressions,
         "timeout_s": timeout, "mem_gb": mem_gb}, indent=2))
    print(f"Report: {REPORT_JSON}")
    print(f"Build log: {log_path}")

    if update_baseline and ok:
        for run in runs:
            baseline[run["target"]] = run["seconds"]
        BASELINE.write_text(json.dumps(baseline, indent=2))
        print(f"Baseline updated: {BASELINE.relative_to(ROOT)}")
    return 0 if ok and not regressions else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true",
                    help="exit 1 if any HIGH finding (CI / integrity gate)")
    ap.add_argument("--json", action="store_true",
                    help="print scan as JSON")
    ap.add_argument("--build", nargs="*", metavar="TARGET", default=None,
                    help="controlled lake build of targets (default: all)")
    ap.add_argument("--timeout", type=int, default=900,
                    help="per-target wall-clock limit, seconds (default 900)")
    ap.add_argument("--mem-gb", type=float, default=5.0,
                    help="PSS process-tree memory budget per build, GB (default 5)")
    ap.add_argument("--update-baseline", action="store_true")
    ap.add_argument("--log", type=Path, default=Path("/tmp/collatz-lean-build.log"),
                    help="write complete controlled-build output to this file")
    args = ap.parse_args()

    if args.build is not None:
        result = scan()
        print_scan_report(result)
        if any(f["severity"] == "HIGH" for f in result["findings"]):
            print("Refusing to build: HIGH perf findings must be fixed "
                  "first (see above).")
            return 1
        return controlled_build(args.build, args.timeout, args.mem_gb,
                                args.update_baseline, args.log)

    result = scan()
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print_scan_report(result)
    if args.check and any(f["severity"] == "HIGH"
                          for f in result["findings"]):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
