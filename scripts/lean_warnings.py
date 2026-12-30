#!/usr/bin/env python3
"""Warning governance & regression control for the Collatz Lean project.

Why this exists (2026-12-30 audit): a clean project build emits ~338k
warning lines, but 99.98% are one cosmetic category -- Lean 4.37 /
Mathlib module-system import warnings, replayed thousands of times per
import chain. The real warnings (deprecated API, unused tactics/vars)
drown in that noise, and warnings only appear when a module actually
recompiles, so nobody saw them. This script makes warnings governed:

* Scan: parse a captured `lake build` log (and optionally a
  `lake lint --builtin-lint --linters=linter.all` log), classify every
  warning by category and severity, deduplicate exact repeats.
* Baseline: `reports/warnings_baseline.json`. Non-module warnings get
  one entry each with a stable id = hash(file, category, normalized
  message, enclosing declaration, occurrence index among identical
  warnings in that declaration) -- deliberately NOT the line number,
  so moving code does not create false regressions. Module-import
  warnings are aggregated per file (the set of distinct imported
  modules); occurrence counts are recorded for information only,
  because lake replays them a nondeterministic number of times.
* Check: `--check` fails (exit 1) on any warning whose id is not in
  the baseline, on growth of a file's distinct module-import set, and
  on ANY critical warning (sorry/sorryAx/unexpected axioms), baseline
  or not. Existing baseline warnings do not fail the check; they are
  reduced gradually, never silenced wholesale with set_option.
* Report: `reports/WARNING_AUDIT.md` + run history in
  `data/lean_warnings_history.json`.

Severity: critical = sorry/sorryAx/axioms/unproved declarations;
high = deprecated API and proof-structure warnings; medium = unused
variables/tactics/simp args/imports/declarations; low = module-system
import noise, documentation, style, naming.

Usage:
    # full audit scan (clean project build, Mathlib cache kept):
    python3 scripts/lean_warnings.py --build --clean --report
    # check a captured build log against the baseline (CI):
    python3 scripts/lean_warnings.py --log build.log --check --report
    # refresh the baseline after fixing/justifying warnings:
    python3 scripts/lean_warnings.py --log build.log --update-baseline

Exit code 0 = no new/critical warnings (or scan/report succeeded).
"""

import argparse
import collections
import datetime
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "collatz-lean"
BASELINE = ROOT / "reports" / "warnings_baseline.json"
AUDIT_MD = ROOT / "reports" / "WARNING_AUDIT.md"
HISTORY = ROOT / "data" / "lean_warnings_history.json"

WARN_RE = re.compile(
    r"^(?:warning: )?(?P<file>[^\s:]+\.lean)(?::(?P<line>\d+):(?P<col>\d+))?: "
    r"(?:warning: )?(?P<msg>.*)$")
DECL_RE = re.compile(
    r"^(?:private |protected |noncomputable |partial |unsafe )*"
    r"(theorem|lemma|def|instance|structure|inductive|abbrev|example)\s+"
    r"([^\s({:\[]+)")


def classify(msg: str) -> tuple[str, str]:
    """Return (category, severity) for a warning message."""
    m = msg.lower()
    if "sorry" in m or "sorryax" in m or "declaration uses" in m \
            or "depends on axioms" in m and "sorry" in m:
        return "sorry", "critical"
    if "module system" in m:
        return "module-import", "low"
    if "deprecated" in m:
        return "deprecated", "high"
    if "unused tactic" in m or "never executed" in m:
        return "unused-tactic", "medium"
    if "not explicitly referenced" in m or "unused variable" in m:
        return "unused-variable", "medium"
    if "already closes the goal" in m:
        return "simpa-simp", "medium"
    if "unused" in m and ("simp" in m or "argument" in m):
        return "unused-simp-arg", "medium"
    if "missing doc" in m or "doc string" in m:
        return "missing-docs", "low"
    if msg.startswith("Try this") or "havei" in m or "style" in m:
        return "style", "low"
    if "shadow" in m:
        return "shadowing", "medium"
    if "unreachable" in m:
        return "unreachable", "medium"
    return "other", "medium"


def normalize(msg: str) -> str:
    return re.sub(r"\s+", " ", msg).strip()


_decl_cache: dict[str, list[tuple[int, str]]] = {}


def enclosing_decl(rel_file: str, line: int | None) -> str:
    """Nearest declaration at or before `line` in the source file."""
    if not line:
        return ""
    if rel_file not in _decl_cache:
        path = LEAN_DIR / rel_file
        decls = []
        if path.is_file():
            for i, text in enumerate(
                    path.read_text(encoding="utf-8").splitlines(), 1):
                dm = DECL_RE.match(text)
                if dm:
                    decls.append((i, dm.group(2)))
        _decl_cache[rel_file] = decls
    name = ""
    for decl_line, decl_name in _decl_cache[rel_file]:
        if decl_line <= line:
            name = decl_name
        else:
            break
    return name


def parse_log(text: str, source: str) -> list[dict]:
    """Parse warning lines; exact duplicates collapsed with a count."""
    seen: dict[tuple, dict] = {}
    for raw in text.splitlines():
        if "warning:" not in raw:
            continue
        m = WARN_RE.match(raw.strip())
        if not m:
            continue
        f = m.group("file")
        # Normalize to a path relative to collatz-lean/.
        for prefix in (str(LEAN_DIR) + "/", "collatz-lean/"):
            if f.startswith(prefix):
                f = f[len(prefix):]
        if not f.startswith("CollatzLean"):
            continue  # dependency warnings are not ours to govern
        line = int(m.group("line")) if m.group("line") else None
        col = int(m.group("col")) if m.group("col") else None
        msg = normalize(m.group("msg"))
        if not msg or msg.startswith("The binding can be removed"):
            continue  # hint continuation line, not a warning itself
        key = (f, line, col, msg)
        if key in seen:
            seen[key]["occurrences"] += 1
            continue
        category, severity = classify(msg)
        seen[key] = {
            "file": f, "line": line, "col": col, "message": msg,
            "category": category, "severity": severity, "source": source,
            "occurrences": 1,
        }
    return list(seen.values())


def build_entries(warnings: list[dict]) -> list[dict]:
    """Baseline entries: individual for real warnings, aggregated
    per-file for module-import noise."""
    entries = []
    module_files: dict[str, dict] = {}
    occurrence_index: collections.Counter = collections.Counter()
    for w in sorted(warnings, key=lambda x: (x["file"], x["line"] or 0,
                                             x["col"] or 0, x["message"])):
        if w["category"] == "module-import":
            agg = module_files.setdefault(w["file"], {
                "file": w["file"], "category": "module-import",
                "severity": "low", "imports": set(), "occurrences": 0})
            im = re.search(r"imports `([^`]+)`", w["message"])
            if im:
                agg["imports"].add(im.group(1))
            agg["occurrences"] += w["occurrences"]
            continue
        decl = enclosing_decl(w["file"], w["line"])
        occ_key = (w["file"], w["category"], w["message"], decl, w["source"])
        occurrence_index[occ_key] += 1
        ident = hashlib.sha256("|".join(
            [w["file"], w["category"], w["message"], decl,
             str(occurrence_index[occ_key]), w["source"]]
        ).encode()).hexdigest()[:16]
        entries.append({
            "id": ident, "file": w["file"], "line": w["line"],
            "col": w["col"], "category": w["category"],
            "severity": w["severity"], "message": w["message"],
            "declaration": decl, "source": w["source"],
            "occurrences": w["occurrences"],
            "status": "open", "reason": "",
        })
    for f in sorted(module_files):
        agg = module_files[f]
        ident = hashlib.sha256(
            f"{f}|module-import".encode()).hexdigest()[:16]
        entries.append({
            "id": ident, "file": f, "line": None, "col": None,
            "category": "module-import", "severity": "low",
            "message": "imports designed for the module system; "
                       "consider adding `module` (aggregated per file)",
            "declaration": "", "source": "build",
            "distinct_imports": sorted(agg["imports"]),
            "occurrences": agg["occurrences"],
            "status": "justified",
            "reason": "Lean 4.37/Mathlib module-system migration noise, "
                      "replayed per import chain; fixing means migrating "
                      "the file to `module`, a deliberate separate step. "
                      "Gated on growth of distinct_imports, not on the "
                      "nondeterministic occurrence count.",
        })
    return entries


def load_baseline() -> list[dict]:
    if BASELINE.is_file():
        return json.loads(BASELINE.read_text(encoding="utf-8"))["entries"]
    return []


def compare(entries: list[dict], baseline: list[dict]):
    """Return (new, fixed, critical, grown_module_files)."""
    base_by_id = {e["id"]: e for e in baseline}
    cur_ids = {e["id"] for e in entries}
    new, grown = [], []
    for e in entries:
        old = base_by_id.get(e["id"])
        if old is None:
            new.append(e)
        elif e["category"] == "module-import":
            added = set(e["distinct_imports"]) - set(
                old.get("distinct_imports", []))
            if added:
                grown.append((e, sorted(added)))
    fixed = [e for e in baseline if e["id"] not in cur_ids]
    critical = [e for e in entries if e["severity"] == "critical"]
    return new, fixed, critical, grown


def summarize(entries: list[dict]) -> dict:
    by_sev = collections.Counter(e["severity"] for e in entries)
    by_cat = collections.Counter(e["category"] for e in entries)
    by_file = collections.Counter(e["file"] for e in entries)
    occurrences = sum(e["occurrences"] for e in entries)
    return {"entries": len(entries), "occurrences": occurrences,
            "by_severity": dict(by_sev), "by_category": dict(by_cat),
            "by_file": dict(by_file.most_common())}


def run_build(clean: bool, timeout: int, log_path: Path) -> str:
    perf = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "lean_perf_guard.py"),
         "--check"], capture_output=True, text=True)
    if perf.returncode != 0:
        print("lean perf guard HIGH findings; refusing to build")
        print("\n".join(l for l in perf.stdout.splitlines()
                        if l.startswith("[HIGH]")))
        sys.exit(1)
    print("[warnings] perf guard PASS; building"
          + (" (clean project artifacts)" if clean else ""))
    if clean:
        shutil.rmtree(LEAN_DIR / ".lake" / "build", ignore_errors=True)
    env_path = str(Path.home() / ".elan" / "bin")
    import os
    env = dict(os.environ)
    env["PATH"] = env_path + os.pathsep + env.get("PATH", "")
    proc = subprocess.run(["lake", "build"], cwd=LEAN_DIR, env=env,
                          capture_output=True, text=True, timeout=timeout)
    log_path.write_text(proc.stdout + proc.stderr, encoding="utf-8")
    print(f"[warnings] build exit {proc.returncode}, log: {log_path}")
    if proc.returncode != 0:
        print("\n".join((proc.stdout + proc.stderr).splitlines()[-20:]))
        sys.exit(1)
    return proc.stdout + proc.stderr


def write_report(entries, baseline, new, fixed, critical, grown,
                 summary, lint_note: str) -> None:
    today = datetime.date.today().isoformat()
    sev = summary["by_severity"]
    lines = [
        "# ביקורת אזהרות Lean — WARNING_AUDIT",
        "",
        f"עודכן: {today}. מעמד: עדכני. מנגנון: "
        "`scripts/lean_warnings.py`, בסיס: "
        "`reports/warnings_baseline.json`.",
        "",
        "## תמונת מצב",
        "",
        f"- רשומות אזהרה (אחרי כיווץ כפילויות מדויקות ואיגוד "
        f"module-import לפי קובץ): **{summary['entries']}**",
        f"- מופעי שורות־אזהרה גולמיים בלוג הבנייה: "
        f"**{summary['occurrences']:,}** (רובם replay של "
        f"module-import; המספר אינו יציב בין הרצות ואינו שער)",
        f"- לפי חומרה: קריטי {sev.get('critical', 0)}, "
        f"גבוה {sev.get('high', 0)}, בינוני {sev.get('medium', 0)}, "
        f"נמוך {sev.get('low', 0)}",
        "- לפי קטגוריה: " + ", ".join(
            f"{k} {v}" for k, v in sorted(
                summary["by_category"].items(), key=lambda kv: -kv[1])),
        f"- אזהרות חדשות מול הבסיס: **{len(new)}**; "
        f"תוקנו/נעלמו מהבסיס: **{len(fixed)}**; "
        f"קריטיות: **{len(critical)}**; "
        f"קבצי module-import שגדלו: **{len(grown)}**",
        f"- lint: {lint_note}",
        "",
        "## מודולים עם ריכוז האזהרות הגבוה ביותר (רשומות)",
        "",
        "| קובץ | רשומות |",
        "|---|---:|",
    ]
    for f, c in list(summary["by_file"].items())[:12]:
        lines.append(f"| `{f}` | {c} |")
    lines += ["", "## אזהרות שנותרו (לא module-import)", ""]
    rest = [e for e in entries if e["category"] != "module-import"]
    if rest:
        lines += ["| קובץ:שורה | חומרה | קטגוריה | הודעה | סטטוס |",
                  "|---|---|---|---|---|"]
        for e in rest:
            loc = f"{e['file']}:{e['line']}" if e["line"] else e["file"]
            lines.append(
                f"| `{loc}` | {e['severity']} | {e['category']} | "
                f"{e['message']} | {e['status']} |")
    else:
        lines.append("אין. כל האזהרות האמיתיות תוקנו; נשאר רק רעש "
                     "module-import המאוגד בבסיס.")
    if new:
        lines += ["", "## אזהרות חדשות (regression)", ""]
        for e in new:
            lines.append(f"- `{e['file']}:{e['line']}` "
                         f"[{e['severity']}/{e['category']}] {e['message']}")
    if fixed:
        lines += ["", "## תוקנו מאז הבסיס", ""]
        for e in fixed:
            lines.append(f"- `{e['file']}` [{e['category']}] {e['message']}")
    if HISTORY.is_file():
        hist = json.loads(HISTORY.read_text(encoding="utf-8"))
        if hist:
            prev = hist[-1]
            lines += [
                "",
                "## השוואה להרצה קודמת",
                "",
                f"- הרצה קודמת ({prev['date']}): {prev['entries']} "
                f"רשומות, חומרה {prev['by_severity']}, קטגוריות "
                f"{prev['by_category']}.",
                f"- נוכחית: {summary['entries']} רשומות, חומרה "
                f"{summary['by_severity']}. היסטוריה מלאה: "
                f"`data/lean_warnings_history.json`.",
            ]
    lines += [
        "",
        "## שער הוכחות",
        "",
        "קריטי (sorry/sorryAx/אקסיומות לא צפויות) נכשל תמיד, גם אם "
        "היה בבסיס. הבדיקה המלאה היא `scripts/check_proof_integrity.py` "
        "(סריקת טוקנים + `#print axioms` ל־9 משפטי כותרת; אקסיומות "
        "לגיטימיות: propext/Classical.choice/Quot.sound בלבד).",
        "",
        "## CI",
        "",
        "צעד האזהרות ב־`.github/workflows/ci.yml` המקומי מריץ את "
        "הבדיקה על לוג הבנייה; הוספה ל־GitHub ידנית (אין הרשאת "
        "workflows לאפליקציה). השורות המדויקות בדוח המפגש וב־"
        "SYSTEM.md.",
        "",
    ]
    AUDIT_MD.write_text("\n".join(lines), encoding="utf-8")
    print(f"[warnings] report: {AUDIT_MD.relative_to(ROOT)}")


def record_history(summary, new, fixed, critical) -> None:
    history = []
    if HISTORY.is_file():
        history = json.loads(HISTORY.read_text(encoding="utf-8"))
    history.append({
        "date": datetime.datetime.now().isoformat(timespec="seconds"),
        "entries": summary["entries"],
        "occurrences": summary["occurrences"],
        "by_severity": summary["by_severity"],
        "by_category": summary["by_category"],
        "new_vs_baseline": len(new), "fixed_vs_baseline": len(fixed),
        "critical": len(critical),
    })
    HISTORY.parent.mkdir(exist_ok=True)
    HISTORY.write_text(json.dumps(history, ensure_ascii=False, indent=2),
                       encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--log", type=Path, help="captured lake build log")
    ap.add_argument("--lint-log", type=Path, help="captured lake lint log")
    ap.add_argument("--build", action="store_true",
                    help="run a controlled lake build and scan it")
    ap.add_argument("--clean", action="store_true",
                    help="with --build: delete project build artifacts "
                         "first (Mathlib cache kept) for a full scan")
    ap.add_argument("--timeout", type=int, default=1200)
    ap.add_argument("--check", action="store_true",
                    help="fail on new/critical warnings vs baseline")
    ap.add_argument("--update-baseline", action="store_true",
                    help="rewrite baseline from this scan (status/reason "
                         "of surviving ids are preserved)")
    ap.add_argument("--lint-note", default=None,
                    help="override the lint status line in the report")
    ap.add_argument("--report", action="store_true",
                    help="write reports/WARNING_AUDIT.md + history")
    args = ap.parse_args()

    if args.build:
        log_path = args.log or Path("/tmp/lean_warnings_build.log")
        text = run_build(args.clean, args.timeout, log_path)
    elif args.log:
        text = args.log.read_text(encoding="utf-8", errors="replace")
    else:
        ap.error("give --log FILE or --build")

    warnings = parse_log(text, "build")
    lint_note = args.lint_note or "לא הורץ בהרצה זו"
    if args.lint_log:
        lint_warnings = parse_log(
            args.lint_log.read_text(encoding="utf-8", errors="replace"),
            "lint")
        # Lint rebuilds modules, so it re-reports build warnings;
        # keep only lint-only categories to avoid double counting.
        lint_only = [w for w in lint_warnings
                     if w["category"] in ("missing-docs", "style",
                                          "shadowing", "unreachable")]
        warnings += lint_only
        lint_note = (f"`lake lint --builtin-lint --linters=linter.all`: "
                     f"{len(lint_warnings)} אזהרות, מהן "
                     f"{len(lint_only)} ייחודיות ל־lint "
                     f"(תיעוד/סגנון) ונכנסו לבסיס")
    entries = build_entries(warnings)
    baseline = load_baseline()
    new, fixed, critical, grown = compare(entries, baseline)
    summary = summarize(entries)
    print(f"[warnings] entries={summary['entries']} "
          f"occurrences={summary['occurrences']} "
          f"severity={summary['by_severity']} "
          f"category={summary['by_category']}")
    print(f"[warnings] vs baseline: new={len(new)} fixed={len(fixed)} "
          f"critical={len(critical)} module-grown={len(grown)}")

    if args.update_baseline:
        old = {e["id"]: e for e in baseline}
        for e in entries:
            if e["id"] in old:
                e["status"] = old[e["id"]].get("status", e["status"])
                e["reason"] = old[e["id"]].get("reason", e["reason"])
        BASELINE.parent.mkdir(exist_ok=True)
        BASELINE.write_text(json.dumps({
            "generated": datetime.date.today().isoformat(),
            "note": "Stable ids exclude line numbers; module-import "
                    "aggregated per file and gated on distinct_imports "
                    "growth. See scripts/lean_warnings.py.",
            "entries": entries,
        }, ensure_ascii=False, indent=2), encoding="utf-8")
        print(f"[warnings] baseline written: "
              f"{BASELINE.relative_to(ROOT)} ({len(entries)} entries)")
        baseline = entries
        new, fixed, critical, grown = compare(entries, baseline)

    if args.report:
        write_report(entries, baseline, new, fixed, critical, grown,
                     summary, lint_note)
        record_history(summary, new, fixed, critical)

    if args.check:
        problems = []
        for e in critical:
            problems.append(f"CRITICAL {e['file']}:{e['line']} {e['message']}")
        for e in new:
            problems.append(f"NEW [{e['severity']}/{e['category']}] "
                            f"{e['file']}:{e['line']} {e['message']}")
        for e, added in grown:
            problems.append(f"MODULE-IMPORT GROWTH {e['file']}: "
                            f"new imports {added}")
        if problems:
            print("\nWARNING GATE: FAIL")
            for p in problems:
                print(f"  - {p}")
            return 1
        print("WARNING GATE: PASS (no new/critical warnings)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
