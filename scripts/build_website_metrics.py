#!/usr/bin/env python3
"""Build a read-only, provenance-carrying website metrics snapshot."""
from __future__ import annotations

import json
import math
import subprocess
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]


def read_json(path: str) -> Any:
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def require_seconds_map(value: Any, label: str) -> None:
    if not isinstance(value, dict) or not value:
        raise SystemExit(f"{label} must be a non-empty object")
    for key, seconds in value.items():
        if not isinstance(key, str) or not key:
            raise SystemExit(f"{label} contains an invalid target name")
        if isinstance(seconds, bool) or not isinstance(seconds, (int, float)) or not math.isfinite(seconds) or seconds < 0:
            raise SystemExit(f"{label}.{key} must be a finite non-negative number")


def main() -> None:
    source_paths = [
        "STATUS.md",
        "data/lean_perf_baseline.json",
        "data/lean_perf_report.json",
        "data/lean_warnings_history.json",
    ]
    baseline = read_json("data/lean_perf_baseline.json")
    report = read_json("data/lean_perf_report.json")
    warnings = read_json("data/lean_warnings_history.json")
    claims = read_json("website/data/claims.json")

    require_seconds_map(baseline, "performance baseline")
    if not isinstance(report, dict) or not isinstance(report.get("runs"), list):
        raise SystemExit("Lean performance report must contain a runs list")
    for index, run in enumerate(report["runs"]):
        if not isinstance(run, dict) or not isinstance(run.get("target"), str) or not run["target"]:
            raise SystemExit(f"Invalid performance run at index {index}: missing target")
        seconds = run.get("seconds")
        if isinstance(seconds, bool) or not isinstance(seconds, (int, float)) or not math.isfinite(seconds) or seconds < 0:
            raise SystemExit(f"Invalid performance duration at index {index}")
    if not isinstance(warnings, list) or not warnings:
        raise SystemExit("Lean warning history is empty or invalid")
    for index, item in enumerate(warnings):
        if not isinstance(item, dict) or not isinstance(item.get("date"), str):
            raise SystemExit(f"Invalid warning-history entry at index {index}: missing date")
        entries = item.get("entries")
        if isinstance(entries, bool) or not isinstance(entries, int) or entries < 0:
            raise SystemExit(f"Invalid warning-history entry count at index {index}")
        try:
            datetime.fromisoformat(item["date"].replace("Z", "+00:00"))
        except ValueError as error:
            raise SystemExit(f"Invalid warning-history date at index {index}") from error
    if not isinstance(claims, dict) or not isinstance(claims.get("source"), dict):
        raise SystemExit("Research claim snapshot has no source metadata")
    if not isinstance(claims.get("claims"), list) or not claims["claims"]:
        raise SystemExit("Research claim snapshot is empty or invalid")
    claim_ids = [claim.get("id") for claim in claims["claims"] if isinstance(claim, dict)]
    if len(claim_ids) != len(claims["claims"]) or any(not item for item in claim_ids) or len(set(claim_ids)) != len(claim_ids):
        raise SystemExit("Research claim snapshot contains invalid or duplicate claim IDs")

    source_commits = {path: git("rev-parse", f"HEAD:{path}") for path in source_paths}
    status_last_changed_commit = git("log", "-1", "--format=%H", "--", "STATUS.md")
    if not status_last_changed_commit:
        raise SystemExit("Unable to determine the latest STATUS.md revision")
    claim_snapshot_current = claims["source"].get("commit") == status_last_changed_commit
    warning_history = sorted(warnings, key=lambda item: item["date"])
    snapshot = {
        "schema_version": "1.0.0",
        "snapshot_kind": "generated_read_only_metrics",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "source_commit": git("rev-parse", "HEAD"),
        "evidence_class": "operational_snapshot",
        "sources": [
            {"path": path, "blob_sha": source_commits[path]}
            for path in source_paths
        ],
        "lean": {
            "performance_baseline_seconds": baseline,
            "latest_performance_report": report,
            "warning_history": warning_history,
            "warning_latest": warning_history[-1],
        },
        "research": {
            "claim_snapshot_reviewed": claims["source"].get("last_reviewed"),
            "claim_snapshot_source_commit": claims["source"].get("commit"),
            "status_last_changed_commit": status_last_changed_commit,
            "claim_snapshot_current": claim_snapshot_current,
            "claim_count": len(claims["claims"]),
            "open_claim_count": sum(1 for claim in claims["claims"] if "open" in claim.get("evidence", [])),
            "conditional_claim_count": sum(1 for claim in claims["claims"] if "cited_conditional" in claim.get("evidence", [])),
        },
        "limitations": [
            "This snapshot summarizes repository files; it is not a proof of the Collatz conjecture.",
            "Performance values are only comparable when runner, toolchain, cache state and target are comparable.",
            "Warning-history counts are parser outputs and may represent different scan scopes.",
            "GitHub Actions live status is fetched separately by the browser and may be rate-limited or unavailable.",
        ],
    }
    out = ROOT / "website/data/metrics.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(snapshot, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Wrote {out.relative_to(ROOT)} from {len(source_paths)} source files")


if __name__ == "__main__":
    main()
