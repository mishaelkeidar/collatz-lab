#!/usr/bin/env python3
"""Build a read-only, provenance-carrying website metrics snapshot.

Reads canonical repository data and writes only website/data/metrics.json.
It never edits research inputs, checkpoints, proofs, or experiment outputs.
"""
from __future__ import annotations

import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def read_json(path: str):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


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

    if not isinstance(baseline, dict) or not isinstance(report.get("runs"), list):
        raise SystemExit("Invalid Lean performance inputs")
    if not isinstance(warnings, list) or not warnings:
        raise SystemExit("Lean warning history is empty or invalid")
    if not isinstance(claims.get("claims"), list) or not claims["claims"]:
        raise SystemExit("Research claim snapshot is empty or invalid")

    source_commits = {path: git("rev-parse", f"HEAD:{path}") for path in source_paths}
    status_last_changed_commit = git("log", "-1", "--format=%H", "--", "STATUS.md")
    claim_snapshot_current = claims["source"].get("commit") == status_last_changed_commit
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
            "warning_history": warnings,
            "warning_latest": warnings[-1],
        },
        "research": {
            "claim_snapshot_reviewed": claims["source"].get("last_reviewed"),
            "claim_snapshot_source_commit": claims["source"].get("commit"),
            "status_last_changed_commit": status_last_changed_commit,
            "claim_snapshot_current": claim_snapshot_current,
            "claim_count": len(claims["claims"]),
            "open_claim_count": sum(1 for c in claims["claims"] if "open" in c.get("evidence", [])),
            "conditional_claim_count": sum(1 for c in claims["claims"] if "cited_conditional" in c.get("evidence", [])),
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
