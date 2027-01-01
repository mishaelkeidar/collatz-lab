"""Strict validation for operational telemetry inputs consumed by the website.

These checks establish data integrity and provenance shape; they do not establish
mathematical truth or make incomparable measurements comparable.
"""
from __future__ import annotations

import math
import re
from datetime import date, datetime
from typing import Any

_SHA1 = re.compile(r"^[0-9a-f]{40}$")


def _count(value: Any, label: str) -> None:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise ValueError(f"{label} must be a non-negative integer")


def _positive_number(value: Any, label: str) -> None:
    if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value) or value <= 0:
        raise ValueError(f"{label} must be a finite positive number")


def validate_seconds_map(value: Any, label: str) -> None:
    if not isinstance(value, dict) or not value:
        raise ValueError(f"{label} must be a non-empty object")
    for key, seconds in value.items():
        if not isinstance(key, str) or not key.strip():
            raise ValueError(f"{label} contains an invalid target name")
        if isinstance(seconds, bool) or not isinstance(seconds, (int, float)) or not math.isfinite(seconds) or seconds < 0:
            raise ValueError(f"{label}.{key} must be a finite non-negative number")


def validate_performance_report(report: Any) -> None:
    if not isinstance(report, dict):
        raise ValueError("Lean performance report must be an object")
    runs = report.get("runs")
    if not isinstance(runs, list) or not runs:
        raise ValueError("Lean performance report must contain at least one run")
    targets: set[str] = set()
    for index, run in enumerate(runs):
        label = f"performance runs[{index}]"
        if not isinstance(run, dict):
            raise ValueError(f"{label} must be an object")
        target = run.get("target")
        if not isinstance(target, str) or not target.strip():
            raise ValueError(f"{label} is missing a target")
        if target in targets:
            raise ValueError(f"duplicate performance target: {target}")
        targets.add(target)
        seconds = run.get("seconds")
        if isinstance(seconds, bool) or not isinstance(seconds, (int, float)) or not math.isfinite(seconds) or seconds < 0:
            raise ValueError(f"{label}.seconds must be a finite non-negative number")
        status = run.get("status")
        if not isinstance(status, str) or not status.strip():
            raise ValueError(f"{label}.status must be a non-empty string")
    regressions = report.get("regressions")
    if not isinstance(regressions, list):
        raise ValueError("Lean performance report.regressions must be a list")
    for field in ("timeout_s", "mem_gb"):
        if field in report:
            _positive_number(report[field], f"Lean performance report.{field}")


def validate_warning_history(history: Any) -> None:
    if not isinstance(history, list) or not history:
        raise ValueError("Lean warning history must be a non-empty list")
    previous: datetime | None = None
    for index, item in enumerate(history):
        label = f"warning history[{index}]"
        if not isinstance(item, dict):
            raise ValueError(f"{label} must be an object")
        raw_date = item.get("date")
        if not isinstance(raw_date, str) or not raw_date.strip():
            raise ValueError(f"{label}.date must be a non-empty string")
        try:
            current = datetime.fromisoformat(raw_date.replace("Z", "+00:00"))
        except ValueError as error:
            raise ValueError(f"{label}.date must be ISO 8601") from error
        if previous is not None and current <= previous:
            raise ValueError("warning history dates must be strictly increasing")
        previous = current

        for field in ("entries", "occurrences", "new_vs_baseline", "fixed_vs_baseline", "critical"):
            _count(item.get(field), f"{label}.{field}")
        if item["critical"] > item["entries"]:
            raise ValueError(f"{label}.critical cannot exceed entries")
        for field in ("by_severity", "by_category"):
            counts = item.get(field)
            if not isinstance(counts, dict) or not counts:
                raise ValueError(f"{label}.{field} must be a non-empty object")
            for key, count in counts.items():
                if not isinstance(key, str) or not key.strip():
                    raise ValueError(f"{label}.{field} contains an invalid key")
                _count(count, f"{label}.{field}.{key}")
            if sum(counts.values()) != item["entries"]:
                raise ValueError(f"{label}.{field} totals must equal entries")


def validate_claim_snapshot(claims: Any) -> None:
    if not isinstance(claims, dict):
        raise ValueError("Research claim snapshot must be an object")
    source = claims.get("source")
    if not isinstance(source, dict):
        raise ValueError("Research claim snapshot has no source metadata")
    if source.get("file") != "STATUS.md":
        raise ValueError("Research claim snapshot source.file must be STATUS.md")
    if not isinstance(source.get("ref"), str) or not source["ref"].strip():
        raise ValueError("Research claim snapshot source.ref is missing")
    if not isinstance(source.get("commit"), str) or not _SHA1.fullmatch(source["commit"]):
        raise ValueError("Research claim snapshot source.commit must be a full Git SHA")
    reviewed = source.get("last_reviewed")
    if not isinstance(reviewed, str):
        raise ValueError("Research claim snapshot source.last_reviewed is missing")
    try:
        date.fromisoformat(reviewed)
    except ValueError as error:
        raise ValueError("Research claim snapshot source.last_reviewed must be an ISO date") from error

    records = claims.get("claims")
    if not isinstance(records, list) or not records:
        raise ValueError("Research claim snapshot is empty or invalid")
    ids: set[str] = set()
    for index, claim in enumerate(records):
        label = f"research claims[{index}]"
        if not isinstance(claim, dict):
            raise ValueError(f"{label} must be an object")
        claim_id = claim.get("id")
        if not isinstance(claim_id, str) or not claim_id.strip() or claim_id in ids:
            raise ValueError(f"{label} has a missing or duplicate ID")
        ids.add(claim_id)
        for field in ("title", "status_label", "summary"):
            if not isinstance(claim.get(field), str) or not claim[field].strip():
                raise ValueError(f"{label}.{field} must be a non-empty string")
        for field in ("evidence", "caveats", "artifacts"):
            value = claim.get(field)
            if not isinstance(value, list) or not value:
                raise ValueError(f"{label}.{field} must be a non-empty list")
        if any(not isinstance(item, str) or not item.strip() for item in claim["evidence"] + claim["caveats"]):
            raise ValueError(f"{label} evidence and caveats must contain non-empty strings")
        for artifact in claim["artifacts"]:
            if not isinstance(artifact, dict) or not isinstance(artifact.get("path"), str) or not artifact["path"].strip():
                raise ValueError(f"{label}.artifacts contains an invalid artifact")


def validate_telemetry_inputs(baseline: Any, report: Any, warnings: Any, claims: Any) -> None:
    validate_seconds_map(baseline, "performance baseline")
    validate_performance_report(report)
    validate_warning_history(warnings)
    validate_claim_snapshot(claims)
