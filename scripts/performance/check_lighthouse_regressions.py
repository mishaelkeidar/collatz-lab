#!/usr/bin/env python3
"""Compare Lighthouse samples with a device/page-specific baseline.

Core Web Vitals/Lighthouse budgets are hard gates. Baseline-relative changes
are advisory until enough long-term history exists to calibrate them.
"""
from __future__ import annotations

import argparse
import json
import math
import statistics
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

METRICS = (
    "performance_score",
    "first_contentful_paint",
    "largest_contentful_paint",
    "total_blocking_time",
    "cumulative_layout_shift",
)
AUDIT_IDS = {
    "first_contentful_paint": "first-contentful-paint",
    "largest_contentful_paint": "largest-contentful-paint",
    "total_blocking_time": "total-blocking-time",
    "cumulative_layout_shift": "cumulative-layout-shift",
}
EXPECTED_PAGES = {"homepage", "dashboard"}


def finite_number(value: Any, label: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
        raise ValueError(f"{label} must be a finite number")
    return float(value)


def median_and_mad(values: list[float]) -> tuple[float, float]:
    median = statistics.median(values)
    mad = statistics.median(abs(value - median) for value in values)
    return median, mad


def page_for_url(url: str) -> str:
    if url.rstrip("/").endswith("/collatz-lab"):
        return "homepage"
    if url.rstrip("/").endswith("/collatz-lab/dashboard.html"):
        return "dashboard"
    raise ValueError(f"Unexpected Lighthouse URL: {url}")


def load_samples(reports_dir: Path, device: str) -> tuple[dict[str, list[dict[str, float]]], str]:
    files = sorted(reports_dir.glob("*.report.json"))
    if not files:
        raise ValueError(f"No Lighthouse *.report.json files found in {reports_dir}")
    grouped: dict[str, list[dict[str, float]]] = {}
    versions: set[str] = set()
    for path in files:
        try:
            report = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as error:
            raise ValueError(f"Cannot read Lighthouse report {path.name}: {error}") from error
        if not isinstance(report, dict):
            raise ValueError(f"{path.name} must contain a JSON object")
        version = report.get("lighthouseVersion")
        if not isinstance(version, str) or not version.strip():
            raise ValueError(f"{path.name} has no Lighthouse version")
        versions.add(version)
        url = report.get("finalUrl") or report.get("requestedUrl")
        if not isinstance(url, str):
            raise ValueError(f"{path.name} has no final/requested URL")
        page = page_for_url(url)
        categories = report.get("categories")
        audits = report.get("audits")
        if not isinstance(categories, dict) or not isinstance(audits, dict):
            raise ValueError(f"{path.name} has no categories/audits")
        performance = categories.get("performance")
        if not isinstance(performance, dict):
            raise ValueError(f"{path.name} has no performance category")
        values = {
            "performance_score": finite_number(performance.get("score"), f"{path.name} performance score"),
        }
        for metric, audit_id in AUDIT_IDS.items():
            audit = audits.get(audit_id)
            if not isinstance(audit, dict):
                raise ValueError(f"{path.name} is missing audit {audit_id}")
            values[metric] = finite_number(audit.get("numericValue"), f"{path.name} {audit_id}")
        grouped.setdefault(f"{device}:{page}", []).append(values)
    if len(versions) != 1:
        raise ValueError(f"Mixed Lighthouse versions in report set: {sorted(versions)}")
    for page in EXPECTED_PAGES:
        key = f"{device}:{page}"
        if len(grouped.get(key, [])) < 3:
            raise ValueError(f"{key} needs at least 3 valid Lighthouse samples")
    if set(grouped) != {f"{device}:{page}" for page in EXPECTED_PAGES}:
        raise ValueError(f"Unexpected report groups for {device}: {sorted(grouped)}")
    return grouped, next(iter(versions))


def validate_baseline(baseline: Any, device: str, lighthouse_version: str) -> dict[str, Any]:
    if not isinstance(baseline, dict) or baseline.get("schema_version") != "1.0.0":
        raise ValueError("Unsupported or missing baseline schema_version")
    if baseline.get("baseline_kind") != "lighthouse_regression_baseline":
        raise ValueError("Invalid Lighthouse baseline_kind")
    source = baseline.get("source")
    if not isinstance(source, dict) or source.get("lighthouse_version") != lighthouse_version:
        raise ValueError("Lighthouse version differs from baseline; recalibrate baseline before comparing")
    metrics = baseline.get("metrics")
    groups = baseline.get("groups")
    policy = baseline.get("regression_policy")
    if not isinstance(metrics, dict) or not isinstance(groups, dict) or not isinstance(policy, dict):
        raise ValueError("Baseline metrics, groups, and regression_policy must be objects")
    if finite_number(policy.get("relative_tolerance"), "relative_tolerance") <= 0:
        raise ValueError("relative_tolerance must be positive")
    if finite_number(policy.get("mad_multiplier"), "mad_multiplier") <= 0:
        raise ValueError("mad_multiplier must be positive")
    if isinstance(policy.get("minimum_samples"), bool) or not isinstance(policy.get("minimum_samples"), int) or policy["minimum_samples"] < 3:
        raise ValueError("minimum_samples must be an integer of at least 3")
    for metric in METRICS:
        if metric not in metrics:
            raise ValueError(f"Baseline is missing metric {metric}")
    for page in EXPECTED_PAGES:
        key = f"{device}:{page}"
        group = groups.get(key)
        if not isinstance(group, dict) or group.get("device") != device or group.get("page") != page:
            raise ValueError(f"Baseline is missing valid group {key}")
        if group.get("sample_count", 0) < policy["minimum_samples"]:
            raise ValueError(f"Baseline group {key} has insufficient samples")
        values = group.get("metrics")
        if not isinstance(values, dict):
            raise ValueError(f"Baseline group {key} has no metrics")
        for metric in METRICS:
            record = values.get(metric)
            if not isinstance(record, dict):
                raise ValueError(f"Baseline group {key} is missing {metric}")
            if finite_number(record.get("median"), f"{key}.{metric}.median") < 0:
                raise ValueError(f"{key}.{metric}.median cannot be negative")
            if finite_number(record.get("mad"), f"{key}.{metric}.mad") < 0:
                raise ValueError(f"{key}.{metric}.mad cannot be negative")
    return baseline


def evaluate(grouped: dict[str, list[dict[str, float]]], baseline: dict[str, Any],
             device: str, lighthouse_version: str, source_commit: str | None = None) -> dict[str, Any]:
    baseline = validate_baseline(baseline, device, lighthouse_version)
    policy = baseline["regression_policy"]
    tolerance = float(policy["relative_tolerance"])
    mad_multiplier = float(policy["mad_multiplier"])
    output: dict[str, Any] = {
        "schema_version": "1.0.0",
        "report_kind": "lighthouse_regression_analysis",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "device": device,
        "lighthouse_version": lighthouse_version,
        "source_commit": source_commit,
        "baseline_source": baseline["source"],
        "status": "pass",
        "groups": {},
        "regressions": [],
        "budget_violations": [],
        "limitations": [
            "Baseline-relative signals are advisory and use three-run medians, MAD, a relative tolerance, and metric-specific noise floors.",
            "Hard budgets use Lighthouse/Web Vitals good thresholds where applicable.",
            "Comparisons are isolated by device, page, and Lighthouse version; runner or network drift may still affect results.",
        ],
    }
    for key, samples in sorted(grouped.items()):
        page = key.split(":", 1)[1]
        baseline_group = baseline["groups"][key]
        current_metrics: dict[str, Any] = {}
        for metric in METRICS:
            values = [sample[metric] for sample in samples]
            current_median, current_mad = median_and_mad(values)
            baseline_metric = baseline_group["metrics"][metric]
            baseline_median = float(baseline_metric["median"])
            baseline_mad = float(baseline_metric["mad"])
            config = baseline["metrics"][metric]
            direction = config.get("direction", "lower_is_better")
            if direction == "higher_is_better":
                adverse_delta = baseline_median - current_median
                budget_bad = current_median < finite_number(config.get("budget_min"), f"{metric}.budget_min")
            else:
                adverse_delta = current_median - baseline_median
                budget_bad = current_median > finite_number(config.get("budget_max"), f"{metric}.budget_max")
            noise_floor = finite_number(config.get("regression_floor"), f"{metric}.regression_floor")
            threshold = max(abs(baseline_median) * tolerance, baseline_mad * mad_multiplier, noise_floor)
            regressed = adverse_delta > threshold
            current_metrics[metric] = {
                "median": round(current_median, 6),
                "mad": round(current_mad, 6),
                "baseline_median": round(baseline_median, 6),
                "adverse_delta": round(adverse_delta, 6),
                "regression_threshold": round(threshold, 6),
                "regression_detected": regressed,
                "budget": config.get("budget_min") if direction == "higher_is_better" else config.get("budget_max"),
                "budget_direction": direction,
                "budget_violated": budget_bad,
                "unit": config.get("unit"),
            }
            if regressed:
                output["regressions"].append({
                    "group": key, "metric": metric, "baseline_median": round(baseline_median, 6),
                    "current_median": round(current_median, 6), "adverse_delta": round(adverse_delta, 6),
                    "threshold": round(threshold, 6), "severity": "advisory",
                })
            if budget_bad:
                output["budget_violations"].append({
                    "group": key, "metric": metric, "current_median": round(current_median, 6),
                    "budget": config.get("budget_min") if direction == "higher_is_better" else config.get("budget_max"),
                    "direction": direction,
                })
        output["groups"][key] = {"device": device, "page": page, "sample_count": len(samples), "metrics": current_metrics}
    if output["budget_violations"]:
        output["status"] = "fail"
    return output


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports-dir", type=Path, required=True)
    parser.add_argument("--device", choices=("mobile", "desktop"), required=True)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    try:
        baseline = json.loads(args.baseline.read_text(encoding="utf-8"))
        grouped, version = load_samples(args.reports_dir, args.device)
        result = evaluate(grouped, baseline, args.device, version, source_commit=__import__("os").environ.get("GITHUB_SHA"))
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    except (OSError, json.JSONDecodeError, ValueError) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        return 2
    for group, details in result["groups"].items():
        score = details["metrics"]["performance_score"]["median"]
        lcp = details["metrics"]["largest_contentful_paint"]["median"]
        tbt = details["metrics"]["total_blocking_time"]["median"]
        print(f"{group}: score={score:.3f}, LCP={lcp:.1f} ms, TBT={tbt:.1f} ms")
    print(f"Advisory regressions: {len(result['regressions'])}; budget violations: {len(result['budget_violations'])}")
    return 1 if result["status"] == "fail" else 0


if __name__ == "__main__":
    raise SystemExit(main())
