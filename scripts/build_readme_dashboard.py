#!/usr/bin/env python3
"""Generate the README's provenance-aware live SVG dashboard.

The dashboard combines public GitHub operational metadata with the validated,
read-only research metrics snapshot generated earlier in the Pages workflow.
Unavailable API fields are rendered as UNAVAILABLE, never fabricated.
"""
from __future__ import annotations

import html
import json
import os
import re
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
API_ROOT = "https://api.github.com"
DEFAULT_REPOSITORY = "mishaelkeidar/collatz-lab"
COLORS = {"success": "#37D6A3", "failure": "#FF6B7A", "pending": "#FFC46B", "unknown": "#91A4C2"}


def fetch_json(path: str, token: str = "") -> dict[str, Any]:
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "collatz-lab-readme-dashboard",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"
    request = Request(f"{API_ROOT}{path}", headers=headers)
    with urlopen(request, timeout=18) as response:
        payload = json.loads(response.read().decode("utf-8"))
    if not isinstance(payload, dict):
        raise ValueError(f"Expected a JSON object from {path}")
    return payload


def safe_text(value: Any, limit: int = 90) -> str:
    text = str(value if value is not None else "")
    text = re.sub(r"[\x00-\x1f\x7f]", " ", text)
    return html.escape(text[:limit], quote=True)


def number(value: Any) -> str:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        return "UNAVAILABLE"
    return f"{value:,}"


def run_state(run: dict[str, Any] | None) -> tuple[str, str, str]:
    if not run:
        return "UNAVAILABLE", "unknown", ""
    status = run.get("status")
    conclusion = run.get("conclusion")
    if status != "completed":
        return str(status or "IN PROGRESS").replace("_", " ").upper(), "pending", str(run.get("html_url") or "")
    if conclusion == "success":
        return "PASS", "success", str(run.get("html_url") or "")
    if conclusion in {"failure", "cancelled", "timed_out", "action_required"}:
        return str(conclusion).replace("_", " ").upper(), "failure", str(run.get("html_url") or "")
    return str(conclusion or "COMPLETED").replace("_", " ").upper(), "unknown", str(run.get("html_url") or "")


def workflow_runs(payload: dict[str, Any], suffix: str) -> list[dict[str, Any]]:
    runs = payload.get("workflow_runs", [])
    if not isinstance(runs, list):
        return []
    selected = []
    for run in runs:
        if not isinstance(run, dict):
            continue
        path = str(run.get("path") or "").split("@", 1)[0]
        if path.endswith(suffix):
            selected.append(run)
    return selected


def svg_text(x: int, y: int, value: Any, *, size: int = 20, color: str = "#EEF5FF",
             weight: int = 500, family: str = "Arial,Helvetica,sans-serif",
             anchor: str = "start", letter_spacing: str = "0") -> str:
    return (
        f'<text x="{x}" y="{y}" fill="{color}" font-family="{family}" '
        f'font-size="{size}" font-weight="{weight}" text-anchor="{anchor}" '
        f'letter-spacing="{letter_spacing}">{safe_text(value, 150)}</text>'
    )


def metric_card(x: int, label: str, value: str, accent: str, note: str) -> str:
    return (
        f'<g><rect x="{x}" y="142" width="300" height="126" rx="18" fill="#101D35" '
        f'stroke="#293C5D"/><rect x="{x}" y="142" width="5" height="126" rx="2.5" fill="{accent}"/>'
        f'{svg_text(x + 24, 176, label, size=11, color="#93A9C9", weight=700, family="monospace", letter_spacing="1.5")}'
        f'{svg_text(x + 24, 226, value, size=38, color="#F4F8FF", weight=700, family="monospace")}'
        f'{svg_text(x + 24, 250, note, size=11, color="#91A4C2")}</g>'
    )


def status_panel(x: int, y: int, label: str, run: dict[str, Any] | None) -> str:
    state, tone, url = run_state(run)
    accent = COLORS[tone]
    stamp = str((run or {}).get("created_at") or "No workflow run returned")
    content = (
        f'<g><rect x="{x}" y="{y}" width="420" height="94" rx="16" fill="#101D35" stroke="#293C5D"/>'
        f'<circle cx="{x + 26}" cy="{y + 31}" r="6" fill="{accent}"/>'
        f'{svg_text(x + 44, y + 35, label, size=11, color="#93A9C9", weight=700, family="monospace", letter_spacing="1.2")}'
        f'{svg_text(x + 22, y + 69, state, size=23, color=accent, weight=700, family="monospace")}'
        f'{svg_text(x + 398, y + 68, stamp[:10], size=10, color="#91A4C2", anchor="end", family="monospace")}'
        f'</g>'
    )
    if url.startswith("https://github.com/"):
        content = f'<a href="{safe_text(url, 300)}">{content}</a>'
    return content


def build_svg(repository: dict[str, Any], runs_payload: dict[str, Any],
              metrics: dict[str, Any], generated_at: str, repo_name: str) -> str:
    runs = runs_payload.get("workflow_runs", [])
    if not isinstance(runs, list):
        runs = []
    ci_runs = workflow_runs(runs_payload, "/ci.yml")
    pages_runs = workflow_runs(runs_payload, "/pages.yml")
    ci_latest = ci_runs[0] if ci_runs else None
    pages_latest = pages_runs[0] if pages_runs else None

    research = metrics.get("research", {}) if isinstance(metrics.get("research"), dict) else {}
    claims = number(research.get("claim_count"))
    claim_state = "snapshot current" if research.get("claim_snapshot_current") is True else (
        "snapshot stale" if research.get("claim_snapshot_current") is False else "snapshot status unavailable"
    )
    snapshot_commit = str(metrics.get("source_commit") or "unavailable")
    pushed = str(repository.get("pushed_at") or "unavailable")
    pushed_label = pushed[:10] if pushed != "unavailable" else "push time unavailable"

    cards = [
        metric_card(64, "STARS", number(repository.get("stargazers_count")), "#00D9C8", "public repository signal"),
        metric_card(374, "FORKS", number(repository.get("forks_count")), "#6FB8FF", "community copies"),
        metric_card(684, "OPEN ISSUES + PRs", number(repository.get("open_issues_count")), "#B69AFF", "GitHub combined counter"),
        metric_card(994, "RESEARCH CLAIMS", claims, "#FFAD82", claim_state),
    ]

    history = ci_runs[:8]
    bars = []
    start_x = 1010
    for index in range(8):
        x = start_x + index * 36
        if index < len(history):
            _, tone, _ = run_state(history[index])
            color = COLORS[tone]
            label = str(history[index].get("conclusion") or history[index].get("status") or "unknown")
        else:
            color, label = "#263653", "no run"
        bars.append(
            f'<rect x="{x}" y="403" width="22" height="28" rx="5" fill="{color}" opacity=".95">'
            f'<title>{safe_text(label, 40)}</title></rect>'
        )

    source_short = snapshot_commit[:12] if snapshot_commit != "unavailable" else "unavailable"
    parts = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="470" viewBox="0 0 1440 470" role="img" aria-labelledby="title desc">',
        '<title id="title">Collatz Lab live repository dashboard</title>',
        '<desc id="desc">Repository activity, latest continuous integration and website deployment states, research snapshot count, and recent CI history.</desc>',
        '<defs><linearGradient id="bg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#09172B"/><stop offset=".55" stop-color="#111A37"/><stop offset="1" stop-color="#101126"/></linearGradient><linearGradient id="line" x1="0" y1="0" x2="1" y2="0"><stop offset="0" stop-color="#00D9C8"/><stop offset=".5" stop-color="#6FB8FF"/><stop offset="1" stop-color="#B69AFF"/></linearGradient><pattern id="grid" width="32" height="32" patternUnits="userSpaceOnUse"><path d="M32 0H0V32" fill="none" stroke="#9FB7E8" stroke-opacity=".045"/></pattern></defs>',
        '<rect width="1440" height="470" rx="26" fill="url(#bg)"/><rect width="1440" height="470" rx="26" fill="url(#grid)"/>',
        '<path d="M64 104H1376" stroke="url(#line)" stroke-width="2" opacity=".7"/>',
        svg_text(64, 58, "COLLATZ LAB  /  LIVE COMMAND CENTER", size=15, color="#A7C8F3", weight=700, family="monospace", letter_spacing="2"),
        svg_text(1376, 58, "OPERATIONAL TELEMETRY", size=10, color="#8EA4C5", weight=600, family="monospace", anchor="end", letter_spacing="1.5"),
        *cards,
        status_panel(64, 292, "LATEST CONTINUOUS INTEGRATION", ci_latest),
        status_panel(510, 292, "LATEST WEBSITE DEPLOYMENT", pages_latest),
        '<g><rect x="956" y="292" width="420" height="94" rx="16" fill="#101D35" stroke="#293C5D"/>',
        svg_text(980, 326, "RECENT CI RUNS", size=11, color="#93A9C9", weight=700, family="monospace", letter_spacing="1.2"),
        *bars,
        svg_text(980, 366, f"{len(history)} latest matching runs · newest first", size=10, color="#91A4C2"),
        '</g>',
        svg_text(64, 435, f"LAST PUSH  {pushed_label}", size=10, color="#91A4C2", family="monospace"),
        svg_text(520, 435, f"GENERATED  {generated_at}", size=10, color="#91A4C2", family="monospace"),
        svg_text(1376, 435, f"SOURCE  {source_short}", size=10, color="#91A4C2", family="monospace", anchor="end"),
        svg_text(64, 456, f"{repo_name}  ·  Operational data only — not mathematical evidence", size=9, color="#7186A8", family="monospace"),
        "</svg>",
    ]
    return "\n".join(parts)


def main() -> int:
    repository_name = os.environ.get("GITHUB_REPOSITORY", DEFAULT_REPOSITORY)
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository_name):
        print("Invalid GITHUB_REPOSITORY; refusing to build dashboard.", file=sys.stderr)
        return 2

    token = os.environ.get("GITHUB_TOKEN", "")
    metrics_path = ROOT / "website/data/metrics.json"
    try:
        metrics = json.loads(metrics_path.read_text(encoding="utf-8"))
        if metrics.get("schema_version") != "1.0.0" or metrics.get("snapshot_kind") != "generated_read_only_metrics":
            raise ValueError("Unsupported website metrics snapshot")
    except (OSError, json.JSONDecodeError, ValueError) as error:
        print(f"Unable to read validated metrics snapshot: {error}", file=sys.stderr)
        return 2

    repository: dict[str, Any] = {}
    ci_payload: dict[str, Any] = {}
    pages_payload: dict[str, Any] = {}
    api_errors = []
    try:
        repository = fetch_json(f"/repos/{repository_name}", token)
    except (HTTPError, URLError, TimeoutError, ValueError, OSError) as error:
        api_errors.append(f"repository API unavailable: {type(error).__name__}")
    try:
        ci_payload = fetch_json(f"/repos/{repository_name}/actions/workflows/ci.yml/runs?per_page=8", token)
    except (HTTPError, URLError, TimeoutError, ValueError, OSError) as error:
        api_errors.append(f"CI API unavailable: {type(error).__name__}")
    try:
        pages_payload = fetch_json(f"/repos/{repository_name}/actions/workflows/pages.yml/runs?per_page=1", token)
    except (HTTPError, URLError, TimeoutError, ValueError, OSError) as error:
        api_errors.append(f"Pages API unavailable: {type(error).__name__}")

    if api_errors:
        print("; ".join(api_errors), file=sys.stderr)
    ci_runs = ci_payload.get("workflow_runs", [])
    pages_runs = pages_payload.get("workflow_runs", [])
    runs_payload = {"workflow_runs": [
        *(ci_runs if isinstance(ci_runs, list) else []),
        *(pages_runs if isinstance(pages_runs, list) else []),
    ]}
    output = ROOT / "website/readme-dashboard.svg"
    output.write_text(
        build_svg(repository, runs_payload, metrics, datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC"), repository_name),
        encoding="utf-8",
    )
    print(f"Wrote {output.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
