#!/usr/bin/env python3
"""Classify changed paths so CI can skip unrelated expensive validation safely.

The policy is intentionally fail-closed: unknown events, missing base refs,
or diff errors request the complete Python + Lean validation matrix.
"""
from __future__ import annotations

import argparse
import os
import subprocess
from pathlib import PurePosixPath


def classify(paths: list[str]) -> dict[str, bool]:
    normalized = []
    for item in paths:
        item = item.replace("\\", "/")
        if item.startswith("./"):
            item = item[2:]
        normalized.append(item)
    python = False
    lean = False
    full = False

    for raw in normalized:
        path = PurePosixPath(raw)
        parts = path.parts
        name = path.name

        # CI policy, proof-gate logic, and build-control code are themselves
        # trusted infrastructure: any edit gets the complete validation.
        if raw.startswith(".github/") or raw.startswith("scripts/"):
            full = True
        if raw in {
            ".python-version", "requirements.txt", "requirements.in",
            "requirements.lock", "requirements-dev.txt",
            "collatz-lean/lean-toolchain", "collatz-lean/lakefile.toml",
            "collatz-lean/lake-manifest.json", "lakefile.toml",
            "lake-manifest.json", "lean-toolchain",
            "data/lean_perf_baseline.json",
            "data/lean_warnings_history.json",
            "reports/warnings_baseline.json",
        }:
            full = True

        if raw.startswith(("collatz-lean/", "lean/")) or (
            raw.endswith(".lean") and raw.startswith("reports/")
        ):
            full = True

        if raw.startswith(("src/", "tests/")) or raw == "data/search_checkpoint.txt":
            python = True

        # Dependency and Python runtime changes require the full matrix.
        if name.startswith("requirements") or raw == ".python-version":
            full = True

        # Only explicitly documentation/presentation-only paths may avoid
        # both expensive lanes. Any unclassified path fails closed.
        safe_non_code = (raw.startswith(("website/", "docs/", "assets/"))
                         or raw.endswith(".md"))
        if not safe_non_code and not (
            raw.startswith(("src/", "tests/", "collatz-lean/", "lean/",
                            "reports/", "data/", "scripts/", ".github/"))
            or raw in {".python-version", "requirements.txt", "requirements.in",
                       "requirements.lock", "requirements-dev.txt",
                       "lakefile.toml", "lake-manifest.json", "lean-toolchain"}
        ):
            full = True

    if full:
        python = True
        lean = True
    return {"python": python, "lean": lean}


def changed_paths(base: str, head: str) -> list[str]:
    result = subprocess.run(
        ["git", "diff", "--name-only", "--diff-filter=ACDMRTUXB",
         f"{base}...{head}"],
        check=True, capture_output=True, text=True,
    )
    return [line for line in result.stdout.splitlines() if line]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True)
    parser.add_argument("--head", required=True)
    args = parser.parse_args()

    # An absent/zero base (new branch, force push, unavailable PR metadata)
    # must never result in expensive gates being skipped.
    if not args.base or set(args.base) == {"0"}:
        result = {"python": True, "lean": True}
        paths = ["<missing-base: fail-closed>"]
    else:
        try:
            paths = changed_paths(args.base, args.head)
            result = classify(paths)
        except (subprocess.CalledProcessError, OSError):
            result = {"python": True, "lean": True}
            paths = ["<diff-error: fail-closed>"]

    print("Changed paths:")
    for path in paths:
        print(f"  {path}")
    print(f"Validation scope: python={result['python']} lean={result['lean']}")

    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        with open(output, "a", encoding="utf-8") as stream:
            stream.write(f"run_python={str(result['python']).lower()}\\n")
            stream.write(f"run_lean={str(result['lean']).lower()}\\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
