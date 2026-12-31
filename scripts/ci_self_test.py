#!/usr/bin/env python3
"""Fast, dependency-free self-tests for the repository's CI gate parsers."""

from __future__ import annotations

import importlib.util
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load test target: {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)
    print(f"[ci-self-test] PASS {message}")


def main() -> int:
    proof = load_module("check_proof_integrity", ROOT / "scripts/check_proof_integrity.py")
    perf = load_module("lean_perf_guard", ROOT / "scripts/lean_perf_guard.py")
    warnings = load_module("lean_warnings", ROOT / "scripts/lean_warnings.py")

    sample = (
        "theorem safe : True := by\n"
        "  /- sorry /- admit -/ -/\n"
        "  exact True.intro -- unsafe\n"
        '  let message := "axiom native_decide"\n'
        "  sorry\n"
    )
    stripped = proof.strip_comments_and_strings(sample)
    check(stripped.count("sorry") == 1, "proof scanner strips nested comments and strings")
    check("unsafe" not in stripped and "native_decide" not in stripped,
          "proof scanner ignores comment and string contents")
    check(stripped.count("\n") == sample.count("\n"),
          "proof scanner preserves source line numbers")

    perf_stripped = perf.strip_comments_and_strings(sample)
    check(perf_stripped.count("sorry") == 1,
          "performance scanner strips comments and strings")
    check(perf.max_literal_digits("10^41") == 42,
          "large exponent literal digit estimate")

    smoke_path = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            suffix=".lean",
            prefix=".ci-self-test-",
            dir=ROOT / "scripts",
            delete=False,
        ) as handle:
            handle.write(
                "theorem risky : Nat.Coprime 123456789012 123456789013 := by decide\n"
            )
            smoke_path = Path(handle.name)
        findings = perf.scan_file(smoke_path)
        check(
            any(f["severity"] == "HIGH" and
                f["kind"] == "decide-gcd-large-literals" for f in findings),
            "performance scanner detects high-risk decide/Coprime",
        )
    finally:
        if smoke_path is not None:
            smoke_path.unlink(missing_ok=True)

    duplicate_log = (
        "CollatzLean/Smoke.lean:12:3: warning: declaration uses 'sorry'\n"
        "CollatzLean/Smoke.lean:12:3: warning: declaration uses 'sorry'\n"
        "CollatzLean/Smoke.lean:20:1: warning: deprecated declaration\n"
    )
    parsed = warnings.parse_log(duplicate_log, "self-test")
    critical = [w for w in parsed if w["category"] == "sorry"]
    deprecated = [w for w in parsed if w["category"] == "deprecated"]
    check(len(parsed) == 2, "warning parser deduplicates exact repeats")
    check(len(critical) == 1 and critical[0]["severity"] == "critical"
          and critical[0]["occurrences"] == 2,
          "warning parser preserves critical classification and occurrence count")
    check(len(deprecated) == 1 and deprecated[0]["severity"] == "high",
          "warning parser classifies deprecated declarations as high severity")

    print("[ci-self-test] ALL TESTS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
