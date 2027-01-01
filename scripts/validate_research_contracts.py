"""Validate versioned research records against Draft 2020-12 JSON Schemas.

This validates record shape and provenance fields. It does not execute Lean,
verify referenced commits, or establish mathematical truth.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from jsonschema import Draft202012Validator, FormatChecker

ROOT = Path(__file__).resolve().parents[1]
CONTRACTS = ROOT / "research" / "contracts"


def load_schemas() -> dict[str, dict[str, Any]]:
    schemas: dict[str, dict[str, Any]] = {}
    for path in sorted(CONTRACTS.glob("*.schema.json")):
        schema = json.loads(path.read_text(encoding="utf-8"))
        Draft202012Validator.check_schema(schema)
        schemas[path.name] = schema
    if not schemas:
        raise ValueError(f"No JSON Schemas found in {CONTRACTS}")
    return schemas


def validate_record(schema: dict[str, Any], record: dict[str, Any]) -> list[str]:
    validator = Draft202012Validator(schema, format_checker=FormatChecker())
    errors = sorted(validator.iter_errors(record), key=lambda error: list(error.absolute_path))
    return [
        f"{'.'.join(str(part) for part in error.absolute_path) or '<root>'}: {error.message}"
        for error in errors
    ]


def representative_records() -> dict[str, dict[str, Any]]:
    """Small, synthetic, non-claim-bearing examples for every contract."""
    return {
        "checkpoint-manifest.schema.json": {
            "schema_version": "1.0.0",
            "checkpoint_id": "example-checkpoint",
            "run_id": "example-run",
            "format_version": 1,
            "next_position": 0,
            "state": {},
            "created_at": "2027-01-01T00:00:00Z",
            "integrity": {"algorithm": "sha256", "digest": "0" * 64},
        },
        "evidence-record.schema.json": {
            "schema_version": "1.0.0",
            "evidence_id": "example-evidence",
            "claim_id": "example-claim",
            "evidence_class": "heuristic",
            "source": {"kind": "file", "reference": "example.txt"},
            "description": "Synthetic example only.",
            "limitations": ["Not a proof."],
            "verification_status": "unverified",
        },
        "experiment-result.schema.json": {
            "schema_version": "1.0.0",
            "run_id": "example-run",
            "experiment_id": "example-experiment",
            "status": "completed",
            "summary": "Synthetic example only.",
            "bounds": {},
            "limitations": ["Not a proof."],
            "verification_status": "verified",
        },
        "proof-result.schema.json": {
            "schema_version": "1.0.0",
            "proof_id": "example-proof-record",
            "theorem": "Synthetic proposition",
            "status": "not_checked",
            "assumptions": [],
            "axioms": [],
            "source_files": ["Example.lean"],
            "toolchain": "not-run",
        },
        "research-task.schema.json": {
            "schema_version": "1.0.0",
            "task_id": "example-task",
            "goal": "Exercise the research-task contract.",
            "status": "proposed",
            "dependencies": [],
            "created_at": "2027-01-01T00:00:00Z",
        },
        "run-manifest.schema.json": {
            "schema_version": "1.0.0",
            "run_id": "example-run",
            "run_kind": "experiment",
            "code_revision": "abcdef1",
            "started_at": "2027-01-01T00:00:00Z",
            "parameters": {},
            "environment": {"platform": "CI"},
            "seed": 1,
            "artifacts": [],
        },
        "run-manifest-1.1.0.schema.json": {
            "schema_version": "1.1.0",
            "run_id": "123e4567-e89b-42d3-a456-426614174000",
            "run_kind": "experiment",
            "experiment_id": "synthetic-smoke",
            "code_revision": "a" * 40,
            "working_tree": {"clean": True},
            "command": {"argv": ["python3", "example.py"], "cwd": "."},
            "started_at": "2027-01-01T00:00:00Z",
            "finished_at": "2027-01-01T00:00:01Z",
            "execution_status": "completed",
            "exit_code": 0,
            "parameters": {"sample_size": 10},
            "seed": 7,
            "rng": {"algorithm": "PCG64", "version": "1"},
            "inputs": [{"path": "experiments/example.py", "role": "source", "sha256": "b" * 64, "size_bytes": 128}],
            "environment": {
                "platform": "linux",
                "architecture": "x86_64",
                "runtime": "Python 3.12",
                "toolchain": "CPython",
                "dependencies": {"numpy": "2.1.0"},
            },
            "outputs": [{"uri": "https://example.invalid/artifacts/result.json", "role": "result", "sha256": "c" * 64, "size_bytes": 256, "media_type": "application/json"}],
            "validation": [{"kind": "checksum", "status": "not_run"}],
            "evidence_class": "reproducible_computation",
            "limitations": ["Synthetic fixture; no experiment was executed."],
        },
    }


def validate_all() -> tuple[int, int]:
    schemas = load_schemas()
    examples = representative_records()
    if set(examples) != set(schemas):
        missing = sorted(set(schemas) - set(examples))
        extra = sorted(set(examples) - set(schemas))
        raise ValueError(f"Schema/example inventory mismatch; missing={missing}, extra={extra}")
    for name, record in examples.items():
        errors = validate_record(schemas[name], record)
        if errors:
            raise ValueError(f"Invalid representative record for {name}: {'; '.join(errors)}")
    return len(schemas), len(examples)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="validate schemas and representative records")
    args = parser.parse_args()
    if not args.check:
        parser.error("pass --check")
    schema_count, record_count = validate_all()
    print(f"PASS: {schema_count} Draft 2020-12 schemas and {record_count} representative records validated.")
    print("Scope: structural and provenance validation only; no mathematical proof is established.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
