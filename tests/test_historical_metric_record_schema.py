"""Tests for the versioned historical metric record envelope."""
from __future__ import annotations

import json
import unittest
from pathlib import Path

from jsonschema import Draft202012Validator, FormatChecker

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = json.loads((ROOT / "schemas/historical-metric-record.schema.json").read_text(encoding="utf-8"))


def valid_record() -> dict:
    return {
        "schema_version": "1.0.0",
        "record_id": "lean-performance:12345:1:target-A",
        "source": "lean_performance",
        "observed_at": "2027-01-02T10:15:30Z",
        "repository": "mishaelkeidar/collatz-lab",
        "commit_sha": "a" * 40,
        "run": {
            "run_id": "12345",
            "attempt": 1,
            "workflow": "CI",
            "event": "push",
            "job_id": 123,
            "job_name": "Lean build and theorem validation",
        },
        "status": "success",
        "comparability": {
            "key": "lean-performance:linux-x64:lean-v4.37:cache-hit",
            "dimensions": {
                "target": "CollatzLean.Core",
                "platform": "linux-x64",
                "lean_version": "4.37.0",
                "cache_state": "hit",
            },
        },
        "environment": {
            "platform": "linux-x64",
            "runner": "ubuntu-24.04",
            "lean_version": "4.37.0",
            "cache_state": "hit",
        },
        "payload": {"target": "CollatzLean.Core", "seconds": 12.4},
        "artifacts": [],
    }


class HistoricalMetricRecordSchemaTests(unittest.TestCase):
    def setUp(self) -> None:
        self.validator = Draft202012Validator(SCHEMA, format_checker=FormatChecker())

    def assert_invalid(self, record: dict) -> None:
        self.assertTrue(list(self.validator.iter_errors(record)))

    def test_valid_record_is_accepted(self) -> None:
        self.assertEqual(list(self.validator.iter_errors(valid_record())), [])

    def test_missing_run_identity_is_rejected(self) -> None:
        record = valid_record()
        del record["run"]["run_id"]
        self.assert_invalid(record)

    def test_short_commit_sha_is_rejected(self) -> None:
        record = valid_record()
        record["commit_sha"] = "abc123"
        self.assert_invalid(record)

    def test_invalid_timestamp_is_rejected(self) -> None:
        record = valid_record()
        record["observed_at"] = "yesterday"
        self.assert_invalid(record)

    def test_unknown_status_is_rejected(self) -> None:
        record = valid_record()
        record["status"] = "green"
        self.assert_invalid(record)

    def test_non_comparable_record_requires_reason(self) -> None:
        record = valid_record()
        record["comparability"]["key"] = None
        self.assert_invalid(record)

    def test_non_comparable_record_with_reason_is_accepted(self) -> None:
        record = valid_record()
        record["comparability"]["key"] = None
        record["comparability"]["reason_not_comparable"] = "Toolchain version unavailable"
        self.assertEqual(list(self.validator.iter_errors(record)), [])


    def test_artifact_location_rejects_absolute_and_traversal_paths(self) -> None:
        for location in ("/etc/passwd", "../secrets.txt", "reports/../../secret.txt", "http://example.com/report.json", "https://"):
            with self.subTest(location=location):
                record = valid_record()
                record["artifacts"] = [{"name": "report", "kind": "json", "location": location}]
                self.assert_invalid(record)

    def test_artifact_location_accepts_relative_path_and_https(self) -> None:
        for location in ("reports/run.json", "https://example.com/reports/run.json"):
            with self.subTest(location=location):
                record = valid_record()
                record["artifacts"] = [{"name": "report", "kind": "json", "location": location}]
                self.assertEqual(list(self.validator.iter_errors(record)), [])

    def test_artifact_digest_must_be_sha256(self) -> None:
        record = valid_record()
        record["artifacts"] = [{"name": "report", "kind": "json", "location": "reports/run.json", "sha256": "bad"}]
        self.assert_invalid(record)

    def test_unknown_envelope_fields_are_rejected(self) -> None:
        record = valid_record()
        record["extra"] = "not part of v1"
        self.assert_invalid(record)


if __name__ == "__main__":
    unittest.main()
