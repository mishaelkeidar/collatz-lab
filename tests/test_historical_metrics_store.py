"""Regression tests for append-only historical metric storage."""
from __future__ import annotations

import copy
import json
import tempfile
import unittest
from pathlib import Path

from scripts.historical_metrics_store import (
    HistoricalMetricRecord,
    HistoricalMetricStoreError,
    RecordConflictError,
    append_record,
    iter_records,
    read_record,
)

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = ROOT / "schemas" / "historical-metric-record.schema.json"


def valid_record(record_id: str = "ci:100:1:workflow") -> dict:
    return {
        "schema_version": "1.0.0",
        "record_id": record_id,
        "source": "ci",
        "observed_at": "2027-01-02T10:15:30Z",
        "repository": "mishaelkeidar/collatz-lab",
        "commit_sha": "a" * 40,
        "run": {
            "run_id": "100",
            "attempt": 1,
            "workflow": "CI",
            "event": "push",
        },
        "status": "success",
        "comparability": {
            "key": "ci:workflow:CI",
            "dimensions": {"workflow": "CI", "event": "push"},
        },
        "environment": {"platform": "linux-x64", "runner": "ubuntu-24.04"},
        "payload": {"conclusion": "success"},
        "artifacts": [],
    }


class HistoricalMetricStoreTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.store_root = Path(self.temporary.name) / "records"

    def test_record_is_a_detached_immutable_snapshot(self) -> None:
        source = valid_record()
        record = HistoricalMetricRecord.from_mapping(source, schema_path=SCHEMA)
        source["payload"]["conclusion"] = "failure"
        returned = record.to_mapping()
        returned["payload"]["conclusion"] = "cancelled"
        self.assertEqual(record.to_mapping()["payload"]["conclusion"], "success")

    def test_append_creates_a_valid_record(self) -> None:
        result = append_record(valid_record(), store_root=self.store_root, schema_path=SCHEMA)
        self.assertTrue(result.created)
        self.assertEqual(result.disposition, "created")
        self.assertEqual(result.path.relative_to(self.store_root).as_posix(), "ci/ci%3A100%3A1%3Aworkflow.json")
        loaded = read_record(
            "ci:100:1:workflow", "ci", store_root=self.store_root, schema_path=SCHEMA
        )
        self.assertEqual(loaded.to_mapping(), valid_record())

    def test_identical_retry_is_idempotent(self) -> None:
        first = append_record(valid_record(), store_root=self.store_root, schema_path=SCHEMA)
        second = append_record(valid_record(), store_root=self.store_root, schema_path=SCHEMA)
        self.assertTrue(first.created)
        self.assertFalse(second.created)
        self.assertEqual(second.disposition, "duplicate")
        self.assertEqual(first.path, second.path)

    def test_conflicting_retry_never_overwrites_existing_record(self) -> None:
        original = valid_record()
        append_record(original, store_root=self.store_root, schema_path=SCHEMA)
        changed = copy.deepcopy(original)
        changed["payload"]["conclusion"] = "failure"
        with self.assertRaises(RecordConflictError):
            append_record(changed, store_root=self.store_root, schema_path=SCHEMA)
        loaded = read_record(
            original["record_id"], "ci", store_root=self.store_root, schema_path=SCHEMA
        )
        self.assertEqual(loaded.to_mapping()["payload"]["conclusion"], "success")

    def test_same_record_id_is_namespaced_by_source(self) -> None:
        ci = valid_record("shared-id")
        lighthouse = copy.deepcopy(ci)
        lighthouse["source"] = "lighthouse"
        lighthouse["payload"] = {"performance_score": 1.0}
        lighthouse["comparability"] = {
            "key": "lh:mobile:home",
            "dimensions": {"device": "mobile", "page": "home"},
        }
        first = append_record(ci, store_root=self.store_root, schema_path=SCHEMA)
        second = append_record(lighthouse, store_root=self.store_root, schema_path=SCHEMA)
        self.assertNotEqual(first.path, second.path)
        self.assertEqual(len(list(iter_records(store_root=self.store_root, schema_path=SCHEMA))), 2)

    def test_invalid_record_is_rejected_before_writing(self) -> None:
        record = valid_record()
        del record["run"]["run_id"]
        with self.assertRaises(HistoricalMetricStoreError):
            append_record(record, store_root=self.store_root, schema_path=SCHEMA)
        self.assertFalse(self.store_root.exists())

    def test_unsafe_record_identifier_is_rejected(self) -> None:
        record = valid_record("../escape")
        with self.assertRaises(HistoricalMetricStoreError):
            append_record(record, store_root=self.store_root, schema_path=SCHEMA)

    def test_reader_rejects_tampered_or_malformed_json(self) -> None:
        result = append_record(valid_record(), store_root=self.store_root, schema_path=SCHEMA)
        result.path.write_text('{"duplicate":1,"duplicate":2}', encoding="utf-8")
        with self.assertRaises(HistoricalMetricStoreError):
            read_record("ci:100:1:workflow", "ci", store_root=self.store_root, schema_path=SCHEMA)

    def test_iteration_is_deterministic_and_source_filterable(self) -> None:
        append_record(valid_record("ci:z"), store_root=self.store_root, schema_path=SCHEMA)
        append_record(valid_record("ci:a"), store_root=self.store_root, schema_path=SCHEMA)
        records = list(iter_records(source="ci", store_root=self.store_root, schema_path=SCHEMA))
        self.assertEqual([record.record_id for record in records], ["ci:a", "ci:z"])
        self.assertEqual(list(iter_records(source="lighthouse", store_root=self.store_root, schema_path=SCHEMA)), [])

    def test_existing_symlink_record_is_rejected(self) -> None:
        append_record(valid_record(), store_root=self.store_root, schema_path=SCHEMA)
        path = self.store_root / "ci" / "ci:100:1:workflow.json"
        external = Path(self.temporary.name) / "outside.json"
        external.write_text(json.dumps(valid_record()), encoding="utf-8")
        path.unlink()
        try:
            path.symlink_to(external)
        except (OSError, NotImplementedError):
            self.skipTest("symlinks are unavailable on this runner")
        with self.assertRaises(HistoricalMetricStoreError):
            read_record("ci:100:1:workflow", "ci", store_root=self.store_root, schema_path=SCHEMA)


if __name__ == "__main__":
    unittest.main()
