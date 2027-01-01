"""Executable positive and negative tests for research JSON Schema contracts."""
from __future__ import annotations

import copy
import unittest

from jsonschema import Draft202012Validator

from scripts.validate_research_contracts import (
    load_schemas,
    representative_records,
    validate_all,
    validate_record,
)


class ResearchContractValidationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schemas = load_schemas()
        cls.records = representative_records()

    def test_all_schemas_and_representative_records_validate(self) -> None:
        self.assertEqual(validate_all(), (7, 7))
        for name, schema in self.schemas.items():
            with self.subTest(schema=name):
                Draft202012Validator.check_schema(schema)
                self.assertEqual(validate_record(schema, self.records[name]), [])

    def test_experiment_execution_and_artifact_verification_are_not_proof(self) -> None:
        schema = self.schemas["experiment-result.schema.json"]
        verified_artifact = copy.deepcopy(self.records["experiment-result.schema.json"])
        verified_artifact["verification_status"] = "verified"
        self.assertEqual(validate_record(schema, verified_artifact), [])
        false_proof = copy.deepcopy(verified_artifact)
        false_proof["status"] = "proved"
        self.assertTrue(validate_record(schema, false_proof))

    def test_proved_requires_complete_authoritative_formal_validation(self) -> None:
        schema = self.schemas["proof-result.schema.json"]
        proof = copy.deepcopy(self.records["proof-result.schema.json"])
        proof["status"] = "proved"
        self.assertTrue(validate_record(schema, proof))
        proof["formal_validation"] = {
            "validator": "Lean", "project_path": "collatz-lean",
            "command": "lake env lean Example.lean",
            "code_revision": "abcdef1234567", "result": "success",
        }
        self.assertEqual(validate_record(schema, proof), [])
        for field, invalid_value in (
            ("validator", "Other"), ("project_path", "another-lake-root"),
            ("result", "failed"), ("code_revision", "not-a-revision"), ("command", ""),
        ):
            with self.subTest(field=field):
                invalid = copy.deepcopy(proof)
                invalid["formal_validation"][field] = invalid_value
                self.assertTrue(validate_record(schema, invalid))

    def test_non_proved_status_does_not_require_formal_validation(self) -> None:
        schema = self.schemas["proof-result.schema.json"]
        proof = copy.deepcopy(self.records["proof-result.schema.json"])
        for status in ("conditional", "incomplete", "failed", "not_checked"):
            with self.subTest(status=status):
                proof["status"] = status
                self.assertEqual(validate_record(schema, proof), [])

    def test_evidence_requires_explicit_limitations(self) -> None:
        schema = self.schemas["evidence-record.schema.json"]
        evidence = copy.deepcopy(self.records["evidence-record.schema.json"])
        evidence.pop("limitations")
        self.assertTrue(validate_record(schema, evidence))

    def test_run_and_checkpoint_timestamps_are_format_checked(self) -> None:
        run_schema = self.schemas["run-manifest.schema.json"]
        run = copy.deepcopy(self.records["run-manifest.schema.json"])
        run["started_at"] = "2027-13-40T99:99:99Z"
        self.assertTrue(validate_record(run_schema, run))
        checkpoint_schema = self.schemas["checkpoint-manifest.schema.json"]
        checkpoint = copy.deepcopy(self.records["checkpoint-manifest.schema.json"])
        checkpoint["created_at"] = "2027-13-40T99:99:99Z"
        self.assertTrue(validate_record(checkpoint_schema, checkpoint))

    def test_run_manifest_v1_1_requires_full_provenance_envelope(self) -> None:
        schema = self.schemas["run-manifest-1.1.0.schema.json"]
        run = copy.deepcopy(self.records["run-manifest-1.1.0.schema.json"])
        self.assertEqual(validate_record(schema, run), [])
        for field in ("experiment_id", "working_tree", "command", "inputs", "outputs", "environment"):
            with self.subTest(missing=field):
                invalid = copy.deepcopy(run)
                invalid.pop(field)
                self.assertTrue(validate_record(schema, invalid))

    def test_run_manifest_v1_1_enforces_identity_and_source_integrity(self) -> None:
        schema = self.schemas["run-manifest-1.1.0.schema.json"]
        run = copy.deepcopy(self.records["run-manifest-1.1.0.schema.json"])
        for field, value in (("run_id", "not-a-uuid"), ("run_id", "123e4567-e89b-12d3-a456-426614174000"), ("code_revision", "abcdef1")):
            with self.subTest(field=field):
                invalid = copy.deepcopy(run)
                invalid[field] = value
                self.assertTrue(validate_record(schema, invalid))
        dirty_without_diff = copy.deepcopy(run)
        dirty_without_diff["working_tree"] = {"clean": False}
        self.assertTrue(validate_record(schema, dirty_without_diff))
        dirty_with_diff = copy.deepcopy(run)
        dirty_with_diff["working_tree"] = {"clean": False, "diff_sha256": "d" * 64}
        self.assertEqual(validate_record(schema, dirty_with_diff), [])

    def test_run_manifest_v1_1_rejects_unsafe_paths_and_ambiguous_artifact_refs(self) -> None:
        schema = self.schemas["run-manifest-1.1.0.schema.json"]
        run = copy.deepcopy(self.records["run-manifest-1.1.0.schema.json"])
        run["command"]["cwd"] = "../outside"
        self.assertTrue(validate_record(schema, run))
        for artifact in (
            {"path": "../outside", "role": "input", "sha256": "a" * 64, "size_bytes": 1},
            {"path": "in-repo.dat", "uri": "https://example.invalid/in-repo.dat",
             "role": "ambiguous", "sha256": "a" * 64, "size_bytes": 1},
        ):
            invalid = copy.deepcopy(run)
            invalid["inputs"] = [artifact]
            self.assertTrue(validate_record(schema, invalid))

    def test_completed_run_requires_finish_time_and_exit_code(self) -> None:
        schema = self.schemas["run-manifest-1.1.0.schema.json"]
        run = copy.deepcopy(self.records["run-manifest-1.1.0.schema.json"])
        run.pop("finished_at")
        self.assertTrue(validate_record(schema, run))
        run = copy.deepcopy(self.records["run-manifest-1.1.0.schema.json"])
        run.pop("exit_code")
        self.assertTrue(validate_record(schema, run))

    def test_run_manifest_v1_1_keeps_execution_and_validation_separate(self) -> None:
        schema = self.schemas["run-manifest-1.1.0.schema.json"]
        run = copy.deepcopy(self.records["run-manifest-1.1.0.schema.json"])
        run["execution_status"] = "failed"
        run["finished_at"] = "2027-01-01T00:00:01Z"
        run["exit_code"] = 1
        run["validation"] = [{"kind": "formal", "status": "not_run"}]
        self.assertEqual(validate_record(schema, run), [])
        run["validation"] = [{
            "kind": "formal", "status": "passed", "tool": "Lean",
            "project_path": "collatz-lean", "code_revision": "a" * 40,
            "command": "lake env lean Example.lean",
        }]
        self.assertEqual(validate_record(schema, run), [])
        invalid_formal = copy.deepcopy(run)
        invalid_formal["validation"][0]["project_path"] = "other-lake-root"
        self.assertTrue(validate_record(schema, invalid_formal))


if __name__ == "__main__":
    unittest.main()
