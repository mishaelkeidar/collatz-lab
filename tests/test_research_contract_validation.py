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
        self.assertEqual(validate_all(), (6, 6))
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
            "validator": "Lean",
            "project_path": "collatz-lean",
            "command": "lake env lean Example.lean",
            "code_revision": "abcdef1234567",
            "result": "success",
        }
        self.assertEqual(validate_record(schema, proof), [])

        for field, invalid_value in (
            ("validator", "Other"),
            ("project_path", "another-lake-root"),
            ("result", "failed"),
            ("code_revision", "not-a-revision"),
            ("command", ""),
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


if __name__ == "__main__":
    unittest.main()
