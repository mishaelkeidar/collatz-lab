"""Regression checks for the versioned architecture JSON Schemas."""
import json
import unittest
from pathlib import Path

CONTRACTS = Path(__file__).resolve().parents[1] / "research" / "contracts"


class ArchitectureContractTests(unittest.TestCase):
    def test_contract_schemas_are_well_formed_and_closed(self):
        schemas = sorted(CONTRACTS.glob("*.schema.json"))
        self.assertEqual(len(schemas), 7)
        for path in schemas:
            with self.subTest(schema=path.name):
                schema = json.loads(path.read_text(encoding="utf-8"))
                self.assertEqual(schema.get("$schema"), "https://json-schema.org/draft/2020-12/schema")
                self.assertTrue(schema.get("$id", "").startswith("https://"))
                self.assertEqual(schema.get("type"), "object")
                self.assertIs(schema.get("additionalProperties"), False)
                self.assertTrue(schema.get("required"))
                self.assertIsInstance(schema.get("properties"), dict)

    def test_schema_versions_are_explicit(self):
        expected = {"run-manifest-1.1.0.schema.json": "1.1.0"}
        for path in CONTRACTS.glob("*.schema.json"):
            with self.subTest(schema=path.name):
                schema = json.loads(path.read_text(encoding="utf-8"))
                self.assertEqual(schema["properties"]["schema_version"]["const"], expected.get(path.name, "1.0.0"))

    def test_run_manifest_v1_is_preserved_as_a_compatibility_contract(self):
        schema = json.loads((CONTRACTS / "run-manifest.schema.json").read_text(encoding="utf-8"))
        self.assertEqual(schema["properties"]["schema_version"]["const"], "1.0.0")
        self.assertEqual(schema["required"], [
            "schema_version", "run_id", "run_kind", "code_revision",
            "started_at", "parameters", "environment"
        ])

    def test_proof_and_evidence_keep_epistemic_boundaries(self):
        proof = json.loads((CONTRACTS / "proof-result.schema.json").read_text(encoding="utf-8"))
        evidence = json.loads((CONTRACTS / "evidence-record.schema.json").read_text(encoding="utf-8"))
        self.assertTrue({"assumptions", "axioms"} <= set(proof["required"]))
        self.assertIn("limitations", evidence["required"])

    def test_experiment_status_cannot_claim_a_proof(self):
        experiment = json.loads((CONTRACTS / "experiment-result.schema.json").read_text(encoding="utf-8"))
        statuses = experiment["properties"]["status"]["enum"]
        self.assertNotIn("proved", statuses)
        self.assertIn("theorem or proof status", experiment["properties"]["status"]["description"])
        self.assertIn("does not mean", experiment["properties"]["verification_status"]["description"])

    def test_proved_result_requires_authoritative_formal_validation(self):
        proof = json.loads((CONTRACTS / "proof-result.schema.json").read_text(encoding="utf-8"))
        self.assertEqual(len(proof["allOf"]), 1)
        condition = proof["allOf"][0]
        self.assertEqual(condition["if"]["properties"]["status"]["const"], "proved")
        self.assertIn("formal_validation", condition["then"]["required"])
        validation = proof["properties"]["formal_validation"]
        self.assertTrue({"validator", "project_path", "command", "code_revision", "result"} <= set(validation["required"]))
        self.assertEqual(validation["properties"]["validator"]["const"], "Lean")
        self.assertEqual(validation["properties"]["project_path"]["const"], "collatz-lean")
        self.assertEqual(validation["properties"]["result"]["const"], "success")


if __name__ == "__main__":
    unittest.main()
