"""Regression checks for the versioned architecture JSON Schemas."""
import json
import unittest
from pathlib import Path

CONTRACTS = Path(__file__).resolve().parents[1] / "research" / "contracts"


class ArchitectureContractTests(unittest.TestCase):
    def test_contract_schemas_are_well_formed_and_closed(self):
        schemas = sorted(CONTRACTS.glob("*.schema.json"))
        self.assertEqual(len(schemas), 6)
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
        for path in CONTRACTS.glob("*.schema.json"):
            with self.subTest(schema=path.name):
                schema = json.loads(path.read_text(encoding="utf-8"))
                self.assertEqual(schema["properties"]["schema_version"]["const"], "1.0.0")

    def test_proof_and_evidence_keep_epistemic_boundaries(self):
        proof = json.loads((CONTRACTS / "proof-result.schema.json").read_text(encoding="utf-8"))
        evidence = json.loads((CONTRACTS / "evidence-record.schema.json").read_text(encoding="utf-8"))
        self.assertTrue({"assumptions", "axioms"} <= set(proof["required"]))
        self.assertIn("limitations", evidence["required"])


if __name__ == "__main__":
    unittest.main()
