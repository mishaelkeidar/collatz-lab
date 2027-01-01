"""Synthetic-only tests for RunManifest writer and verifier."""
from __future__ import annotations

import copy
import json
import tempfile
import unittest
import uuid
from pathlib import Path

from scripts.run_manifest import (
    ManifestError,
    artifact_reference,
    external_artifact_reference,
    verify_manifest,
    write_manifest,
)
from scripts.validate_research_contracts import representative_records


class RunManifestIOTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        (self.root / "research" / "contracts").mkdir(parents=True)
        self.schema_path = Path(__file__).resolve().parents[1] / "research/contracts/run-manifest-1.1.0.schema.json"
        (self.root / "synthetic.txt").write_text("synthetic payload\n", encoding="utf-8")
        self.manifest = copy.deepcopy(representative_records()["run-manifest-1.1.0.schema.json"])
        self.manifest["run_id"] = str(uuid.uuid4())
        self.manifest["inputs"] = [artifact_reference("synthetic.txt", root=self.root, role="fixture")]
        self.manifest["outputs"] = [artifact_reference("synthetic.txt", root=self.root, role="fixture-output")]

    def tearDown(self) -> None:
        self.temp.cleanup()

    def test_writer_creates_canonical_run_path_and_verifier_recomputes_digest(self) -> None:
        path = write_manifest(self.manifest, root=self.root, schema_path=self.schema_path)
        expected = self.root / "data/runs" / self.manifest["run_id"] / "manifest.json"
        self.assertEqual(path.resolve(), expected.resolve())
        result = verify_manifest(path, root=self.root, schema_path=self.schema_path)
        self.assertTrue(result["valid"], result)
        self.assertEqual([item["status"] for item in result["artifact_checks"]], ["passed", "passed", "passed"])

    def test_verifier_detects_modified_artifact_bytes(self) -> None:
        path = write_manifest(self.manifest, root=self.root, schema_path=self.schema_path)
        (self.root / "synthetic.txt").write_text("changed payload\n", encoding="utf-8")
        result = verify_manifest(path, root=self.root, schema_path=self.schema_path)
        self.assertFalse(result["valid"])
        self.assertTrue(any(item["status"] == "failed" for item in result["artifact_checks"]))

    def test_writer_refuses_to_overwrite_existing_run_id(self) -> None:
        write_manifest(self.manifest, root=self.root, schema_path=self.schema_path)
        with self.assertRaises(ManifestError):
            write_manifest(self.manifest, root=self.root, schema_path=self.schema_path)

    def test_writer_rejects_invalid_schema_before_creating_manifest(self) -> None:
        invalid = copy.deepcopy(self.manifest)
        invalid["execution_status"] = "proved"
        with self.assertRaises(ManifestError):
            write_manifest(invalid, root=self.root, schema_path=self.schema_path)
        self.assertFalse((self.root / "data/runs").exists())

    def test_local_artifact_builder_rejects_files_outside_repository(self) -> None:
        outside = Path(self.temp.name).parent / "outside-run-manifest-fixture.txt"
        outside.write_text("outside", encoding="utf-8")
        try:
            with self.assertRaises(ManifestError):
                artifact_reference(outside, root=self.root, role="invalid")
        finally:
            outside.unlink(missing_ok=True)

    def test_local_artifact_builder_hashes_actual_bytes(self) -> None:
        ref = artifact_reference("synthetic.txt", root=self.root, role="fixture")
        self.assertEqual(ref["size_bytes"], len((self.root / "synthetic.txt").read_bytes()))
        self.assertEqual(len(ref["sha256"]), 64)

    def test_external_reference_is_explicit_and_not_fetched(self) -> None:
        ref = external_artifact_reference(
            "https://example.invalid/data.bin", sha256="a" * 64,
            size_bytes=5, role="external-fixture",
        )
        self.manifest["inputs"] = [ref]
        path = write_manifest(self.manifest, root=self.root, schema_path=self.schema_path)
        result = verify_manifest(path, root=self.root, schema_path=self.schema_path)
        self.assertTrue(result["valid"])
        self.assertEqual(result["artifact_checks"][1]["status"], "not_checked_external")

    def test_manifest_must_be_inside_repository_root(self) -> None:
        outside = Path(self.temp.name).parent / "outside-manifest.json"
        outside.write_text(json.dumps(self.manifest), encoding="utf-8")
        try:
            with self.assertRaises(ManifestError):
                verify_manifest(outside, root=self.root, schema_path=self.schema_path)
        finally:
            outside.unlink(missing_ok=True)

    def test_writer_rejects_unsafe_working_directory_even_if_schema_pattern_allows_backslash(self) -> None:
        invalid = copy.deepcopy(self.manifest)
        invalid["command"]["cwd"] = r"..\\outside"
        with self.assertRaises(ManifestError):
            write_manifest(invalid, root=self.root, schema_path=self.schema_path)

    def test_verifier_requires_canonical_run_directory(self) -> None:
        misplaced = self.root / "misplaced.json"
        misplaced.write_text(json.dumps(self.manifest), encoding="utf-8")
        result = verify_manifest(misplaced, root=self.root, schema_path=self.schema_path)
        self.assertFalse(result["valid"])
        self.assertTrue(any("data/runs/<run_id>" in error for error in result["schema_errors"]))


if __name__ == "__main__":
    unittest.main()
