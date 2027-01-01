from __future__ import annotations

import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REGISTER = ROOT / "research" / "history" / "data-ownership-register.md"


class DataOwnershipRegisterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.register = REGISTER.read_text(encoding="utf-8")
        result = subprocess.run(
            ["git", "ls-files", "--", "data"],
            cwd=ROOT,
            check=True,
            capture_output=True,
            text=True,
        )
        cls.tracked_data_paths = sorted(
            line.strip() for line in result.stdout.splitlines() if line.strip()
        )

    def test_every_tracked_data_path_is_explicitly_accounted_for(self) -> None:
        self.assertTrue(self.tracked_data_paths, "expected tracked files under data/")
        for path in self.tracked_data_paths:
            with self.subTest(path=path):
                self.assertIn(f"`{path}`", self.register)

    def test_each_non_readme_artifact_has_an_ownership_row(self) -> None:
        rows = {
            line.split("|", 2)[1].strip()
            for line in self.register.splitlines()
            if line.startswith("| `data/")
        }
        for path in self.tracked_data_paths:
            if path.endswith("/README.md") or path == "data/README.md":
                continue
            with self.subTest(path=path):
                self.assertIn(f"`{path}`", rows)

    def test_register_preserves_proof_and_execution_separation(self) -> None:
        self.assertIn("does not by itself establish a mathematical proof", self.register)
        self.assertIn("not a Lean certificate", self.register)
        self.assertIn("schema validation alone does not run an experiment", self.register)

    def test_register_states_audited_revision_and_scope_limit(self) -> None:
        self.assertIn("2b300532689e71a25362e8e3077518897f84163a", self.register)
        self.assertIn("does not execute any producer", self.register)
        self.assertIn("external/untracked consumers", self.register)


if __name__ == "__main__":
    unittest.main()
