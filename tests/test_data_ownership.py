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

    def test_focused_cross_reference_audit_covers_outputs_and_certificate(self) -> None:
        self.assertIn("## A2 focused cross-reference audit", self.register)
        for artifact in (
            "data/cegis_potential_results.json",
            "data/trackB_2026-12-29_2000_results.json",
            "data/trackB_memory_2026-12-29_results.json",
            "data/trackC_bitlaw_2026-12-29_results.json",
            "data/kq93_t1_certificate_2026-12-30_night.json",
        ):
            with self.subTest(artifact=artifact):
                self.assertIn(f"`{artifact}`", self.register)
        self.assertIn("no executable reader", self.register)
        self.assertIn("no Lean certificate", self.register)

    def test_shared_cache_runtime_contract_lists_all_participants(self) -> None:
        for path in (
            "experiments/track-b/trackB_2026-12-29_midday.py",
            "experiments/track-b/trackB_2026-12-29_midday2.py",
            "experiments/track-b/trackB_2026-12-29_extra11.py",
            "experiments/track-b/trackB_2026-12-29_1400.py",
        ):
            with self.subTest(path=path):
                self.assertIn(f"`{path}`", self.register)
        self.assertIn("four-script runtime contract", self.register)
        self.assertIn("ignored/untracked", self.register)

    def test_historical_captures_are_not_given_guessed_regeneration_commands(self) -> None:
        self.assertIn("historical captures", self.register)
        self.assertIn("provenance remains unresolved", self.register)
        self.assertIn("Do not add a guessed regeneration command", self.register)


    def test_targeted_history_audit_distinguishes_introduction_from_execution(self) -> None:
        self.assertIn("## A3 targeted Git-history and dynamic-reference audit", self.register)
        self.assertIn("3228305223b334c72bf41738c71b0b6d6a2a6301", self.register)
        self.assertIn("3e284eab004484a8cf3ec64629fe2c912767268f", self.register)
        self.assertIn("generation provenance", self.register)
        self.assertIn("must not be misrepresented as the experiment execution commit", self.register)

    def test_certificate_history_does_not_upgrade_conditional_evidence(self) -> None:
        self.assertIn("d39590a1933e752eeadea9b6d2603a9e5ad9091a", self.register)
        self.assertIn("does not independently establish", self.register)
        self.assertIn("no-Lean-certificate status", self.register)

    def test_dynamic_cache_builder_input_is_explicit(self) -> None:
        self.assertIn("`experiments/track-b/trackB_2026-12-29_extra7.py`", self.register)
        self.assertIn("exec(compile(...), ns)", self.register)
        self.assertIn("no tracked Git blob or path history", self.register)



if __name__ == "__main__":
    unittest.main()
