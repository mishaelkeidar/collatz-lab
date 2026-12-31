from __future__ import annotations

import re
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github" / "workflows" / "ci.yml"


def job_block(workflow: str, job_name: str) -> str:
    match = re.search(
        rf"(?ms)^  {re.escape(job_name)}:\n(.*?)(?=^  [A-Za-z0-9_-]+:\n|\Z)",
        workflow,
    )
    if match is None:
        raise AssertionError(f"CI job {job_name!r} is missing")
    return match.group(1)


class CIContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.workflow = WORKFLOW.read_text(encoding="utf-8")

    def test_portable_matrix_covers_supported_host_families(self) -> None:
        block = job_block(self.workflow, "portable-tests")
        for runner in ("ubuntu-24.04", "windows-2025", "macos-15"):
            with self.subTest(runner=runner):
                self.assertRegex(block, rf"(?m)^\s+- {re.escape(runner)}$")
        self.assertRegex(block, r"(?m)^\s+fail-fast: false$")

    def test_required_gate_fails_closed_on_matrix_failure(self) -> None:
        block = job_block(self.workflow, "lean-and-gates")
        self.assertRegex(block, r"(?m)^\s+needs: portable-tests$")
        self.assertRegex(block, r"(?m)^\s+if: always\(\)$")
        aggregate_step = block.split("      - name: Require cross-platform checks", 1)[1].split("      - name: Checkout", 1)[0]
        self.assertIn("if: always()", aggregate_step)
        self.assertIn(
            "PORTABLE_RESULT: ${{ needs.portable-tests.result }}", block
        )
        self.assertIn(
            'if [[ "$PORTABLE_RESULT" != "success" ]]; then', block
        )
        self.assertIn("exit 1", block)

    def test_concurrency_is_scoped_and_stale_runs_are_cancelled(self) -> None:
        match = re.search(
            r"(?ms)^concurrency:\n(.*?)(?=^jobs:\n)", self.workflow
        )
        self.assertIsNotNone(match, "workflow concurrency policy is missing")
        policy = match.group(1)
        self.assertIn("${{ github.workflow }}", policy)
        self.assertIn("${{ github.ref }}", policy)
        self.assertRegex(policy, r"(?m)^\s+cancel-in-progress: true$")


if __name__ == "__main__":
    unittest.main()
