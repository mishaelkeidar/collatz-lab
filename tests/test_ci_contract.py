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
        self.assertEqual(block.count("if: ${{ !cancelled() }}"), 2)
        aggregate_step = block.split("      - name: Require cross-platform checks", 1)[1].split("      - name: Checkout", 1)[0]
        self.assertIn("if: ${{ !cancelled() }}", aggregate_step)
        self.assertIn(
            "PORTABLE_RESULT: ${{ needs.portable-tests.result }}", block
        )
        self.assertIn(
            'if [[ "$PORTABLE_RESULT" != "success" ]]; then', block
        )
        self.assertIn("exit 1", block)

    def test_feature_branches_are_checked_by_pr_not_duplicate_push_runs(self) -> None:
        start = self.workflow.index("\\non:")
        end = self.workflow.index("\\npermissions:")
        triggers = self.workflow[start:end]
        push = triggers.split("  pull_request:", 1)[0]
        pull_request = triggers.split("  pull_request:", 1)[1].split(
            "  workflow_dispatch:", 1
        )[0]
        self.assertIn("  push:\\n    branches:\\n      - main", push)
        self.assertIn(
            "  pull_request:\\n    branches:\\n      - main", pull_request
        )
        self.assertIn("  workflow_dispatch:", triggers)

    def test_dependency_lock_audit_is_narrowly_triggered_and_manual(self) -> None:
        lock_workflow = (ROOT / ".github" / "workflows" / "p1-lock-bootstrap.yml").read_text(
            encoding="utf-8"
        )
        self.assertIn("  workflow_dispatch:", lock_workflow)
        self.assertEqual(lock_workflow.count("      - requirements.in"), 2)
        self.assertEqual(lock_workflow.count("      - .python-version"), 2)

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
