from __future__ import annotations

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github" / "workflows" / "ci.yml"
LOCK_WORKFLOW = ROOT / ".github" / "workflows" / "p1-lock-bootstrap.yml"
PAGES_WORKFLOW = ROOT / ".github" / "workflows" / "pages.yml"
PAGES_BUILDER = ROOT / "scripts" / "build_website_metrics.py"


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

    def test_python_matrix_covers_supported_host_families(self) -> None:
        block = job_block(self.workflow, "python-validation")
        for runner in ("ubuntu-24.04", "windows-2025", "macos-15"):
            with self.subTest(runner=runner):
                self.assertRegex(block, rf"(?m)^\s+- {re.escape(runner)}$")
        self.assertRegex(block, r"(?m)^\s+fail-fast: false$")
        self.assertIn("cache: pip", block)
        self.assertIn("cache-dependency-path: requirements.lock", block)

    def test_lean_and_python_lanes_are_independent_parallel_needs(self) -> None:
        python_block = job_block(self.workflow, "python-validation")
        lean_block = job_block(self.workflow, "lean-validation")
        self.assertIn("needs: change-scope", python_block)
        self.assertIn("needs: change-scope", lean_block)
        self.assertNotIn("needs: python-validation", lean_block)
        self.assertNotIn("needs: lean-validation", python_block)
        self.assertIn("actions/cache@55cc8345863c7cc4c66a329aec7e433d2d1c52a9", lean_block)

    def test_single_required_aggregate_gate_is_fail_closed(self) -> None:
        block = job_block(self.workflow, "lean-and-gates")
        for required in ("change-scope", "repository-gates", "python-validation", "lean-validation"):
            self.assertIn(f"- {required}", block)
        self.assertIn("if: " + "$" + "{{ always() }}", block)
        self.assertIn('[[ "$SCOPE_RESULT" == "success" ]]', block)
        self.assertIn('[[ "$REPOSITORY_RESULT" == "success" ]]', block)
        self.assertIn('if [[ "$RUN_PYTHON" == "true" && "$PYTHON_RESULT" != "success" ]]', block)
        self.assertIn('if [[ "$RUN_LEAN" == "true" && "$LEAN_RESULT" != "success" ]]', block)
        self.assertIn('if [[ "$RUN_PYTHON" != "true" && "$PYTHON_RESULT" != "skipped" ]]', block)
        self.assertIn('if [[ "$RUN_LEAN" != "true" && "$LEAN_RESULT" != "skipped" ]]', block)

    def test_feature_branches_are_checked_by_pr_without_duplicate_push_runs(self) -> None:
        start = self.workflow.index("\non:")
        end = self.workflow.index("\npermissions:")
        triggers = self.workflow[start:end]
        self.assertRegex(triggers, r"(?s)  push:\s+branches:\s*(?:\[main\]|-\s+main)")
        self.assertRegex(triggers, r"(?s)  pull_request:\s+branches:\s*(?:\[main\]|-\s+main)")
        self.assertIn("  workflow_dispatch:", triggers)


    def test_pages_rebuilds_when_dashboard_inputs_change(self) -> None:
        pages = PAGES_WORKFLOW.read_text(encoding="utf-8")
        builder = PAGES_BUILDER.read_text(encoding="utf-8")
        for path in (
            "website/**",
            ".github/workflows/pages.yml",
            "scripts/build_website_metrics.py",
            "STATUS.md",
            "data/lean_perf_baseline.json",
            "data/lean_perf_report.json",
            "data/lean_warnings_history.json",
        ):
            with self.subTest(path=path):
                self.assertGreaterEqual(pages.count(f'"{path}"'), 2)

        for source in (
            '"STATUS.md"',
            '"data/lean_perf_baseline.json"',
            '"data/lean_perf_report.json"',
            '"data/lean_warnings_history.json"',
        ):
            with self.subTest(source=source):
                self.assertIn(source, builder)
        self.assertIn('read_json("website/data/claims.json")', builder)
        self.assertIn('"website/data/metrics.json"', builder)
        pages = PAGES_WORKFLOW.read_text(encoding="utf-8")
        self.assertIn("assert path.is_file()", pages)

    def test_architecture_boundary_scanner_runs_in_repository_gates(self) -> None:
        workflow = self.workflow
        gate = job_block(workflow, "repository-gates")
        self.assertIn("python3 scripts/check_architecture_boundaries.py --check", gate)

    def test_research_contract_validator_is_installed_and_enforced(self) -> None:
        gate = job_block(self.workflow, "repository-gates")
        python_block = job_block(self.workflow, "python-validation")
        self.assertIn("jsonschema[format]==4.23.0", gate)
        self.assertIn("python3 scripts/validate_research_contracts.py --check", gate)
        self.assertIn("jsonschema[format]==4.23.0", python_block)

    def test_lock_bootstrap_is_narrow_and_manual(self) -> None:
        lock = LOCK_WORKFLOW.read_text(encoding="utf-8")
        self.assertIn("  workflow_dispatch:", lock)
        self.assertEqual(lock.count("      - requirements.in"), 2)
        self.assertEqual(lock.count("      - .python-version"), 2)

    def test_all_actions_are_immutable_sha_pinned(self) -> None:
        lines = self.workflow.splitlines() + LOCK_WORKFLOW.read_text(encoding="utf-8").splitlines()
        for line in lines:
            if "uses: actions/" in line:
                self.assertRegex(line, r"uses: actions/[a-z-]+@[0-9a-f]{40} # v")

    def test_concurrency_cancels_stale_runs_per_ref(self) -> None:
        match = re.search(r"(?ms)^concurrency:\n(.*?)(?=^jobs:\n)", self.workflow)
        self.assertIsNotNone(match)
        policy = match.group(1)
        self.assertIn("$" + "{{ github.workflow }}", policy)
        self.assertIn("$" + "{{ github.ref }}", policy)
        self.assertRegex(policy, r"(?m)^\s+cancel-in-progress: true$")


if __name__ == "__main__":
    unittest.main()
