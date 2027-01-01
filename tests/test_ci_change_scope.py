from __future__ import annotations

import importlib.util
from pathlib import Path
import unittest

MODULE = Path(__file__).resolve().parents[1] / "scripts" / "ci_change_scope.py"
SPEC = importlib.util.spec_from_file_location("ci_change_scope", MODULE)
assert SPEC is not None and SPEC.loader is not None
SCOPE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SCOPE)


class ChangeScopeTests(unittest.TestCase):
    def test_website_only_skips_expensive_lanes(self):
        self.assertEqual(
            SCOPE.classify(["website/app.js", "README.md"]),
            {"python": False, "lean": False},
        )

    def test_python_changes_run_only_python_lane(self):
        self.assertEqual(
            SCOPE.classify(["src/collatz.py", "tests/test_core_math.py"]),
            {"python": True, "lean": False},
        )

    def test_new_core_python_changes_run_only_python_lane(self):
        self.assertEqual(
            SCOPE.classify(["core/mathematics/collatz.py"]),
            {"python": True, "lean": False},
        )

    def test_lean_changes_force_full_matrix(self):
        self.assertEqual(
            SCOPE.classify(["collatz-lean/CollatzLean/Main.lean"]),
            {"python": True, "lean": True},
        )

    def test_ci_and_gate_script_changes_force_full_matrix(self):
        for path in (".github/workflows/ci.yml",
                     "scripts/check_proof_integrity.py",
                     "scripts/ci_change_scope.py"):
            with self.subTest(path=path):
                self.assertEqual(
                    SCOPE.classify([path]),
                    {"python": True, "lean": True},
                )

    def test_dependency_and_checkpoint_changes_are_safe(self):
        self.assertEqual(
            SCOPE.classify(["requirements.lock"]),
            {"python": True, "lean": True},
        )
        self.assertEqual(
            SCOPE.classify(["data/search_checkpoint.txt"]),
            {"python": True, "lean": False},
        )

    def test_unknown_paths_fail_closed(self):
        self.assertEqual(
            SCOPE.classify(["new-unclassified-config.toml"]),
            {"python": True, "lean": True},
        )


if __name__ == "__main__":
    unittest.main()
