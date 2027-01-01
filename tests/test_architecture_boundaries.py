"""Enforce the machine-readable architectural dependency policy."""
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = ROOT / "research" / "contracts" / "architecture-boundaries.json"


class ArchitectureBoundaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.policy = json.loads(CONTRACT.read_text(encoding="utf-8"))
        cls.layers = cls.policy["layers"]

    def test_layer_dependencies_reference_known_layers(self):
        known = set(self.layers)
        for layer, rules in self.layers.items():
            with self.subTest(layer=layer):
                self.assertTrue(set(rules["may_depend_on"]) <= known)
                self.assertTrue(set(rules["must_not_depend_on"]) <= known)
                self.assertTrue(set(rules["may_depend_on"]).isdisjoint(
                    rules["must_not_depend_on"]
                ))
                self.assertNotIn(layer, rules["must_not_depend_on"])

    def test_allowed_dependency_graph_is_acyclic(self):
        visiting = set()
        visited = set()

        def visit(layer):
            if layer in visiting:
                self.fail(f"architectural dependency cycle includes {layer}")
            if layer in visited:
                return
            visiting.add(layer)
            for dependency in self.layers[layer]["may_depend_on"]:
                visit(dependency)
            visiting.remove(layer)
            visited.add(layer)

        for layer in self.layers:
            visit(layer)

    def test_critical_layer_boundaries_are_explicit(self):
        expected = {
            "core": {"formal", "research", "runtime", "infrastructure", "interfaces", "data"},
            "formal": {"core", "research", "runtime", "infrastructure", "interfaces", "data"},
            "research": {"core", "formal", "runtime", "infrastructure", "interfaces", "data"},
            "interfaces": {"core", "formal", "runtime", "infrastructure"},
            "data": {"core", "formal", "research", "runtime", "infrastructure", "interfaces"},
        }
        for layer, forbidden in expected.items():
            with self.subTest(layer=layer):
                self.assertTrue(forbidden <= set(self.layers[layer]["must_not_depend_on"]))

    def test_formal_project_and_provenance_invariants_are_preserved(self):
        formal_notes = " ".join(self.layers["formal"]["notes"])
        self.assertIn("collatz-lean/", formal_notes)
        invariants = set(self.policy["global_invariants"])
        self.assertTrue(any("duplicate authoritative Lean/Lake project" in item for item in invariants))
        self.assertTrue(any("Historical evidence" in item for item in invariants))
        self.assertTrue(any("physical file move" in item for item in invariants))

    def test_contract_has_version_and_normative_status(self):
        self.assertEqual(self.policy["contract_version"], "1.0.0")
        self.assertEqual(self.policy["status"], "normative_architecture_policy")


    def test_static_scanner_detects_forbidden_and_allows_permitted_imports(self):
        import importlib.util

        scanner_path = ROOT / "scripts" / "check_architecture_boundaries.py"
        spec = importlib.util.spec_from_file_location("architecture_scanner", scanner_path)
        scanner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(scanner)

        forbidden = scanner.inspect_file(
            Path("core/sample.py"),
            "core",
            self.policy,
        )
        # inspect_file reads from its path; use a temporary source fixture for
        # deterministic positive/negative import checks.
        import tempfile
        with tempfile.TemporaryDirectory() as directory:
            fixture = Path(directory) / "sample.py"
            fixture.write_text("import runtime.execution\\n", encoding="utf-8")
            violations = scanner.inspect_file(fixture, "core", self.policy)
            self.assertEqual(len(violations), 1)
            fixture.write_text("from core.mathematics import collatz\\n", encoding="utf-8")
            self.assertEqual(scanner.inspect_file(fixture, "core", self.policy), [])

    def test_current_python_layer_sources_obey_policy(self):
        import importlib.util

        scanner_path = ROOT / "scripts" / "check_architecture_boundaries.py"
        spec = importlib.util.spec_from_file_location("architecture_scanner", scanner_path)
        scanner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(scanner)
        self.assertEqual(scanner.scan_repository(ROOT, self.policy), [])


if __name__ == "__main__":
    unittest.main()
