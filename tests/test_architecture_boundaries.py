"""Regression tests for the machine-readable architecture boundary policy."""
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CONTRACT = ROOT / "research" / "contracts" / "architecture-boundaries.json"
SCANNER_PATH = ROOT / "scripts" / "check_architecture_boundaries.py"
SPEC = importlib.util.spec_from_file_location("architecture_scanner", SCANNER_PATH)
SCANNER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SCANNER)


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
                self.assertTrue(set(rules["may_depend_on"]).isdisjoint(rules["must_not_depend_on"]))
                self.assertNotIn(layer, rules["must_not_depend_on"])

    def test_allowed_dependency_graph_is_acyclic(self):
        visiting, visited = set(), set()
        def visit(layer):
            if layer in visiting:
                self.fail(f"architectural dependency cycle includes {layer}")
            if layer in visited:
                return
            visiting.add(layer)
            for dependency in self.layers[layer]["may_depend_on"]:
                if dependency != layer:
                    visit(dependency)
            visiting.remove(layer)
            visited.add(layer)
        for layer in self.layers:
            visit(layer)

    def test_critical_boundaries_and_invariants_remain_explicit(self):
        expected = {
            "core": {"formal", "research", "runtime", "infrastructure", "interfaces", "data"},
            "formal": {"core", "research", "runtime", "infrastructure", "interfaces", "data"},
            "research": {"core", "formal", "runtime", "infrastructure", "interfaces", "data"},
            "interfaces": {"core", "formal", "runtime", "infrastructure"},
            "data": {"core", "formal", "research", "runtime", "infrastructure", "interfaces"},
        }
        for layer, forbidden in expected.items():
            self.assertTrue(forbidden <= set(self.layers[layer]["must_not_depend_on"]))
        formal_notes = " ".join(self.layers["formal"]["notes"])
        self.assertIn("collatz-lean/", formal_notes)
        self.assertTrue(any("duplicate authoritative Lean/Lake project" in item for item in self.policy["global_invariants"]))
        self.assertTrue(any("Historical evidence" in item for item in self.policy["global_invariants"]))
        self.assertTrue(any("physical file move" in item for item in self.policy["global_invariants"]))

    def test_contract_version_and_source_roots_are_explicit(self):
        self.assertEqual(self.policy["contract_version"], "1.2.0")
        roots = {item["path"]: item["layer"] for item in self.policy["python_source_roots"]}
        self.assertEqual(roots["scripts"], "infrastructure")
        self.assertEqual(roots["src"], "core")
        self.assertTrue({"experiments", "tests", "collatz-lean", "reports"} <=
                        {item["path"] for item in self.policy["python_scan_exclusions"]})

    def test_absolute_forbidden_import_is_detected(self):
        with tempfile.TemporaryDirectory() as directory:
            fixture = Path(directory) / "sample.py"
            fixture.write_text("import runtime.execution\n", encoding="utf-8")
            self.assertEqual(len(SCANNER.inspect_file(fixture, "core", self.policy)), 1)
            fixture.write_text("from core.mathematics import collatz\n", encoding="utf-8")
            self.assertEqual(SCANNER.inspect_file(fixture, "core", self.policy), [])

    def test_relative_forbidden_import_is_detected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "core" / "pkg").mkdir(parents=True)
            (root / "runtime" / "execution").mkdir(parents=True)
            fixture = root / "core" / "pkg" / "module.py"
            fixture.write_text("from ...runtime.execution import runner\n", encoding="utf-8")
            problems = SCANNER.inspect_file(fixture, "core", self.policy, root)
            self.assertEqual(len(problems), 1)
            self.assertIn("core may not depend on architectural layer runtime", problems[0])

    def test_operational_and_compatibility_roots_are_scanned(self):
        roots = {item["path"] for item in self.policy["python_source_roots"]}
        self.assertTrue({"scripts", "src"} <= roots)

    def test_current_scanned_python_sources_obey_policy(self):
        self.assertEqual(SCANNER.scan_repository(ROOT, self.policy), [])


    def test_non_python_boundary_contracts_are_explicit(self):
        self.assertEqual(self.policy["lake_project_roots"], ["collatz-lean"])
        site = self.policy["static_site_contracts"][0]
        self.assertEqual(site["root"], "website")
        self.assertIn("data/metrics.json", site["generated_artifacts"])
        self.assertIn("api.github.com", site["allowed_remote_hosts"])
        self.assertEqual(self.policy["artifact_store_contracts"][0]["root"], "data")

    def test_duplicate_lake_root_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "collatz-lean").mkdir()
            (root / "collatz-lean" / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "formal").mkdir()
            (root / "formal" / "lakefile.lean").write_text("", encoding="utf-8")
            problems = SCANNER.scan_static_boundaries(root, {
                "lake_project_roots": ["collatz-lean"]
            })
            self.assertTrue(any("authoritative Lake roots mismatch" in item for item in problems))

    def test_static_site_local_references_and_fetches_are_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            site = root / "website"
            site.mkdir()
            (site / "index.html").write_text('<script src="./app.js"></script>', encoding="utf-8")
            (site / "app.js").write_text('fetch("./data/missing.json");', encoding="utf-8")
            problems = SCANNER.scan_static_boundaries(root, {
                "lake_project_roots": [],
                "static_site_contracts": [{
                    "root": "website",
                    "generated_artifacts": [],
                    "allowed_remote_hosts": ["api.github.com"]
                }]
            })
            self.assertTrue(any("missing.json" in item for item in problems))

    def test_generated_site_artifact_and_allowlisted_api_are_accepted(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            site = root / "website"
            (site / "data").mkdir(parents=True)
            (site / "index.html").write_text('<script src="./app.js"></script>', encoding="utf-8")
            (site / "app.js").write_text(
                'fetch("./data/metrics.json"); fetch("https://api.github.com/repos/example");',
                encoding="utf-8"
            )
            problems = SCANNER.scan_static_boundaries(root, {
                "lake_project_roots": [],
                "static_site_contracts": [{
                    "root": "website",
                    "generated_artifacts": ["data/metrics.json"],
                    "allowed_remote_hosts": ["api.github.com"]
                }]
            })
            self.assertEqual(problems, [])


if __name__ == "__main__":
    unittest.main()
