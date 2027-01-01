"""Synthetic tests for the opt-in RunManifest experiment runner."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from scripts.run_experiment import run_experiment
from scripts.run_manifest import verify_manifest

SCHEMA_PATH = Path(__file__).resolve().parents[1] / "research/contracts/run-manifest-1.1.0.schema.json"


class RunExperimentTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        source_dir = self.root / "experiments"
        source_dir.mkdir()
        (self.root / "data").mkdir()
        self.source = source_dir / "sample.py"
        self.source.write_text("VALUE = 7\n", encoding="utf-8")
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.email", "runner-test@example.invalid"],
                       cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.name", "RunManifest Test"],
                       cwd=self.root, check=True)
        subprocess.run(["git", "add", "experiments/sample.py"], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-qm", "synthetic runner fixture"],
                       cwd=self.root, check=True)

    def tearDown(self) -> None:
        self.temp.cleanup()

    def _run(self, command: list[str], **kwargs):
        return run_experiment(
            experiment_id="synthetic-sample",
            argv=command,
            input_paths=["experiments/sample.py"],
            root=self.root,
            schema_path=SCHEMA_PATH,
            **kwargs,
        )

    def test_successful_run_records_command_inputs_outputs_and_verified_hashes(self) -> None:
        result = self._run([
            sys.executable, "-c", "import sys; print('runner-ok'); print('arg=' + sys.argv[1])",
            "literal;argument",
        ], parameters={"sample_size": 1}, seed=17, rng_algorithm="python.random",
           rng_version=sys.version.split()[0], dependencies={"python": sys.version.split()[0]})
        self.assertEqual(result["execution_status"], "completed")
        self.assertEqual(result["exit_code"], 0)
        self.assertTrue(result["verification"]["valid"], result["verification"])

        manifest_path = self.root / result["manifest_path"]
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(manifest["command"]["argv"][-1], "literal;argument")
        self.assertTrue(manifest["working_tree"]["clean"])
        self.assertEqual(manifest["parameters"], {"sample_size": 1})
        self.assertEqual(manifest["seed"], 17)
        self.assertEqual(len(manifest["inputs"]), 1)
        self.assertEqual(len(manifest["outputs"]), 2)
        stdout = self.root / "data/runs" / result["run_id"] / "stdout.txt"
        self.assertIn("runner-ok", stdout.read_text(encoding="utf-8"))
        self.assertIn("arg=literal;argument", stdout.read_text(encoding="utf-8"))
        self.assertTrue(verify_manifest(manifest_path, root=self.root,
                                        schema_path=SCHEMA_PATH)["valid"])

    def test_nonzero_exit_is_preserved_with_stdout_stderr_and_manifest(self) -> None:
        result = self._run([
            sys.executable, "-c",
            "import sys; print('partial output'); print('expected failure', file=sys.stderr); sys.exit(7)",
        ])
        self.assertEqual(result["execution_status"], "failed")
        self.assertEqual(result["exit_code"], 7)
        self.assertTrue(result["verification"]["valid"], result["verification"])
        run_dir = self.root / "data/runs" / result["run_id"]
        self.assertIn("partial output", (run_dir / "stdout.txt").read_text(encoding="utf-8"))
        self.assertIn("expected failure", (run_dir / "stderr.txt").read_text(encoding="utf-8"))

    def test_dirty_worktree_is_explicit_and_digest_is_recorded(self) -> None:
        self.source.write_text("VALUE = 8\n", encoding="utf-8")
        result = self._run([sys.executable, "-c", "print('dirty-run')"])
        self.assertTrue(result["verification"]["valid"], result["verification"])
        manifest = json.loads((self.root / result["manifest_path"]).read_text(encoding="utf-8"))
        self.assertFalse(manifest["working_tree"]["clean"])
        self.assertRegex(manifest["working_tree"]["diff_sha256"], r"^[0-9a-f]{64}$")

    def test_unlaunchable_command_still_produces_a_failed_run_record(self) -> None:
        result = self._run(["definitely-not-a-real-executable-run-manifest"])
        self.assertEqual(result["execution_status"], "failed")
        self.assertIsNone(result["exit_code"])
        self.assertTrue(result["verification"]["valid"], result["verification"])
        stderr = self.root / "data/runs" / result["run_id"] / "stderr.txt"
        self.assertIn("could not launch command", stderr.read_text(encoding="utf-8"))

    def test_runner_rejects_missing_inputs_and_unsafe_working_directory(self) -> None:
        with self.assertRaises(ValueError):
            run_experiment(
                experiment_id="missing-input", argv=[sys.executable, "-c", "pass"],
                input_paths=[], root=self.root, schema_path=SCHEMA_PATH,
            )
        with self.assertRaises(ValueError):
            self._run([sys.executable, "-c", "pass"], cwd="../outside")
        self.assertFalse((self.root / "data/runs").exists())


    def test_declared_new_output_is_hashed_and_structurally_validated(self) -> None:
        result = self._run([
            sys.executable, "-c",
            "from pathlib import Path; Path('data/generated.json').write_text('{\\\"ok\\\":true}\\n', encoding='utf-8')",
        ], output_paths=["data/generated.json"])
        self.assertTrue(result["output_validation_passed"])
        self.assertTrue(result["verification"]["valid"], result["verification"])
        manifest = json.loads((self.root / result["manifest_path"]).read_text(encoding="utf-8"))
        self.assertTrue(any(item.get("path") == "data/generated.json" for item in manifest["outputs"]))
        self.assertEqual(manifest["validation"][0]["status"], "passed")

    def test_missing_declared_output_fails_validation_without_losing_run_record(self) -> None:
        result = self._run([sys.executable, "-c", "print('command completed')"],
                           output_paths=["data/expected-but-missing.json"])
        self.assertEqual(result["execution_status"], "completed")
        self.assertEqual(result["exit_code"], 0)
        self.assertFalse(result["output_validation_passed"])
        self.assertTrue(result["verification"]["valid"], result["verification"])
        manifest = json.loads((self.root / result["manifest_path"]).read_text(encoding="utf-8"))
        self.assertEqual(manifest["validation"][0]["status"], "failed")

    def test_runner_cli_supports_direct_script_invocation(self) -> None:
        script = Path(__file__).resolve().parents[1] / "scripts" / "run_experiment.py"
        result = subprocess.run(
            [sys.executable, str(script), "--help"],
            cwd=script.parents[1],
            check=True,
            capture_output=True,
            text=True,
        )
        self.assertIn("--experiment-id", result.stdout)
        self.assertIn("--output", result.stdout)

    def test_runner_refuses_to_overwrite_a_preexisting_declared_output(self) -> None:
        existing = self.root / "data" / "historic.json"
        existing.write_text('{"historic":true}\\n', encoding="utf-8")
        with self.assertRaises(ValueError):
            self._run([sys.executable, "-c", "raise SystemExit('must not run')"],
                      output_paths=["data/historic.json"])
        self.assertEqual(existing.read_text(encoding="utf-8"), '{"historic":true}\\n')
        self.assertFalse((self.root / "data/runs").exists())


if __name__ == "__main__":
    unittest.main()
