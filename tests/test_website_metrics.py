import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class WebsiteMetricsGeneratorTests(unittest.TestCase):
    def test_generator_writes_valid_provenance_snapshot(self):
        output = ROOT / "website/data/metrics.json"
        previous = output.read_bytes() if output.exists() else None
        try:
            subprocess.run([sys.executable, "scripts/build_website_metrics.py"], cwd=ROOT, check=True)
            snapshot = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(snapshot["schema_version"], "1.0.0")
            self.assertEqual(snapshot["snapshot_kind"], "generated_read_only_metrics")
            self.assertEqual(len(snapshot["sources"]), 4)
            self.assertTrue(snapshot["source_commit"])
            self.assertGreater(snapshot["research"]["claim_count"], 0)
            self.assertIn("claim_snapshot_current", snapshot["research"])
            self.assertTrue(snapshot["research"]["status_last_changed_commit"])
            self.assertTrue(snapshot["limitations"])
        finally:
            if previous is None:
                output.unlink(missing_ok=True)
            else:
                output.write_bytes(previous)

    def test_generator_does_not_change_canonical_research_inputs(self):
        paths = [
            "STATUS.md",
            "data/lean_perf_baseline.json",
            "data/lean_perf_report.json",
            "data/lean_warnings_history.json",
        ]
        before = {p: subprocess.check_output(["git", "hash-object", p], cwd=ROOT, text=True).strip() for p in paths}
        subprocess.run([sys.executable, "scripts/build_website_metrics.py"], cwd=ROOT, check=True)
        after = {p: subprocess.check_output(["git", "hash-object", p], cwd=ROOT, text=True).strip() for p in paths}
        self.assertEqual(before, after)


if __name__ == "__main__":
    unittest.main()
