import json
import subprocess
import sys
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
            self.assertTrue(all(len(source["blob_sha"]) == 40 for source in snapshot["sources"]))
            self.assertEqual(len(snapshot["source_commit"]), 40)
            self.assertGreater(snapshot["research"]["claim_count"], 0)
            self.assertIn("claim_snapshot_current", snapshot["research"])
            self.assertTrue(snapshot["research"]["status_last_changed_commit"])
            self.assertTrue(snapshot["limitations"])
            dates = [item["date"] for item in snapshot["lean"]["warning_history"]]
            self.assertEqual(dates, sorted(dates))
            self.assertEqual(snapshot["lean"]["warning_latest"]["date"], dates[-1])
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
        before = {path: subprocess.check_output(["git", "hash-object", path], cwd=ROOT, text=True).strip() for path in paths}
        subprocess.run([sys.executable, "scripts/build_website_metrics.py"], cwd=ROOT, check=True)
        after = {path: subprocess.check_output(["git", "hash-object", path], cwd=ROOT, text=True).strip() for path in paths}
        self.assertEqual(before, after)

    def test_dashboard_has_required_live_and_accessible_controls(self):
        html = (ROOT / "website/dashboard.html").read_text(encoding="utf-8")
        script = (ROOT / "website/dashboard.js").read_text(encoding="utf-8")
        for element_id in ["summary", "perf-rows", "warning-chart", "warning-data", "live-meta", "live-refresh", "runs", "provenance"]:
            self.assertIn(f'id="{element_id}"', html)
        for required in ["window.setInterval(", "LIVE_REFRESH_MS", "document.visibilityState === \"visible\"", "visibilitychange", "aria-label", "Refresh now"]:
            self.assertIn(required, script + html)


if __name__ == "__main__":
    unittest.main()
