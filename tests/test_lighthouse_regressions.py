import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "performance"))
from check_lighthouse_regressions import evaluate, load_samples  # noqa: E402


class LighthouseRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.baseline = json.loads((ROOT / "data/website_performance_baseline.json").read_text())

    @staticmethod
    def sample(score=1.0, fcp=750.0, lcp=1500.0, tbt=80.0, cls_value=0.0):
        return {
            "performance_score": score,
            "first_contentful_paint": fcp,
            "largest_contentful_paint": lcp,
            "total_blocking_time": tbt,
            "cumulative_layout_shift": cls_value,
        }

    def grouped(self, mobile_home=None, mobile_dashboard=None):
        return {
            "mobile:homepage": mobile_home or [self.sample(fcp=754, lcp=938, tbt=42) for _ in range(3)],
            "mobile:dashboard": mobile_dashboard or [self.sample(fcp=754, lcp=1512, tbt=87) for _ in range(3)],
        }

    def test_baseline_samples_pass_budgets_without_regression(self):
        result = evaluate(self.grouped(), self.baseline, "mobile", "12.1.0")
        self.assertEqual(result["status"], "pass")
        self.assertEqual(result["budget_violations"], [])
        self.assertEqual(result["regressions"], [])
        self.assertEqual(set(result["groups"]), {"mobile:homepage", "mobile:dashboard"})

    def test_material_change_is_advisory_before_hard_budget_is_breached(self):
        dashboard = [self.sample(fcp=800, lcp=1950, tbt=110) for _ in range(3)]
        result = evaluate(self.grouped(mobile_dashboard=dashboard), self.baseline, "mobile", "12.1.0")
        self.assertEqual(result["status"], "pass")
        self.assertTrue(any(
            item["group"] == "mobile:dashboard" and item["metric"] == "largest_contentful_paint"
            for item in result["regressions"]
        ))

    def test_hard_budget_breach_fails_even_when_advisory_is_separate(self):
        dashboard = [self.sample(fcp=800, lcp=2600, tbt=110) for _ in range(3)]
        result = evaluate(self.grouped(mobile_dashboard=dashboard), self.baseline, "mobile", "12.1.0")
        self.assertEqual(result["status"], "fail")
        self.assertTrue(any(
            item["group"] == "mobile:dashboard" and item["metric"] == "largest_contentful_paint"
            for item in result["budget_violations"]
        ))

    def test_lighthouse_version_mismatch_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "version differs"):
            evaluate(self.grouped(), self.baseline, "mobile", "13.0.0")

    def test_report_loader_requires_three_samples_per_page(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            report = {
                "lighthouseVersion": "12.1.0",
                "finalUrl": "https://mishaelkeidar.github.io/collatz-lab/",
                "categories": {"performance": {"score": 1.0}},
                "audits": {
                    "first-contentful-paint": {"numericValue": 700},
                    "largest-contentful-paint": {"numericValue": 900},
                    "total-blocking-time": {"numericValue": 0},
                    "cumulative-layout-shift": {"numericValue": 0},
                },
            }
            for index in range(3):
                (root / f"home-{index}.report.json").write_text(json.dumps(report))
            with self.assertRaisesRegex(ValueError, "mobile:dashboard needs at least 3"):
                load_samples(root, "mobile")

    def test_report_loader_keeps_page_groups_separate(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for page, url in (
                ("home", "https://mishaelkeidar.github.io/collatz-lab/"),
                ("dashboard", "https://mishaelkeidar.github.io/collatz-lab/dashboard.html"),
            ):
                report = {
                    "lighthouseVersion": "12.1.0",
                    "finalUrl": url,
                    "categories": {"performance": {"score": 1.0}},
                    "audits": {
                        "first-contentful-paint": {"numericValue": 700},
                        "largest-contentful-paint": {"numericValue": 900},
                        "total-blocking-time": {"numericValue": 0},
                        "cumulative-layout-shift": {"numericValue": 0},
                    },
                }
                for index in range(3):
                    (root / f"{page}-{index}.report.json").write_text(json.dumps(report))
            grouped, version = load_samples(root, "mobile")
            self.assertEqual(version, "12.1.0")
            self.assertEqual(set(grouped), {"mobile:homepage", "mobile:dashboard"})
            self.assertEqual(len(grouped["mobile:homepage"]), 3)
            self.assertEqual(len(grouped["mobile:dashboard"]), 3)


if __name__ == "__main__":
    unittest.main()
