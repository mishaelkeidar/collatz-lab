import unittest
import xml.etree.ElementTree as ET

from scripts.build_readme_dashboard import build_svg, number, run_state


class ReadmeDashboardTests(unittest.TestCase):
    def test_repository_and_research_metrics_are_rendered(self):
        svg = build_svg(
            {"stargazers_count": 12, "forks_count": 3, "open_issues_count": 5,
             "pushed_at": "2027-01-01T10:00:00Z"},
            {"workflow_runs": [
                {"path": ".github/workflows/ci.yml@refs/heads/main", "status": "completed",
                 "conclusion": "success", "created_at": "2027-01-01T10:01:00Z",
                 "html_url": "https://github.com/mishaelkeidar/collatz-lab/actions/runs/1"},
                {"path": ".github/workflows/pages.yml@refs/heads/main", "status": "completed",
                 "conclusion": "success", "created_at": "2027-01-01T10:02:00Z",
                 "html_url": "https://github.com/mishaelkeidar/collatz-lab/actions/runs/2"},
            ]},
            {"source_commit": "abcdef1234567890",
             "research": {"claim_count": 7, "claim_snapshot_current": True}},
            "2027-01-01 10:03 UTC", "mishaelkeidar/collatz-lab",
        )
        self.assertIn(">12</text>", svg)
        self.assertIn(">3</text>", svg)
        self.assertIn(">5</text>", svg)
        self.assertIn(">7</text>", svg)
        self.assertIn(">PASS</text>", svg)
        self.assertIn("snapshot current", svg)
        self.assertIn("abcdef123456", svg)
        self.assertIn("Operational data only", svg)
        self.assertEqual(ET.fromstring(svg).tag, "{http://www.w3.org/2000/svg}svg")

    def test_missing_live_data_is_explicit(self):
        svg = build_svg({}, {}, {"research": {}}, "2027-01-01 10:03 UTC", "mishaelkeidar/collatz-lab")
        self.assertIn("UNAVAILABLE", svg)
        self.assertIn("snapshot status unavailable", svg)

    def test_invalid_counts_are_not_formatted_as_metrics(self):
        self.assertEqual(number(-1), "UNAVAILABLE")
        self.assertEqual(number(True), "UNAVAILABLE")
        self.assertEqual(number(1234), "1,234")

    def test_workflow_state_mapping(self):
        self.assertEqual(run_state({"status": "completed", "conclusion": "success"})[:2], ("PASS", "success"))
        self.assertEqual(run_state({"status": "in_progress"})[:2], ("IN PROGRESS", "pending"))
        self.assertEqual(run_state(None)[:2], ("UNAVAILABLE", "unknown"))


if __name__ == "__main__":
    unittest.main()
