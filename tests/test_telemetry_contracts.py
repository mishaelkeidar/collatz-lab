import copy
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from telemetry_contracts import (  # noqa: E402
    validate_telemetry_inputs,
    validate_performance_report,
    validate_warning_history,
)


class TelemetryContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.baseline = json.loads((ROOT / "data/lean_perf_baseline.json").read_text())
        cls.report = json.loads((ROOT / "data/lean_perf_report.json").read_text())
        cls.warnings = json.loads((ROOT / "data/lean_warnings_history.json").read_text())
        cls.claims = json.loads((ROOT / "website/data/claims.json").read_text())

    def test_canonical_telemetry_inputs_satisfy_contracts(self):
        validate_telemetry_inputs(self.baseline, self.report, self.warnings, self.claims)

    def test_rejects_duplicate_performance_targets(self):
        report = copy.deepcopy(self.report)
        report["runs"].append(copy.deepcopy(report["runs"][0]))
        with self.assertRaisesRegex(ValueError, "duplicate performance target"):
            validate_performance_report(report)

    def test_rejects_missing_performance_status(self):
        report = copy.deepcopy(self.report)
        report["runs"][0]["status"] = ""
        with self.assertRaisesRegex(ValueError, "status"):
            validate_performance_report(report)

    def test_rejects_boolean_or_nonfinite_durations(self):
        for value in (True, float("nan"), float("inf"), -1):
            with self.subTest(value=value):
                report = copy.deepcopy(self.report)
                report["runs"][0]["seconds"] = value
                with self.assertRaises(ValueError):
                    validate_performance_report(report)

    def test_rejects_warning_severity_totals_that_do_not_match_entries(self):
        history = copy.deepcopy(self.warnings)
        history[0]["by_severity"]["low"] += 1
        with self.assertRaisesRegex(ValueError, "by_severity totals"):
            validate_warning_history(history)

    def test_rejects_non_monotonic_warning_dates(self):
        history = copy.deepcopy(self.warnings)
        history[1]["date"] = history[0]["date"]
        with self.assertRaisesRegex(ValueError, "strictly increasing"):
            validate_warning_history(history)

    def test_rejects_negative_warning_counts(self):
        history = copy.deepcopy(self.warnings)
        history[0]["critical"] = -1
        with self.assertRaisesRegex(ValueError, "non-negative integer"):
            validate_warning_history(history)

    def test_rejects_duplicate_claim_ids(self):
        claims = copy.deepcopy(self.claims)
        claims["claims"][1]["id"] = claims["claims"][0]["id"]
        with self.assertRaisesRegex(ValueError, "duplicate ID"):
            validate_telemetry_inputs(self.baseline, self.report, self.warnings, claims)

    def test_rejects_malformed_claim_source_commit(self):
        claims = copy.deepcopy(self.claims)
        claims["source"]["commit"] = "not-a-sha"
        with self.assertRaisesRegex(ValueError, "full Git SHA"):
            validate_telemetry_inputs(self.baseline, self.report, self.warnings, claims)


if __name__ == "__main__":
    unittest.main()
