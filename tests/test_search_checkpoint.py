from __future__ import annotations

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src" / "search.c"


class SearchCheckpointTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.temp = tempfile.TemporaryDirectory()
        cls.directory = Path(cls.temp.name)
        cls.executable = cls.directory / ("search.exe" if os.name == "nt" else "search")
        result = subprocess.run(
            ["cc", "-O2", "-Wall", "-Wextra", "-o", str(cls.executable), str(SOURCE)],
            capture_output=True, text=True,
        )
        if result.returncode != 0:
            raise RuntimeError(f"C search compilation failed:\n{result.stderr}")
        if result.stderr:
            raise RuntimeError(f"C search compilation emitted warnings:\n{result.stderr}")

    @classmethod
    def tearDownClass(cls) -> None:
        cls.temp.cleanup()

    def run_search(self, limit: int, checkpoint: Path) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [str(self.executable), str(limit), str(checkpoint)],
            capture_output=True, text=True, timeout=30,
        )

    def test_new_checkpoint_is_versioned_and_resumable(self) -> None:
        checkpoint = self.directory / "versioned.chk"
        first = self.run_search(250, checkpoint)
        self.assertEqual(first.returncode, 0, first.stderr)
        data = checkpoint.read_text(encoding="ascii")
        self.assertTrue(data.startswith("COLLATZ_CHECKPOINT 2\n"))
        self.assertIn("checksum=", data)

        repeated = self.run_search(250, checkpoint)
        self.assertEqual(repeated.returncode, 0, repeated.stderr)
        self.assertIn("already done up to 250", repeated.stdout)

        extended = self.run_search(500, checkpoint)
        self.assertEqual(extended.returncode, 0, extended.stderr)
        self.assertIn("done up to 500", extended.stdout)

    def test_legacy_five_integer_checkpoint_remains_readable(self) -> None:
        checkpoint = self.directory / "legacy.chk"
        checkpoint.write_text("11 1 0 1 1\n", encoding="ascii")
        result = self.run_search(25, checkpoint)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(checkpoint.read_text(encoding="ascii").startswith(
            "COLLATZ_CHECKPOINT 2\n"
        ))

    def test_checksum_corruption_is_rejected_without_overwriting_source(self) -> None:
        checkpoint = self.directory / "corrupt.chk"
        result = self.run_search(100, checkpoint)
        self.assertEqual(result.returncode, 0, result.stderr)
        corrupted = bytearray(checkpoint.read_bytes())
        marker = corrupted.index(b"checksum=") + len(b"checksum=")
        corrupted[marker] = ord("0") if corrupted[marker] != ord("0") else ord("1")
        checkpoint.write_bytes(corrupted)
        before = checkpoint.read_bytes()

        rejected = self.run_search(200, checkpoint)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn("checksum mismatch", rejected.stderr)
        self.assertEqual(checkpoint.read_bytes(), before)

    def test_malformed_checkpoint_is_rejected_not_reset(self) -> None:
        checkpoint = self.directory / "malformed.chk"
        checkpoint.write_text("not a checkpoint\n", encoding="ascii")
        before = checkpoint.read_bytes()
        result = self.run_search(100, checkpoint)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(checkpoint.read_bytes(), before)

    def test_checkpoint_cannot_be_reused_for_smaller_completed_range(self) -> None:
        checkpoint = self.directory / "range.chk"
        result = self.run_search(500, checkpoint)
        self.assertEqual(result.returncode, 0, result.stderr)
        before = checkpoint.read_bytes()
        rejected = self.run_search(250, checkpoint)
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn("invalid or incompatible", rejected.stderr)
        self.assertEqual(checkpoint.read_bytes(), before)


if __name__ == "__main__":
    unittest.main()
