#!/usr/bin/env python3
"""Regression test: every nested Lean source root is covered by the proof scan."""

from __future__ import annotations

import importlib.util
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODULE_PATH = ROOT / "scripts" / "check_proof_integrity.py"


def main() -> int:
    spec = importlib.util.spec_from_file_location("check_proof_integrity", MODULE_PATH)
    if spec is None or spec.loader is None:
        raise SystemExit("FAIL: could not load proof-integrity module")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    with tempfile.TemporaryDirectory(prefix="collatz-proof-scan-test-") as temp:
        root = Path(temp)
        module.ROOT = root
        module.LEAN_DIR = root / "collatz-lean"
        expected = {
            "collatz-lean/CollatzLean.lean",
            "collatz-lean/CollatzLean/nested/Module.lean",
            "lean/nested/Extra.lean",
            "reports/audit_bridge_2026-12-30/nested/Audit.lean",
        }
        for rel in expected:
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("-- test module\n", encoding="utf-8")

        excluded = root / "collatz-lean" / ".lake" / "packages" / "untrusted" / "Ignored.lean"
        excluded.parent.mkdir(parents=True, exist_ok=True)
        excluded.write_text("sorry\n", encoding="utf-8")

        found = {path.relative_to(root).as_posix()
                 for path in module.lean_source_files()}
        if found != expected:
            raise SystemExit(
                f"FAIL: Lean source coverage mismatch; missing={sorted(expected - found)}, "
                f"unexpected={sorted(found - expected)}"
            )

    print(f"PASS: recursive proof scan coverage verified ({len(expected)} Lean files)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
