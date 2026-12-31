#!/usr/bin/env python3
"""Exercise the destructive cleanup script against an isolated temporary Git repo."""

from __future__ import annotations

import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CLEANUP = ROOT / "scripts" / "cleanup_old_root.sh"


def run(args: list[str], cwd: Path, *, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(args, cwd=cwd, text=True, capture_output=True, check=check)


def main() -> int:
    source = CLEANUP.read_text(encoding="utf-8")
    block = re.search(r"(?ms)^PAIRS=\(\n(.*?)^\)", source)
    if not block:
        raise SystemExit("FAIL: could not parse PAIRS from cleanup script")
    pairs = re.findall(r'^\s*"([^":]+):([^"]+)"\s*$', block.group(1), re.MULTILINE)
    if not pairs or len({old for old, _ in pairs}) != len(pairs) or len({new for _, new in pairs}) != len(pairs):
        raise SystemExit("FAIL: cleanup PAIRS are empty or contain duplicate paths")

    with tempfile.TemporaryDirectory(prefix="collatz-cleanup-test-") as temp:
        repo = Path(temp)
        contents: dict[str, bytes] = {}
        for index, (old, new) in enumerate(pairs):
            payload = f"fixture-{index}: {old}\n".encode()
            contents[old] = payload
            for rel in (old, new):
                path = repo / rel
                path.parent.mkdir(parents=True, exist_ok=True)
            (repo / old).write_bytes(payload)
            (repo / new).write_bytes(payload)

        run(["git", "init", "-q"], repo)
        run(["git", "config", "user.name", "Cleanup Safety Test"], repo)
        run(["git", "config", "user.email", "cleanup-test@example.invalid"], repo)
        run(["git", "add", "-A"], repo)
        run(["git", "commit", "-qm", "fixture"], repo)

        # A single mismatch must abort before any deletion is staged.
        mismatch_old = next((old for old, new in pairs if old == "search_checkpoint.txt"), pairs[0][0])
        mismatch_new = dict(pairs)[mismatch_old]
        (repo / mismatch_new).write_bytes(b"intentionally different\n")
        failed = run(["bash", str(CLEANUP)], repo, check=False)
        if failed.returncode == 0 or "CONTENT MISMATCH" not in failed.stderr:
            raise SystemExit("FAIL: content mismatch did not abort cleanup")
        if not all((repo / old).is_file() for old, _ in pairs):
            raise SystemExit("FAIL: a source was deleted despite a content mismatch")
        run(["git", "diff", "--cached", "--quiet"], repo)

        # A missing destination must also abort without staging source deletions.
        (repo / mismatch_new).write_bytes(contents[mismatch_old])
        missing_old, missing_new = pairs[-1]
        (repo / missing_new).unlink()
        failed = run(["bash", str(CLEANUP)], repo, check=False)
        if failed.returncode == 0 or "MISSING replacement" not in failed.stderr:
            raise SystemExit("FAIL: missing replacement did not abort cleanup")
        if not all((repo / old).is_file() for old, _ in pairs):
            raise SystemExit("FAIL: a source was deleted despite a missing replacement")
        run(["git", "diff", "--cached", "--quiet"], repo)
        (repo / missing_new).write_bytes(contents[missing_old])

        # Exact byte-for-byte copies may be cleaned up, and only old paths are staged.
        completed = run(["bash", str(CLEANUP)], repo)
        if "removed " not in completed.stdout:
            raise SystemExit("FAIL: successful cleanup did not report removals")
        if any((repo / old).exists() for old, _ in pairs):
            raise SystemExit("FAIL: old source paths remain after successful cleanup")
        if any(not (repo / new).is_file() for _, new in pairs):
            raise SystemExit("FAIL: a replacement disappeared during cleanup")
        staged = run(["git", "diff", "--cached", "--name-only"], repo).stdout.splitlines()
        if sorted(staged) != sorted(old for old, _ in pairs):
            raise SystemExit("FAIL: cleanup staged paths outside the declared old-path list")

        run(["git", "commit", "-qm", "cleanup"], repo)
        repeated = run(["bash", str(CLEANUP)], repo)
        if "removed 0 old file(s)" not in repeated.stdout:
            raise SystemExit("FAIL: cleanup is not idempotent")
        run(["git", "diff", "--quiet"], repo)

    print(f"PASS: cleanup safety verified across {len(pairs)} source/replacement pairs")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
