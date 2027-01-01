#!/usr/bin/env python3
"""Fast regression checks against known Collatz examples (seconds).

Covers:
- src/collatz.py on textbook values: 27 -> 111 steps, peak 9232;
  97 -> 118 steps; longest chain up to 1000 starts at 871 (178 steps).
- data/search_checkpoint.txt records re-verified with exact big-int arithmetic:
  the recorded longest-chain start really takes the recorded step count,
  and the recorded peak start really reaches the recorded peak.
  (This checks the two record holders, not the whole search to 10^10.)
- src/search.c compiles warning-free (-Wall -Wextra) and, run fresh to 10^6
  into a temp checkpoint, agrees with an independent Python scan to 10^6
  (longest chain and highest peak). The real checkpoint is never touched.

Exit code 0 = all checks passed. Do not run with `python3 -O` style
optimizations in mind: checks here raise explicitly, not via assert.
"""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
import collatz  # noqa: E402

FAILURES = []


def check(label: str, got, want) -> None:
    ok = got == want
    print(f"[regression] {'OK  ' if ok else 'FAIL'} {label}: got {got!r}"
          + ("" if ok else f", want {want!r}"))
    if not ok:
        FAILURES.append(label)


def steps_and_peak(n: int) -> tuple[int, int]:
    seq = collatz.collatz_sequence(n)
    return len(seq) - 1, max(seq)


def parse_checkpoint(text: str):
    """Parse the historical five-integer record or a validated v2 record."""
    if text.startswith("COLLATZ_CHECKPOINT 2\\n"):
        lines = text.splitlines(keepends=True)
        expected_keys = (
            "limit", "next_start", "best_start", "best_steps",
            "peak_start", "peak_value",
        )
        if len(lines) != 8 or not lines[-1].startswith("checksum="):
            return None
        payload = "".join(lines[:-1])
        checksum_text = lines[-1][len("checksum="):].strip()
        if len(checksum_text) != 16:
            return None
        try:
            recorded_checksum = int(checksum_text, 16)
        except ValueError:
            return None
        checksum = 14695981039346656037
        for byte in payload.encode("utf-8"):
            checksum ^= byte
            checksum = (checksum * 1099511628211) & 0xFFFFFFFFFFFFFFFF
        if checksum != recorded_checksum:
            return None
        values = {}
        for line, key in zip(lines[1:7], expected_keys):
            prefix = key + "="
            if not line.startswith(prefix):
                return None
            try:
                values[key] = int(line[len(prefix):].strip())
            except ValueError:
                return None
        return (
            values["next_start"], values["best_start"],
            values["best_steps"], values["peak_start"], values["peak_value"],
        )

    fields = text.split()
    if len(fields) != 5:
        return None
    try:
        return tuple(map(int, fields))
    except ValueError:
        return None


def main() -> int:
    # Textbook values via src/collatz.py
    check("27 steps/peak", steps_and_peak(27), (111, 9232))
    check("97 steps", steps_and_peak(97)[0], 118)
    check("1 steps/peak", steps_and_peak(1), (0, 1))
    check("longest chain <=1000", collatz.check_range(1000), (871, 178))

    # The committed historical checkpoint remains a five-integer record;
    # the runtime also supports the checksummed COLLATZ_CHECKPOINT 2 format.
    historical = parse_checkpoint(
        (ROOT / "data" / "search_checkpoint.txt").read_text()
    )
    check("historical checkpoint parses", historical is not None, True)
    if historical is not None:
        _next, best_start, best_steps, peak_start, peak_value = historical
        check(f"checkpoint longest: steps({best_start})",
              steps_and_peak(best_start)[0], best_steps)
        check(f"checkpoint peak: peak({peak_start})",
              steps_and_peak(peak_start)[1], peak_value)

    # src/search.c: compile clean, fresh run to 10^6 vs independent Python scan
    limit = 1_000_000
    cache = {1: 0}
    peak_cache = {1: 1}

    def peak_of(n: int) -> int:
        path = []
        cur = n
        while cur not in peak_cache:
            path.append(cur)
            cur = cur // 2 if cur % 2 == 0 else 3 * cur + 1
        peak = peak_cache[cur]
        for v in reversed(path):
            peak = max(peak, v)
            peak_cache[v] = peak
        return peak_cache[n]

    py_best = (1, 0)
    py_peak = (1, 1)
    for start in range(1, limit + 1):
        steps = collatz.steps_to_one(start, cache)
        if steps > py_best[1]:
            py_best = (start, steps)
        peak = peak_of(start)
        if peak > py_peak[1]:
            py_peak = (start, peak)

    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "search"
        ckpt = Path(td) / "ckpt.txt"
        cc = subprocess.run(
            ["cc", "-O2", "-Wall", "-Wextra", "-o", str(exe),
             str(ROOT / "src" / "search.c")],
            capture_output=True, text=True,
        )
        check("src/search.c compiles warning-free",
              (cc.returncode, cc.stderr.strip()), (0, ""))
        if cc.returncode == 0:
            run = subprocess.run([str(exe), str(limit), str(ckpt)],
                                 capture_output=True, text=True, timeout=300)
            check("search run exit code", run.returncode, 0)
            got = parse_checkpoint(ckpt.read_text())
            check("src/search.c writes valid checkpoint", got is not None, True)
            if got is not None:
                _n, bs, bst, ps, pv = got
                check("src/search.c longest <=10^6 vs Python", (bs, bst), py_best)
                check("src/search.c peak <=10^6 vs Python", (ps, pv), py_peak)

    if FAILURES:
        print(f"\nREGRESSION CHECKS: FAIL ({len(FAILURES)}: {FAILURES})")
        return 1
    print("\nREGRESSION CHECKS: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
