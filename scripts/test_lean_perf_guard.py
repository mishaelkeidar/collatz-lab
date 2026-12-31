#!/usr/bin/env python3
"""Exercise timeout and process-tree memory termination with a fake lake executable."""

from __future__ import annotations

import json
import os
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GUARD = ROOT / "scripts" / "lean_perf_guard.py"


def child_is_running(pid: int) -> bool:
    stat = Path(f"/proc/{pid}/stat")
    try:
        state = stat.read_text(encoding="utf-8").rsplit(")", 1)[1].split()[0]
    except FileNotFoundError:
        return False
    return state not in ("Z", "X")


def run_guard(home: Path, runner_temp: Path, child_pid_file: Path,
              timeout_s: int, memory_gb: float, label: str) -> str:
    fake_bin = home / ".elan" / "bin"
    fake_bin.mkdir(parents=True, exist_ok=True)
    fake_lake = fake_bin / "lake"
    fake_lake.write_text(
        "#!/bin/bash\n"
        "set -euo pipefail\n"
        "sleep 60 &\n"
        "child=$!\n"
        "printf '%s\\n' \"$child\" > \"$FAKE_CHILD_PID\"\n"
        "wait \"$child\"\n",
        encoding="utf-8",
    )
    fake_lake.chmod(0o755)

    log_path = runner_temp / f"{label}.log"
    env = dict(os.environ)
    env.update({
        "HOME": str(home),
        "RUNNER_TEMP": str(runner_temp),
        "FAKE_CHILD_PID": str(child_pid_file),
        "PATH": str(fake_bin) + os.pathsep + "/usr/bin:/bin",
    })
    result = subprocess.run(
        [sys.executable, str(GUARD), "--build",
         "--timeout", str(timeout_s),
         "--mem-gb", str(memory_gb),
         "--log", str(log_path)],
        cwd=ROOT, env=env, text=True, capture_output=True, timeout=30,
    )
    if result.returncode == 0:
        raise SystemExit(f"FAIL: {label} over-limit build unexpectedly succeeded")

    if not child_pid_file.is_file():
        raise SystemExit(f"FAIL: {label} fake lake did not start its child")
    child_pid = int(child_pid_file.read_text(encoding="utf-8").strip())
    deadline = time.monotonic() + 2
    while child_is_running(child_pid) and time.monotonic() < deadline:
        time.sleep(0.05)
    if child_is_running(child_pid):
        try:
            os.kill(child_pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        raise SystemExit(f"FAIL: {label} left a child process running")

    report_path = runner_temp / "collatz-lean-perf-report.json"
    report = json.loads(report_path.read_text(encoding="utf-8"))
    status = report["runs"][0]["status"]
    if not log_path.is_file():
        raise SystemExit(f"FAIL: {label} did not preserve its build log")
    return status



def test_failed_target_does_not_skip_following_target(root: Path) -> None:
    home = root / "target-home"
    runner_temp = root / "target-runner-temp"
    runner_temp.mkdir()
    fake_bin = home / ".elan" / "bin"
    fake_bin.mkdir(parents=True)
    target_log = root / "targets.log"
    fake_lake = fake_bin / "lake"
    fake_lake.write_text(
        "#!/bin/bash\n"
        "set -euo pipefail\n"
        "printf '%s\\n' \"$2\" >> \"$FAKE_TARGET_LOG\"\n"
        "case \"$2\" in\n"
        "  fail-target) exit 17 ;;\n"
        "  recover-target) exit 0 ;;\n"
        "  *) exit 99 ;;\n"
        "esac\n",
        encoding="utf-8",
    )
    fake_lake.chmod(0o755)

    env = dict(os.environ)
    env.update({
        "HOME": str(home),
        "RUNNER_TEMP": str(runner_temp),
        "FAKE_TARGET_LOG": str(target_log),
        "PATH": str(fake_bin) + os.pathsep + "/usr/bin:/bin",
    })
    log_path = runner_temp / "multi-target.log"
    result = subprocess.run(
        [sys.executable, str(GUARD), "--build", "fail-target", "recover-target",
         "--timeout", "5", "--mem-gb", "8", "--log", str(log_path)],
        cwd=ROOT, env=env, text=True, capture_output=True, timeout=30,
    )
    if result.returncode == 0:
        raise SystemExit("FAIL: failed target unexpectedly produced a successful build")
    if target_log.read_text(encoding="utf-8").splitlines() != [
        "fail-target", "recover-target"
    ]:
        raise SystemExit("FAIL: a failed target prevented the next target from running")

    report = json.loads(
        (runner_temp / "collatz-lean-perf-report.json").read_text(encoding="utf-8")
    )
    statuses = [run["status"] for run in report["runs"]]
    if statuses != ["exit 17", "ok"]:
        raise SystemExit(f"FAIL: unexpected per-target recovery statuses: {statuses!r}")
    log = log_path.read_text(encoding="utf-8")
    if "fail-target: exit 17" not in log or "recover-target: ok" not in log:
        raise SystemExit("FAIL: multi-target build log did not preserve both outcomes")



def test_signal_termination_kills_process_tree(root: Path) -> None:
    home = root / "signal-home"
    runner_temp = root / "signal-runner-temp"
    runner_temp.mkdir()
    child_pid_file = root / "signal-child.pid"
    fake_bin = home / ".elan" / "bin"
    fake_bin.mkdir(parents=True)
    fake_lake = fake_bin / "lake"
    fake_lake.write_text(
        "#!/bin/bash\n"
        "set -euo pipefail\n"
        "sleep 60 &\n"
        "child=$!\n"
        "printf '%s\\n' \"$child\" > \"$FAKE_CHILD_PID\"\n"
        "wait \"$child\"\n",
        encoding="utf-8",
    )
    fake_lake.chmod(0o755)

    env = dict(os.environ)
    env.update({
        "HOME": str(home),
        "RUNNER_TEMP": str(runner_temp),
        "FAKE_CHILD_PID": str(child_pid_file),
        "PATH": str(fake_bin) + os.pathsep + "/usr/bin:/bin",
    })
    log_path = runner_temp / "signal.log"
    guard = subprocess.Popen(
        [sys.executable, str(GUARD), "--build", "--timeout", "30",
         "--mem-gb", "8", "--log", str(log_path)],
        cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )

    deadline = time.monotonic() + 10
    while not child_pid_file.is_file() and guard.poll() is None \
            and time.monotonic() < deadline:
        time.sleep(0.05)
    if not child_pid_file.is_file():
        guard.kill()
        guard.communicate()
        raise SystemExit("FAIL: signal test fake lake did not start its child")

    child_pid = int(child_pid_file.read_text(encoding="utf-8").strip())
    guard.send_signal(signal.SIGTERM)
    try:
        guard.wait(timeout=10)
    except subprocess.TimeoutExpired:
        guard.kill()
        guard.communicate()
        raise SystemExit("FAIL: build guard did not exit after SIGTERM")
    output, _ = guard.communicate()
    if guard.returncode == 0:
        raise SystemExit("FAIL: SIGTERM did not produce a non-zero guard exit")

    deadline = time.monotonic() + 3
    while child_is_running(child_pid) and time.monotonic() < deadline:
        time.sleep(0.05)
    if child_is_running(child_pid):
        try:
            os.kill(child_pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        raise SystemExit("FAIL: SIGTERM left a descendant process running")

    report = json.loads(
        (runner_temp / "collatz-lean-perf-report.json").read_text(encoding="utf-8")
    )
    status = report["runs"][-1]["status"]
    if status != f"INTERRUPTED by signal {signal.SIGTERM}":
        raise SystemExit(f"FAIL: unexpected signal report status {status!r}")
    if not log_path.is_file() or status not in log_path.read_text(encoding="utf-8"):
        raise SystemExit("FAIL: SIGTERM did not preserve partial build diagnostics")
    if "INTERRUPTED" not in output:
        # The guard may terminate before printing the final exception; the
        # persisted report and process-tree assertion are the authoritative checks.
        pass


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="collatz-lean-guard-test-") as temp:
        root = Path(temp)
        runner_temp = root / "runner-temp"
        runner_temp.mkdir()
        timeout_status = run_guard(
            root / "timeout-home", runner_temp, root / "timeout-child.pid",
            timeout_s=1, memory_gb=8.0, label="timeout",
        )
        if not timeout_status.startswith("TIMEOUT"):
            raise SystemExit(f"FAIL: timeout test produced status {timeout_status!r}")

        memory_status = run_guard(
            root / "memory-home", runner_temp, root / "memory-child.pid",
            timeout_s=30, memory_gb=0.0001, label="memory",
        )
        if not memory_status.startswith("MEMORY LIMIT"):
            raise SystemExit(f"FAIL: memory test produced status {memory_status!r}")

        test_failed_target_does_not_skip_following_target(root)
        test_signal_termination_kills_process_tree(root)

    print("PASS: timeout and process-tree memory limits terminate fake lake and child processes")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
