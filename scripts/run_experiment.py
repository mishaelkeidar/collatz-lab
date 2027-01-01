"""Opt-in experiment launcher that records and verifies RunManifest v1.1.0.

The runner never changes experiment source code, shell-expands commands, or
interprets a successful process exit as mathematical proof.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import subprocess
import sys
import uuid
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath
from typing import Any, Sequence

# Support both "python -m scripts.run_experiment" and direct script invocation.
if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts.run_manifest import (
    ManifestError,
    artifact_reference,
    verify_manifest,
    write_manifest,
)

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_LIMITATIONS = [
    "Run metadata is self-reported and does not independently authenticate the execution environment.",
    "Matching artifact checksums establish byte identity, not scientific correctness or a mathematical proof.",
]


def _timestamp() -> str:
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def _git_snapshot(root: Path) -> dict[str, Any]:
    """Capture HEAD and a digest of tracked changes plus untracked file bytes."""
    def git_bytes(*args: str) -> bytes:
        return subprocess.check_output(["git", "-C", str(root), *args])

    revision = git_bytes("rev-parse", "HEAD").decode("ascii").strip()
    if len(revision) != 40 or any(char not in "0123456789abcdef" for char in revision):
        raise ManifestError("git rev-parse did not return a full lowercase commit SHA")

    tracked_diff = git_bytes("diff", "--binary", "HEAD", "--")
    untracked_raw = git_bytes("ls-files", "--others", "--exclude-standard", "-z")
    untracked_paths = sorted(item for item in untracked_raw.split(b"\0") if item)
    digest = hashlib.sha256()
    digest.update(b"tracked-diff\0")
    digest.update(tracked_diff)
    for raw_path in untracked_paths:
        relative = Path(os.fsdecode(raw_path))
        candidate = (root / relative).resolve(strict=True)
        try:
            candidate.relative_to(root)
        except ValueError as exc:
            raise ManifestError(f"untracked path escapes repository root: {relative}") from exc
        if not candidate.is_file():
            continue
        path_bytes = raw_path
        file_bytes = candidate.read_bytes()
        digest.update(b"untracked\0")
        digest.update(len(path_bytes).to_bytes(8, "big"))
        digest.update(path_bytes)
        digest.update(len(file_bytes).to_bytes(8, "big"))
        digest.update(file_bytes)

    clean = not tracked_diff and not untracked_paths
    result: dict[str, Any] = {"revision": revision, "working_tree": {"clean": clean}}
    if not clean:
        result["working_tree"]["diff_sha256"] = digest.hexdigest()
    return result


def _repository_directory(root: Path, cwd: str) -> tuple[Path, str]:
    pure = PurePosixPath(cwd)
    if (not cwd or "\\" in cwd or pure.is_absolute()
            or any(part == ".." for part in pure.parts)
            or (pure.parts and pure.parts[0].endswith(":"))):
        raise ManifestError("cwd must be a safe repository-relative POSIX path")
    candidate = (root / Path(*pure.parts)).resolve(strict=True)
    try:
        relative = candidate.relative_to(root).as_posix()
    except ValueError as exc:
        raise ManifestError("cwd escapes repository root") from exc
    if not candidate.is_dir():
        raise ManifestError("cwd is not a directory")
    return candidate, relative or "."

def _declared_output_path(root: Path, value: str) -> str:
    pure = PurePosixPath(value)
    if (not value or "\\" in value or pure.is_absolute()
            or any(part in ("", ".", "..") for part in pure.parts)
            or (pure.parts and pure.parts[0].endswith(":"))):
        raise ManifestError(f"output path must be a safe repository-relative path: {value!r}")
    candidate = root / Path(*pure.parts)
    try:
        candidate.parent.resolve(strict=False).relative_to(root)
    except ValueError as exc:
        raise ManifestError(f"output parent escapes repository root: {value!r}") from exc
    if candidate.exists() or candidate.is_symlink():
        raise ManifestError(f"refusing to overwrite pre-existing output: {value!r}")
    return pure.as_posix()


def run_experiment(
    *,
    experiment_id: str,
    argv: Sequence[str],
    input_paths: Sequence[str],
    output_paths: Sequence[str] = (),
    root: Path = ROOT,
    cwd: str = ".",
    parameters: dict[str, Any] | None = None,
    run_kind: str = "experiment",
    seed: int | None = None,
    rng_algorithm: str | None = None,
    rng_version: str | None = None,
    dependencies: dict[str, str] | None = None,
    toolchain: str | None = None,
    evidence_class: str | None = None,
    limitations: Sequence[str] | None = None,
    retry_of: str | None = None,
    reproduces_run_id: str | None = None,
    schema_path: Path | None = None,
) -> dict[str, Any]:
    """Execute one argv command, retain both output streams, write and verify a manifest."""
    root = root.resolve(strict=True)
    schema_path = schema_path or root / "research/contracts/run-manifest-1.1.0.schema.json"
    if not isinstance(experiment_id, str) or not experiment_id.strip():
        raise ManifestError("experiment_id must be a non-empty string")
    if not argv or any(not isinstance(part, str) or not part or "\\0" in part for part in argv):
        raise ManifestError("argv must contain non-empty strings without NUL characters")
    if not input_paths:
        raise ManifestError("at least one --input source/artifact path is required")
    if parameters is None:
        parameters = {}
    if not isinstance(parameters, dict):
        raise ManifestError("parameters must be a JSON object")
    if run_kind not in {"experiment", "search", "verification", "formal_build", "benchmark"}:
        raise ManifestError("unsupported run_kind")
    if evidence_class is not None and evidence_class not in {
        "lean_formal", "paper_proof", "reproducible_computation", "conditional",
        "heuristic", "open_problem", "literature_source",
    }:
        raise ManifestError("unsupported evidence_class")
    if seed is not None and (isinstance(seed, bool) or not isinstance(seed, int)):
        raise ManifestError("seed must be an integer")
    if rng_algorithm is not None and (not isinstance(rng_algorithm, str) or not rng_algorithm.strip()):
        raise ManifestError("rng_algorithm must be a non-empty string")
    if rng_version is not None and (not isinstance(rng_version, str) or not rng_version.strip()):
        raise ManifestError("rng_version must be a non-empty string")
    if rng_version is not None and rng_algorithm is None:
        raise ManifestError("rng_version requires rng_algorithm")
    if dependencies is not None and any(
        not isinstance(name, str) or not name.strip()
        or not isinstance(version, str) or not version.strip()
        for name, version in dependencies.items()
    ):
        raise ManifestError("dependency names and versions must be non-empty strings")
    if limitations is not None and (
        isinstance(limitations, str) or not limitations
        or any(not isinstance(item, str) or not item for item in limitations)
    ):
        raise ManifestError("limitations must be a non-empty sequence of non-empty strings")
    for label, value in (("retry_of", retry_of), ("reproduces_run_id", reproduces_run_id)):
        if value is not None:
            try:
                parsed = uuid.UUID(value)
            except (ValueError, TypeError, AttributeError) as exc:
                raise ManifestError(f"{label} must be a UUID v4") from exc
            if str(parsed) != value or parsed.version != 4:
                raise ManifestError(f"{label} must be a canonical UUID v4")

    command_cwd, command_cwd_relative = _repository_directory(root, cwd)
    declared_outputs = [_declared_output_path(root, path) for path in output_paths]
    if len(set(declared_outputs)) != len(declared_outputs):
        raise ManifestError("output paths must be unique")
    git = _git_snapshot(root)
    input_references = [
        artifact_reference(path, root=root, role="experiment_input")
        for path in input_paths
    ]

    run_id = str(uuid.uuid4())
    data_root = root / "data"
    runs_root = data_root / "runs"
    for directory in (data_root, runs_root):
        if directory.is_symlink():
            raise ManifestError(f"run storage directory must not be a symlink: {directory}")
        directory.mkdir(exist_ok=True)
        try:
            directory.resolve(strict=True).relative_to(root)
        except ValueError as exc:
            raise ManifestError(f"run storage directory escapes repository root: {directory}") from exc
    run_dir = runs_root / run_id
    run_dir.mkdir(exist_ok=False)
    try:
        run_dir.resolve(strict=True).relative_to(root)
    except ValueError as exc:
        raise ManifestError("new run directory escapes repository root") from exc
    stdout_path = run_dir / "stdout.txt"
    stderr_path = run_dir / "stderr.txt"

    started_at = _timestamp()
    process: subprocess.Popen[bytes] | None = None
    exit_code: int | None = None
    execution_status = "failed"
    launch_error: str | None = None
    with stdout_path.open("wb") as stdout_stream, stderr_path.open("wb") as stderr_stream:
        try:
            process = subprocess.Popen(
                list(argv),
                cwd=command_cwd,
                stdout=stdout_stream,
                stderr=stderr_stream,
                shell=False,
            )
            try:
                exit_code = process.wait()
                execution_status = "completed" if exit_code == 0 else "failed"
            except KeyboardInterrupt:
                execution_status = "interrupted"
                process.terminate()
                try:
                    exit_code = process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    process.kill()
                    exit_code = process.wait()
        except OSError as exc:
            launch_error = f"could not launch command: {exc}"
            stderr_stream.write((launch_error + "\n").encode("utf-8", errors="replace"))

    finished_at = _timestamp()
    output_references = [
        artifact_reference(stdout_path, root=root, role="standard_output",
                           media_type="text/plain; charset=utf-8"),
        artifact_reference(stderr_path, root=root, role="standard_error",
                           media_type="text/plain; charset=utf-8"),
    ]
    output_validation: list[dict[str, str]] = []
    for relative_path in declared_outputs:
        try:
            output_references.append(
                artifact_reference(relative_path, root=root, role="experiment_output")
            )
        except (OSError, ManifestError) as exc:
            output_validation.append({
                "kind": "structural",
                "status": "failed",
                "details": f"declared output missing or unsafe: {relative_path}: {exc}",
            })
    if declared_outputs and not output_validation:
        output_validation.append({
            "kind": "structural",
            "status": "passed",
            "details": "Every declared output exists and was hashed after execution.",
        })

    manifest: dict[str, Any] = {
        "schema_version": "1.1.0",
        "run_id": run_id,
        "run_kind": run_kind,
        "experiment_id": experiment_id,
        "code_revision": git["revision"],
        "working_tree": git["working_tree"],
        "command": {"argv": list(argv), "cwd": command_cwd_relative},
        "started_at": started_at,
        "finished_at": finished_at,
        "execution_status": execution_status,
        "exit_code": exit_code,
        "parameters": parameters,
        "inputs": input_references,
        "environment": {
            "platform": platform.platform(),
            "architecture": platform.machine(),
            "runtime": platform.python_version(),
            "dependencies": dependencies or {},
        },
        "outputs": output_references,
        "limitations": list(limitations) if limitations is not None else list(DEFAULT_LIMITATIONS),
    }
    if output_validation:
        manifest["validation"] = output_validation
    if seed is not None:
        manifest["seed"] = seed
    if rng_algorithm is not None:
        manifest["rng"] = {"algorithm": rng_algorithm}
        if rng_version is not None:
            manifest["rng"]["version"] = rng_version
    elif rng_version is not None:
        raise ManifestError("rng_version requires rng_algorithm")
    if toolchain:
        manifest["environment"]["toolchain"] = toolchain
    if evidence_class:
        manifest["evidence_class"] = evidence_class
    if retry_of:
        manifest["retry_of"] = retry_of
    if reproduces_run_id:
        manifest["reproduces_run_id"] = reproduces_run_id

    manifest_path = write_manifest(manifest, root=root, schema_path=schema_path)
    verification = verify_manifest(manifest_path, root=root, schema_path=schema_path)
    return {
        "run_id": run_id,
        "manifest_path": manifest_path.relative_to(root).as_posix(),
        "execution_status": execution_status,
        "exit_code": exit_code,
        "launch_error": launch_error,
        "output_validation_passed": not any(
            item["status"] == "failed" for item in output_validation
        ),
        "verification": verification,
    }


def _parse_dependency(value: str) -> tuple[str, str]:
    if "=" not in value:
        raise argparse.ArgumentTypeError("dependency must be NAME=VERSION")
    name, version = value.split("=", 1)
    if not name.strip() or not version.strip():
        raise argparse.ArgumentTypeError("dependency must be NAME=VERSION with both values non-empty")
    return name.strip(), version.strip()


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run one experiment command and record/verify its RunManifest."
    )
    parser.add_argument("--experiment-id", required=True)
    parser.add_argument("--input", action="append", required=True,
                        help="repository-relative source/input file; repeat as needed")
    parser.add_argument("--output", action="append", default=[],
                        help="new repository-relative output file to hash after execution; repeat as needed")
    parser.add_argument("--cwd", default=".", help="repository-relative working directory")
    parser.add_argument("--run-kind", default="experiment",
                        choices=("experiment", "search", "verification", "formal_build", "benchmark"))
    parser.add_argument("--parameters-json", default="{}", help="JSON object containing run parameters")
    parser.add_argument("--seed", type=int)
    parser.add_argument("--rng-algorithm")
    parser.add_argument("--rng-version")
    parser.add_argument("--dependency", action="append", type=_parse_dependency, default=[],
                        help="captured dependency as NAME=VERSION; repeat as needed")
    parser.add_argument("--toolchain")
    parser.add_argument("--evidence-class", choices=(
        "lean_formal", "paper_proof", "reproducible_computation",
        "conditional", "heuristic", "open_problem", "literature_source",
    ))
    parser.add_argument("--limitation", action="append", dest="limitations")
    parser.add_argument("--retry-of")
    parser.add_argument("--reproduces-run-id")
    parser.add_argument("command", nargs=argparse.REMAINDER,
                        help="command argv after -- (no shell expansion)")
    args = parser.parse_args(argv)
    command = list(args.command)
    if command and command[0] == "--":
        command.pop(0)
    if not command:
        parser.error("a command is required after --")

    try:
        parameters = json.loads(args.parameters_json)
        dependencies: dict[str, str] = {}
        for name, version in args.dependency:
            if name in dependencies:
                raise ManifestError(f"duplicate dependency name: {name}")
            dependencies[name] = version
        result = run_experiment(
            experiment_id=args.experiment_id,
            argv=command,
            input_paths=args.input,
            output_paths=args.output,
            cwd=args.cwd,
            parameters=parameters,
            run_kind=args.run_kind,
            seed=args.seed,
            rng_algorithm=args.rng_algorithm,
            rng_version=args.rng_version,
            dependencies=dependencies,
            toolchain=args.toolchain,
            evidence_class=args.evidence_class,
            limitations=args.limitations,
            retry_of=args.retry_of,
            reproduces_run_id=args.reproduces_run_id,
        )
    except (ManifestError, OSError, ValueError, json.JSONDecodeError) as exc:
        print(json.dumps({"valid": False, "error": str(exc)}, indent=2))
        return 2

    print(json.dumps(result, indent=2))
    if not result["verification"]["valid"] or not result["output_validation_passed"]:
        return 1
    if result["exit_code"] is None:
        return 1
    return 0 if result["exit_code"] == 0 else min(result["exit_code"], 255)


if __name__ == "__main__":
    raise SystemExit(main())
