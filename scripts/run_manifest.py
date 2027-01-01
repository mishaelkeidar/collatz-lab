"""Create and verify RunManifest v1.1.0 records.

The writer/verifier are opt-in utilities. They never execute experiments, fetch
external URIs, infer a clean worktree, or establish mathematical correctness.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import tempfile
import uuid
from pathlib import Path, PurePosixPath
from typing import Any
from urllib.parse import urlparse

from jsonschema import Draft202012Validator, FormatChecker

ROOT = Path(__file__).resolve().parents[1]
SCHEMA_PATH = ROOT / "research" / "contracts" / "run-manifest-1.1.0.schema.json"
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


class ManifestError(ValueError):
    """Raised when a manifest cannot safely be written or verified."""


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _repo_file(root: Path, relative: str) -> Path:
    if not relative or "\\" in relative or re.match(r"^[A-Za-z]:", relative):
        raise ManifestError(f"invalid repository-relative path: {relative!r}")
    pure = PurePosixPath(relative)
    if pure.is_absolute() or any(part in ("", ".", "..") for part in pure.parts):
        if relative != ".":
            raise ManifestError(f"unsafe repository-relative path: {relative!r}")
    candidate = (root / Path(*pure.parts)).resolve(strict=True)
    try:
        candidate.relative_to(root.resolve(strict=True))
    except ValueError as exc:
        raise ManifestError(f"path escapes repository root: {relative!r}") from exc
    return candidate


def artifact_reference(path: str | Path, *, root: Path, role: str,
                       media_type: str | None = None) -> dict[str, Any]:
    """Capture a local file's path, SHA-256 and byte size from its current bytes."""
    root = root.resolve(strict=True)
    candidate = Path(path)
    if not candidate.is_absolute():
        candidate = root / candidate
    candidate = candidate.resolve(strict=True)
    try:
        relative = candidate.relative_to(root).as_posix()
    except ValueError as exc:
        raise ManifestError("artifact is outside repository root") from exc
    if not candidate.is_file():
        raise ManifestError(f"artifact is not a regular file: {relative}")
    record: dict[str, Any] = {
        "path": relative,
        "role": role,
        "sha256": sha256_file(candidate),
        "size_bytes": candidate.stat().st_size,
    }
    if media_type:
        record["media_type"] = media_type
    return record


def external_artifact_reference(uri: str, *, sha256: str, size_bytes: int,
                                role: str, media_type: str | None = None) -> dict[str, Any]:
    """Describe an external artifact without downloading or authenticating it."""
    parsed = urlparse(uri)
    if not parsed.scheme or not parsed.netloc:
        raise ManifestError("external artifact URI must be absolute")
    if not SHA256_RE.fullmatch(sha256):
        raise ManifestError("external artifact SHA-256 must be 64 lowercase hex characters")
    if isinstance(size_bytes, bool) or size_bytes < 0:
        raise ManifestError("external artifact size_bytes must be a non-negative integer")
    record: dict[str, Any] = {
        "uri": uri, "role": role, "sha256": sha256, "size_bytes": size_bytes,
    }
    if media_type:
        record["media_type"] = media_type
    return record


def _schema_errors(manifest: dict[str, Any], schema_path: Path) -> list[str]:
    schema = json.loads(schema_path.read_text(encoding="utf-8"))
    Draft202012Validator.check_schema(schema)
    validator = Draft202012Validator(schema, format_checker=FormatChecker())
    errors = sorted(validator.iter_errors(manifest), key=lambda error: list(error.absolute_path))
    return [
        f"{'.'.join(str(part) for part in error.absolute_path) or '<root>'}: {error.message}"
        for error in errors
    ]


def _verify_local_references(manifest: dict[str, Any], root: Path) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    command = manifest.get("command", {})
    cwd = command.get("cwd")
    if cwd is not None:
        try:
            cwd_path = _repo_file(root, cwd)
            if not cwd_path.is_dir():
                raise ManifestError("command.cwd is not a directory")
            results.append({"reference": "command.cwd", "status": "passed"})
        except (OSError, ManifestError) as exc:
            results.append({"reference": "command.cwd", "status": "failed", "reason": str(exc)})
    for section in ("inputs", "outputs"):
        for index, reference in enumerate(manifest.get(section, [])):
            label = f"{section}[{index}]"
            if "uri" in reference:
                results.append({"reference": label, "status": "not_checked_external",
                                "reason": "external URI is not fetched by this verifier"})
                continue
            try:
                path = _repo_file(root, reference["path"])
                if not path.is_file():
                    raise ManifestError("reference is not a regular file")
                actual_size = path.stat().st_size
                actual_hash = sha256_file(path)
                if actual_size != reference["size_bytes"]:
                    results.append({"reference": label, "status": "failed",
                                    "reason": "byte size mismatch",
                                    "expected": reference["size_bytes"], "actual": actual_size})
                elif actual_hash != reference["sha256"]:
                    results.append({"reference": label, "status": "failed",
                                    "reason": "SHA-256 mismatch",
                                    "expected": reference["sha256"], "actual": actual_hash})
                else:
                    results.append({"reference": label, "status": "passed"})
            except (KeyError, OSError, ManifestError) as exc:
                results.append({"reference": label, "status": "failed", "reason": str(exc)})
    return results


def verify_manifest(manifest_path: Path, *, root: Path = ROOT,
                    schema_path: Path = SCHEMA_PATH) -> dict[str, Any]:
    """Validate schema and recompute all repository-local input/output digests."""
    manifest_path = manifest_path.resolve(strict=True)
    root = root.resolve(strict=True)
    try:
        manifest_path.relative_to(root)
    except ValueError as exc:
        raise ManifestError("manifest file is outside repository root") from exc
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(manifest, dict):
        raise ManifestError("manifest root must be a JSON object")
    schema_errors = _schema_errors(manifest, schema_path)
    expected_parent = root / "data" / "runs" / str(manifest.get("run_id", ""))
    if manifest_path.name != "manifest.json" or manifest_path.parent != expected_parent:
        schema_errors.append("manifest must be stored at data/runs/<run_id>/manifest.json")
    references = _verify_local_references(manifest, root) if not schema_errors else []
    passed = not schema_errors and all(item["status"] != "failed" for item in references)
    return {
        "valid": passed,
        "schema_errors": schema_errors,
        "artifact_checks": references,
        "limitations": [
            "External URIs are not fetched or verified.",
            "The manifest is self-reported; this does not authenticate the run.",
            "Successful checksums do not establish scientific correctness or a mathematical proof.",
        ],
    }


def write_manifest(manifest: dict[str, Any], *, root: Path = ROOT,
                   schema_path: Path = SCHEMA_PATH) -> Path:
    """Atomically create data/runs/<run_id>/manifest.json without overwriting."""
    root = root.resolve(strict=True)
    if not isinstance(manifest, dict):
        raise ManifestError("manifest must be a JSON object")
    errors = _schema_errors(manifest, schema_path)
    if errors:
        raise ManifestError("manifest schema validation failed: " + "; ".join(errors))
    try:
        run_id = str(uuid.UUID(manifest["run_id"]))
    except (KeyError, ValueError, TypeError, AttributeError) as exc:
        raise ManifestError("manifest run_id must be a UUID") from exc
    if str(manifest["run_id"]) != run_id or uuid.UUID(run_id).version != 4:
        raise ManifestError("manifest run_id must be a canonical UUID v4")
    checks = _verify_local_references(manifest, root)
    failures = [item for item in checks if item["status"] == "failed"]
    if failures:
        raise ManifestError("local artifact verification failed: " + json.dumps(failures, sort_keys=True))

    destination_dir = root / "data" / "runs" / run_id
    destination_dir.mkdir(parents=True, exist_ok=True)
    destination_dir = destination_dir.resolve(strict=True)
    try:
        destination_dir.relative_to(root)
    except ValueError as exc:
        raise ManifestError("run manifest directory escapes repository root") from exc
    destination = destination_dir / "manifest.json"
    payload = (json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")

    temporary_name: str | None = None
    try:
        with tempfile.NamedTemporaryFile(prefix=".manifest-", suffix=".tmp",
                                         dir=destination_dir, delete=False) as stream:
            temporary_name = stream.name
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        # Hard-link creation is atomic and fails rather than replacing an existing run.
        os.link(temporary_name, destination)
        return destination
    except FileExistsError as exc:
        raise ManifestError(f"refusing to overwrite existing run manifest: {destination}") from exc
    finally:
        if temporary_name:
            try:
                os.unlink(temporary_name)
            except FileNotFoundError:
                pass


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    verify_parser = subparsers.add_parser("verify", help="validate a manifest and local artifact digests")
    verify_parser.add_argument("manifest", type=Path)
    verify_parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    if args.command == "verify":
        try:
            result = verify_manifest(args.manifest, root=args.root)
        except (ManifestError, OSError, json.JSONDecodeError) as exc:
            print(json.dumps({"valid": False, "error": str(exc)}, indent=2))
            return 1
        print(json.dumps(result, indent=2))
        return 0 if result["valid"] else 1
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
