"""Validated, append-only storage for historical operational metric records.

The store preserves immutable record envelopes. It does not ingest CI/Lighthouse
sources, infer comparability, authenticate runs, or establish mathematical truth.
"""
from __future__ import annotations

import json
import os
import re
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable, Mapping
from urllib.parse import quote

from jsonschema import Draft202012Validator, FormatChecker

ROOT = Path(__file__).resolve().parents[1]
SCHEMA_PATH = ROOT / "schemas" / "historical-metric-record.schema.json"
DEFAULT_STORE_ROOT = ROOT / "data" / "historical_metrics" / "records"
_ALLOWED_SOURCES = frozenset({"lean_performance", "lean_warnings", "lighthouse", "ci"})
_RECORD_ID = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]{0,199}$")


class HistoricalMetricStoreError(ValueError):
    """Base error for invalid records or unsafe store operations."""


class RecordConflictError(HistoricalMetricStoreError):
    """Raised when a record ID already exists with different content."""


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise HistoricalMetricStoreError(f"duplicate JSON object key: {key}")
        result[key] = value
    return result


def _canonical_bytes(record: Mapping[str, Any]) -> bytes:
    try:
        return (json.dumps(
            record, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False
        ) + "\n").encode("utf-8")
    except (TypeError, ValueError) as error:
        raise HistoricalMetricStoreError(f"record is not JSON serializable: {error}") from error


def _load_schema(schema_path: Path) -> dict[str, Any]:
    try:
        schema = json.loads(schema_path.read_text(encoding="utf-8"))
        Draft202012Validator.check_schema(schema)
    except (OSError, json.JSONDecodeError, ValueError) as error:
        raise HistoricalMetricStoreError(f"cannot load historical metric schema: {error}") from error
    return schema


def validate_record(record: Any, *, schema_path: Path = SCHEMA_PATH) -> None:
    """Validate one record against the versioned Draft 2020-12 envelope schema."""
    if not isinstance(record, Mapping):
        raise HistoricalMetricStoreError("historical metric record must be an object")
    schema = _load_schema(Path(schema_path))
    validator = Draft202012Validator(schema, format_checker=FormatChecker())
    errors = sorted(validator.iter_errors(dict(record)), key=lambda item: (list(item.absolute_path), item.message))
    if errors:
        details = "; ".join(
            f"{'.'.join(str(part) for part in error.absolute_path) or '<root>'}: {error.message}"
            for error in errors
        )
        raise HistoricalMetricStoreError(f"historical metric record validation failed: {details}")
    _canonical_bytes(record)


@dataclass(frozen=True)
class HistoricalMetricRecord:
    """Immutable snapshot of a validated record, stored as canonical JSON."""

    _json: str

    @classmethod
    def from_mapping(
        cls, record: Mapping[str, Any], *, schema_path: Path = SCHEMA_PATH
    ) -> "HistoricalMetricRecord":
        validate_record(record, schema_path=schema_path)
        canonical = _canonical_bytes(record).decode("utf-8")
        return cls(_json=canonical)

    @classmethod
    def from_json(
        cls, raw: str | bytes, *, schema_path: Path = SCHEMA_PATH
    ) -> "HistoricalMetricRecord":
        try:
            parsed = json.loads(raw, object_pairs_hook=_reject_duplicate_keys)
        except (json.JSONDecodeError, UnicodeDecodeError) as error:
            raise HistoricalMetricStoreError(f"invalid record JSON: {error}") from error
        if not isinstance(parsed, dict):
            raise HistoricalMetricStoreError("historical metric record root must be an object")
        return cls.from_mapping(parsed, schema_path=schema_path)

    def to_mapping(self) -> dict[str, Any]:
        """Return a detached copy; mutating it cannot change this record snapshot."""
        return json.loads(self._json)

    @property
    def record_id(self) -> str:
        return self.to_mapping()["record_id"]

    @property
    def source(self) -> str:
        return self.to_mapping()["source"]

    def canonical_bytes(self) -> bytes:
        return self._json.encode("utf-8")


@dataclass(frozen=True)
class StoreResult:
    """Outcome of an append attempt."""

    path: Path
    created: bool

    @property
    def disposition(self) -> str:
        return "created" if self.created else "duplicate"


def _record_location(store_root: Path, record: HistoricalMetricRecord) -> tuple[Path, Path]:
    source = record.source
    record_id = record.record_id
    if source not in _ALLOWED_SOURCES:
        raise HistoricalMetricStoreError(f"unsupported historical metric source: {source!r}")
    if not _RECORD_ID.fullmatch(record_id):
        raise HistoricalMetricStoreError("record_id is not a safe storage identifier")
    root = store_root.expanduser().resolve()
    source_dir = root / source
    if source_dir.is_symlink():
        raise HistoricalMetricStoreError("source directory must not be a symlink")
    source_dir.mkdir(parents=True, exist_ok=True)
    resolved_source = source_dir.resolve(strict=True)
    try:
        resolved_source.relative_to(root)
    except ValueError as error:
        raise HistoricalMetricStoreError("source directory escapes the store root") from error
    return resolved_source, resolved_source / f"{quote(record_id, safe='.-_')}.json"


def _read_existing(path: Path) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise HistoricalMetricStoreError("existing record path must be a regular, non-symlink file")
    return path.read_bytes()


def append_record(
    record: HistoricalMetricRecord | Mapping[str, Any],
    *,
    store_root: Path = DEFAULT_STORE_ROOT,
    schema_path: Path = SCHEMA_PATH,
) -> StoreResult:
    """Atomically append a record; identical retries are idempotent, conflicts fail.

    A pre-existing record is never overwritten. The temporary file is created in
    the destination directory and linked atomically into place.
    """
    # Always rebuild the immutable snapshot, including when a caller constructed
    # the dataclass directly rather than using its validated factory.
    source_mapping = record.to_mapping() if isinstance(record, HistoricalMetricRecord) else record
    snapshot = HistoricalMetricRecord.from_mapping(source_mapping, schema_path=schema_path)
    source_dir, destination = _record_location(Path(store_root), snapshot)
    payload = snapshot.canonical_bytes()

    if destination.exists() or destination.is_symlink():
        if _read_existing(destination) == payload:
            return StoreResult(path=destination, created=False)
        raise RecordConflictError(
            f"record_id {snapshot.record_id!r} already exists for source {snapshot.source!r} with different content"
        )

    temporary_name: str | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb", prefix=".historical-metric-", suffix=".tmp",
            dir=source_dir, delete=False
        ) as stream:
            temporary_name = stream.name
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        try:
            os.link(temporary_name, destination)
            return StoreResult(path=destination, created=True)
        except FileExistsError:
            # Another writer won the race. Preserve idempotency without replacing it.
            if _read_existing(destination) == payload:
                return StoreResult(path=destination, created=False)
            raise RecordConflictError(
                f"record_id {snapshot.record_id!r} was concurrently created with different content"
            )
    except OSError as error:
        if isinstance(error, FileExistsError):
            raise
        raise HistoricalMetricStoreError(f"cannot append historical metric record: {error}") from error
    finally:
        if temporary_name is not None:
            try:
                os.unlink(temporary_name)
            except FileNotFoundError:
                pass


def read_record(
    record_id: str,
    source: str,
    *,
    store_root: Path = DEFAULT_STORE_ROOT,
    schema_path: Path = SCHEMA_PATH,
) -> HistoricalMetricRecord:
    """Read and validate one stored record by its source and stable identifier."""
    if source not in _ALLOWED_SOURCES:
        raise HistoricalMetricStoreError(f"unsupported historical metric source: {source!r}")
    if not _RECORD_ID.fullmatch(record_id):
        raise HistoricalMetricStoreError("record_id is not a safe storage identifier")
    root = Path(store_root).expanduser().resolve()
    source_dir = root / source
    if source_dir.is_symlink():
        raise HistoricalMetricStoreError("source directory must not be a symlink")
    path = source_dir / f"{quote(record_id, safe='.-_')}.json"
    raw = _read_existing(path)
    record = HistoricalMetricRecord.from_json(raw, schema_path=schema_path)
    if record.record_id != record_id or record.source != source:
        raise HistoricalMetricStoreError("stored record identity does not match its storage path")
    return record


def iter_records(
    *,
    source: str | None = None,
    store_root: Path = DEFAULT_STORE_ROOT,
    schema_path: Path = SCHEMA_PATH,
) -> Iterable[HistoricalMetricRecord]:
    """Yield validated records in deterministic source/record-ID order."""
    if source is not None and source not in _ALLOWED_SOURCES:
        raise HistoricalMetricStoreError(f"unsupported historical metric source: {source!r}")
    root = Path(store_root).expanduser().resolve()
    if not root.exists():
        return
    sources = (source,) if source is not None else tuple(sorted(_ALLOWED_SOURCES))
    for item_source in sources:
        source_dir = root / item_source
        if not source_dir.exists():
            continue
        if source_dir.is_symlink() or not source_dir.is_dir():
            raise HistoricalMetricStoreError(f"unsafe source directory: {source_dir}")
        for path in sorted(source_dir.glob("*.json"), key=lambda item: item.name):
            if path.is_symlink() or not path.is_file():
                raise HistoricalMetricStoreError(f"unsafe stored record path: {path}")
            record = HistoricalMetricRecord.from_json(
                path.read_bytes(), schema_path=schema_path
            )
            if record.source != item_source or path.name != f"{quote(record.record_id, safe='.-_')}.json":
                raise HistoricalMetricStoreError(f"record identity/path mismatch: {path}")
            yield record
