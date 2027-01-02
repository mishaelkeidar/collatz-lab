# Historical Metrics Store — P3.4.2

## Scope

P3.4.2 adds a validated record model and append-only local repository storage for
the envelope defined by
[historical-metric-record.schema.json](../schemas/historical-metric-record.schema.json).
It is deliberately separate from source adapters and website rendering.

## Layout

New records are stored as one canonical JSON file per record:

```text
data/historical_metrics/records/
  ci/<record_id>.json
  lean_performance/<record_id>.json
  lean_warnings/<record_id>.json
  lighthouse/<record_id>.json
```

Source namespaces permit the same record ID in different source families.
Record IDs are encoded as portable URL-safe filename components after schema
validation and a strict safe-identifier check. This preserves the full logical
ID while avoiding reserved characters such as the colon on Windows. The store refuses symlinked source directories
and record files.

## API

The opt-in `scripts/historical_metrics_store.py` module exposes:

- `HistoricalMetricRecord.from_mapping(...)` / `from_json(...)`: validate and
  take a detached, canonical immutable snapshot.
- `append_record(...)`: validate and atomically create a record file.
- `read_record(record_id, source, ...)`: load and revalidate one record.
- `iter_records(source=None, ...)`: enumerate validated records in stable order.

The append operation returns `created` for a new record and `duplicate` for an
identical retry. Reusing the same source and record ID with different content
raises a conflict; the original bytes are never replaced. A temporary file is
written and flushed in the destination directory, then linked atomically into
place so concurrent writers cannot silently overwrite one another.

## Boundaries and limitations

- The store validates the v1.0.0 envelope, not source-specific payload semantics.
- It does not collect CI, Lean, warning, or Lighthouse data yet; those adapters
  are later P3.4 tasks.
- It does not infer comparability or repair missing provenance.
- It does not fetch HTTPS artifacts or enforce the repository's host allowlist;
  those checks belong to a later ingestion boundary before any remote fetch.
- It does not mutate legacy telemetry, existing baselines, proof artifacts, or
  published website data.
- Local append-only behavior is not a backup, remote durability, or a retention
  policy. Retention and recovery are separate P3.4 decisions.
- A record's valid structure and checksums do not authenticate execution,
  establish scientific correctness, or prove the Collatz conjecture.
