# Historical Metrics Store — Run Identity & Metadata Contract

**Contract:** `historical-metric-record/1.0.0`  
**Schema:** `schemas/historical-metric-record.schema.json`  
**Status:** versioned envelope contract (P3.4.1); append-only local storage is implemented separately in P3.4.2.

## Purpose

Every newly ingested operational measurement is wrapped in a common, versioned envelope. The envelope identifies the source, exact execution, commit, environment, measurement scope, comparability dimensions, payload, and retained artifacts.

This contract preserves provenance and data integrity. It does **not** establish mathematical truth, validate a Collatz proof, or imply that measurements from different environments or scopes are comparable.

## Required identity and provenance

| Field | Meaning |
|---|---|
| `schema_version` | Exact envelope schema version. |
| `record_id` | Stable unique identifier for this immutable record. Re-ingesting the same record must not create a duplicate. |
| `source` | `lean_performance`, `lean_warnings`, `lighthouse`, or `ci`. |
| `observed_at` | RFC 3339 timestamp with timezone. |
| `repository` | Owner/repository identifier. |
| `commit_sha` | Full Git object ID (40 or 64 lowercase hexadecimal characters). |
| `run` | Workflow run ID, attempt, workflow name, event, and optional job identifiers/URL. |
| `status` | `success`, `failure`, `cancelled`, or `partial`. |
| `comparability` | Explicit comparison key and dimensions, or a reason why comparison is not valid. |
| `environment` | Platform and runner are mandatory; source-specific toolchain/device/cache fields are optional. |
| `payload` | Source-specific measurement object. Its own schema is versioned separately by source. |
| `artifacts` | Zero or more retained report/log references, optionally with SHA-256. |

## Comparability rules

1. A record is comparable only when `comparability.key` is non-null and all dimensions that affect the measurement are represented in `dimensions`.
2. The key is a deterministic identifier derived from source plus normalized dimensions; it is not a run ID.
3. Lean timing comparisons must account for at least target/build scope, Lean and Mathlib revisions, runner/platform, and cache state.
4. Lighthouse comparisons must account for page, device profile, Lighthouse version, and relevant configuration. Mobile and desktop are never mixed.
5. Warning-count comparisons must account for scan scope, Lean/toolchain revision, warning parser/baseline revision, and whether the scan completed. Counts from different scopes must not be plotted as one trend.
6. CI status records are comparable only for an explicitly defined workflow/job scope. A workflow aggregate must not be mixed with individual job records.
7. If required dimensions are missing or differ, set `key` to null and provide `reason_not_comparable`. Never infer comparability from timestamps or matching source names alone.

## Immutability, retries, and retention

- Records are append-only. Corrections create a superseding record; existing records are not silently rewritten.
- `record_id` must be deterministic for a source execution and record kind, or otherwise guaranteed unique. Workflow reruns are distinct attempts.
- Duplicate ingestion of the same `record_id` is idempotent: retain one canonical record and report the duplicate.
- Failed or partial runs may be recorded, but their status must remain explicit. Missing measurements must not be represented as zero.
- Retain original reports/logs where feasible. Store a SHA-256 digest when artifact bytes are available. A URL alone does not guarantee permanence.
- Retention/deletion policy is a separate P3.4 decision. Do not delete canonical source data, proof artifacts, certificates, or provenance as part of metrics retention.

## Legacy data

Existing Lean warning history, Lean performance JSON, and Lighthouse baseline data predate this envelope. They must remain untouched during P3.4.1. They may be imported only with an explicit legacy marker and documented provenance gaps; missing run IDs, scope, or environment must not be fabricated. Records that cannot establish comparison dimensions are non-comparable.

## Security and privacy

Do not store tokens, secrets, personal data, raw environment dumps, or unreviewed workflow payloads. Artifact locations must be repository-relative or approved HTTPS URLs. The schema checks safe relative-path syntax and valid HTTPS URI syntax; the ingestion layer must additionally enforce the repository's HTTPS host allowlist before rendering or downloading.

## Acceptance criteria for P3.4.1

- The schema rejects malformed IDs, timestamps, commit IDs, status values, and incomplete run metadata.
- Non-comparable records require an explanatory reason.
- The contract documents source-specific comparison dimensions and legacy-data limitations.
- The schema and tests do not mutate existing telemetry, research evidence, baselines, or published site data.
