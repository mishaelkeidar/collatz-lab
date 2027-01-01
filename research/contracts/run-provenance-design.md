# Run provenance contract design

**Status:** Phase 1 schema and synthetic validation implemented; producer integration remains inactive.
**Compatibility:** preserves the existing `run-manifest.schema.json` v1.0.0 and all historical result files.

## 1. Objective

Give newly recorded experiment, search, verification, formal-build, or benchmark runs a stable identity and enough captured information to trace:

`code + command + parameters + inputs + environment -> outputs`

A manifest is a provenance record, not a claim that a computation is correct, reproducible, scientifically meaningful, or a mathematical proof.

## 2. Decisions adopted for v1.1.0

- Run IDs are UUID v4 values. A run ID identifies one invocation; it is not a content hash.
- Future tracked manifests are proposed at `data/runs/<run_id>/manifest.json`. This defines a target layout, not a current producer or retention guarantee.
- Failed, interrupted, partial, invalid, inconclusive, and unknown runs are representable. A retry/replay gets a new run ID.
- External artifacts are represented by URI plus SHA-256 and byte size. Repository artifacts use normalized repository-relative paths plus SHA-256 and byte size.
- A dirty worktree must be explicit and include a diff digest or URI. If unavailable, the manifest cannot satisfy the dirty-tree branch of this schema; do not misstate the run as clean.
- Validation kinds are separate: structural, checksum, replay, formal. A check marked `passed` records only that check; it does not upgrade execution status or evidence class.

## 3. Compatibility strategy

- Keep `run-manifest.schema.json` v1.0.0 unchanged.
- Introduce the separately versioned `run-manifest-1.1.0.schema.json`; new records identify `schema_version: 1.1.0`.
- Existing `ExperimentResult.run_id` remains the join key. Results without manifests are not retroactively invalidated.
- No experiment is executed and no historical data artifact is rewritten in this phase.

## 4. v1.1.0 field contract

| Area | Fields | Contract intent |
|---|---|---|
| Identity | `run_id`, `run_kind`, `experiment_id` | UUID invocation identity and stable experiment identifier. |
| Source | `code_revision`, `working_tree` | Full 40-character commit SHA and explicit clean/dirty state; dirty requires diff SHA-256 or URI. |
| Invocation | `command.argv`, `command.cwd`, optional `command.shell` | Exact argument vector and safe repository-relative working directory. |
| Outcome | `started_at`, optional `finished_at`, `execution_status`, optional `exit_code` | UTC date-time and explicit process outcome; completed requires finish time and exit code. |
| Parameters | `parameters`, optional `seed`, `rng` | JSON parameters and RNG algorithm/version where relevant. |
| Inputs/outputs | `inputs[]`, `outputs[]` | Exactly one of repository-relative `path` or external `uri`, role, SHA-256, byte size, optional media type. |
| Environment | `platform`, `architecture`, `runtime`, `toolchain`, `dependencies` | Explicit runtime and dependency context. |
| Validation | `validation[]` | Structural, checksum, replay, or formal checks, each with its own status and optional tool/revision/command details. |
| Interpretation | `evidence_class`, `limitations[]` | Optional evidence class and explicit limitations, separate from execution status. |

The schema rejects unknown top-level and nested fields, invalid UUID/date-time formats, non-full commit SHAs, unsafe relative paths, ambiguous path-plus-URI artifact references, malformed SHA-256 values, and dirty-tree records without a diff reference.

## 5. Integrity and verification rules

1. SHA-256 and byte length must be computed from actual bytes, not copied from a report.
2. Repository paths are relative and may not escape the repository root. External artifacts use explicit URIs.
3. Record the exact argument vector and working directory. Never store credentials, access tokens, private environment variables, or secrets; environment capture must use an allowlist.
4. A captured digest is not a verified digest. A separate verifier must recompute it.
5. Reproduction is a separately recorded run with a new ID and an explicit comparison policy. Matching hashes identify bytes; they do not prove scientific correctness.
6. A Git SHA is a source reference, not proof that the worktree was clean or that a command ran. A manifest is self-reported unless independently checked.
7. Formal validation remains distinct. Only the authoritative `collatz-lean/` project and successful Lean validation can support formal-proof status under the existing proof contract.

## 6. Lifecycle and storage

- One manifest per invocation; never reuse a run ID for a retry.
- Failed and interrupted runs may be retained with explicit status. If a process is terminated before finalization, an incomplete/partial record may be retained; missing completion fields are not success.
- Write manifests atomically (temporary file then rename) after capturing final outcome and output digests.
- Proposed path: `data/runs/<run_id>/manifest.json`. Large outputs remain separately stored and referenced by path/URI plus digest.
- Retention duration, artifact hosting, and whether all run manifests are tracked remain operational policies to settle before producer rollout.
- Do not commit transient caches or secrets merely because they are mentioned by a manifest.

## 7. Rollout boundaries

**Phase P — design:** completed.

**Phase 1 — schema and synthetic validation:** completed. Added v1.1.0, synthetic positive/negative tests, and documentation. No producer integration.

**Phase 2 — writer/verifier:** not started. Requires separate architecture/dependency review; synthetic fixtures only.

**Phase 3 — pilot:** not started. Select one low-risk deterministic experiment after input/output review. Emit a new run record without overwriting historical outputs.

**Phase 4 — opt-in expansion:** not started. Do not force a common runner onto heterogeneous experiment families.

At every phase, preserve existing experiment commands, output formats, seeds, caches, and evidence semantics unless a separate reviewed change explicitly addresses them.

## 8. Explicit non-goals

- No retroactive conversion or rewriting of historical JSON, text captures, certificates, checkpoints, or reports.
- No automatic execution of the 80-file experiment corpus.
- No claim that a schema-valid manifest is authentic, that a checksum proves correctness, or that reproducibility implies a theorem.
- No migration of the Track B cache or runtime checkpoint format.
- No changes to theorem statements, assumptions, axioms, research claims, or proof status.
