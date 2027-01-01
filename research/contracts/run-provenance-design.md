# Run provenance contract design

**Status:** Phase 1 schema, Phase 2 writer/verifier, and the Phase 3 deterministic pilot plus reusable opt-in runner are implemented. CI passed on Ubuntu 24.04, Windows 2025, and macOS 15; repository gates, Lean validation, and the required-lanes gate all passed. Broad experiment adoption remains inactive.
**Compatibility:** preserves the existing `run-manifest.schema.json` v1.0.0 and all historical result files.

## 1. Objective

Give newly recorded experiment, search, verification, formal-build, or benchmark runs a stable identity and enough captured information to trace:

`code + command + parameters + inputs + environment -> outputs`

A manifest is a provenance record, not a claim that a computation is correct, reproducible, scientifically meaningful, or a mathematical proof.

## 2. Decisions adopted for v1.1.0

- Run IDs are UUID v4 values. A run ID identifies one invocation; it is not a content hash.
- New tracked manifests are stored at `data/runs/<run_id>/manifest.json`.
- Failed, interrupted, partial, invalid, inconclusive, and unknown runs are representable. A retry/replay gets a new run ID.
- External artifacts are represented by URI plus SHA-256 and byte size. Repository artifacts use normalized repository-relative paths plus SHA-256 and byte size.
- A dirty worktree is explicit and includes a diff digest or URI. The current runner computes a digest over tracked diff bytes and untracked file paths/content; it does not embed the diff itself.
- Validation kinds are separate: structural, checksum, replay, formal. A check marked `passed` records only that check; it does not upgrade execution status or evidence class.

## 3. Compatibility strategy

- Keep `run-manifest.schema.json` v1.0.0 unchanged.
- Use the separately versioned `run-manifest-1.1.0.schema.json`; new records identify `schema_version: 1.1.0`.
- Existing `ExperimentResult.run_id` remains the join key. Results without manifests are not retroactively invalidated.
- No existing experiment source or historical output is modified by the runner.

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

## 5. Integrity and verification rules

1. SHA-256 and byte length are computed from actual bytes, not copied from a report.
2. Repository paths are relative and may not escape the repository root. External artifacts use explicit URIs.
3. The runner records an explicit argv array and repository-relative working directory, and uses `shell=False`. It does not capture arbitrary environment variables or secrets.
4. The caller must enumerate relevant input files and supply parameter/dependency metadata accurately; hidden dynamic inputs cannot be inferred reliably.
5. A captured digest is not a verified digest. The verifier recomputes local artifact digests.
6. A Git SHA is a source reference, not proof that a command ran. A manifest is self-reported unless independently checked.
7. Formal validation remains distinct. Only the authoritative `collatz-lean/` project and successful Lean validation can support formal-proof status under the existing proof contract.

## 6. Lifecycle and storage

- One manifest per invocation; never reuse a run ID for a retry.
- The opt-in runner preserves normal non-zero exits and launch failures with stdout/stderr and explicit status. A hard machine/runner termination can still prevent finalization.
- Output streams are stored under `data/runs/<run_id>/`; callers may declare additional new output files, which are hashed after execution. Existing declared output paths are rejected to protect historical artifacts; missing declared outputs are recorded as failed structural validation. Manifest creation occurs after captured output files are closed.
- The writer atomically creates the manifest and refuses to overwrite an existing run ID.
- Large outputs remain separately stored and referenced by path/URI plus digest.
- Retention duration and whether every future run record should be committed remain operational policies for a later phase.
- Do not commit transient caches or secrets merely because they are mentioned by a manifest.

## 7. Rollout boundaries

**Phase P — design:** completed.

**Phase 1 — schema and synthetic validation:** completed. Added v1.1.0, synthetic positive/negative tests, and documentation. No producer integration.

**Phase 2 — writer/verifier:** completed. Added the opt-in low-level writer/verifier and synthetic-only tests.

**Phase 3 — deterministic pilot and reusable wrapper:** the `residue_descent.py` pilot completed successfully on GitHub Actions with a retained RunManifest and output. The generic opt-in runner is implemented with synthetic tests for clean/dirty worktrees, successful and failed commands, launch failures, declared outputs, overwrite protection, path safety, and direct CLI invocation. CI run `53113308111` passed on Ubuntu 24.04, Windows 2025, and macOS 15; repository gates, Lean build/theorem validation, and the required-lanes gate all passed. The experiment itself remains unchanged.

**Phase 4 — opt-in expansion:** not started. Select additional experiments one at a time after reviewing their inputs, outputs, dependencies, randomness, cache behavior, and runtime. Do not force a common runner onto heterogeneous experiment families.

At every phase, preserve existing experiment commands, output formats, seeds, caches, and evidence semantics unless a separate reviewed change explicitly addresses them.

## 8. Explicit non-goals

- No retroactive conversion or rewriting of historical JSON, text captures, certificates, checkpoints, or reports.
- No automatic execution of the 80-file experiment corpus.
- No claim that a schema-valid manifest is authentic, that a checksum proves correctness, or that reproducibility implies a theorem.
- No migration of the Track B cache or runtime checkpoint format.
- No changes to theorem statements, assumptions, axioms, research claims, or proof status.
