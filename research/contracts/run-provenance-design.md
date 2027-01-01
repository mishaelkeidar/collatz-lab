# Run provenance contract design (proposal)

**Status:** design checkpoint only; not yet a normative schema or an execution requirement.
**Compatibility:** preserves the existing `run-manifest.schema.json` v1.0.0 and all historical result files.

## 1. Objective

Give every newly recorded experiment, search, verification, formal build, or benchmark run a stable identity and enough captured information to trace:

`code + command + parameters + inputs + environment -> outputs`

The manifest is a provenance record, not a claim that the computation is correct, reproducible, scientifically meaningful, or a mathematical proof.

## 2. Compatibility strategy

- Keep `run-manifest.schema.json` v1.0.0 unchanged. Existing records remain valid under their original contract.
- If this design is approved, introduce a separately named `run-manifest-1.1.0.schema.json` (or the repository's agreed versioned naming convention) rather than silently tightening v1.0.0.
- New manifests reference `schema_version: 1.1.0`; old manifests and historical result artifacts are not migrated in bulk.
- Existing `ExperimentResult.run_id` remains the join key. A result record may reference a manifest, but a result without a manifest is not retroactively invalidated.
- No experiment is executed and no existing data artifact is rewritten as part of this design checkpoint.

## 3. Proposed manifest shape

The following is a field-level design, not yet a JSON Schema.

| Area | Proposed fields | Contract intent |
|---|---|---|
| Identity | `schema_version`, `run_id`, `run_kind`, `experiment_id` | Unique run identity (UUID), run category, and stable experiment identifier. A run ID identifies an invocation; it is not a content hash. |
| Source | `code_revision`, `working_tree` | Full Git commit SHA; whether the tree was clean; if dirty, a captured patch/diff digest and explicit non-clean state. A dirty run must never be represented as a clean commit run. |
| Invocation | `command.argv`, `command.cwd`, `command.shell` | Exact argument vector and working directory. Prefer argv over a reconstructed shell string. Record shell use only when it materially affects execution. |
| Timing/outcome | `started_at`, `finished_at`, `execution_status`, `exit_code` | UTC RFC 3339 timestamps and process outcome. Interrupted/unknown is distinct from failed or completed. |
| Parameters | `parameters`, `seed`, `rng` | JSON parameters, explicit seed (including null when not applicable), and RNG implementation/version where relevant. |
| Inputs | `inputs[]` | Repository-relative path or stable external reference, role, SHA-256, and byte size. Capture only actual inputs, not every file in the repository. |
| Environment | `environment.platform`, `architecture`, `runtime`, `toolchain`, `dependencies` | OS/platform, architecture, language/runtime, compiler/solver/tool versions, and pinned dependency versions where available. |
| Outputs | `outputs[]` | Artifact path/reference, role, SHA-256, byte size, and media type. Output hashes identify bytes; they do not validate their meaning. |
| Validation | `validation.level`, `checks[]` | What was actually checked: manifest shape, output digest, replay/reproduction, or formal checker. Each check names method/tool, revision, and result. Omitted checks are not implied. |
| Interpretation | `evidence_class`, `limitations[]` | Optional evidence classification and explicit limitations. Must remain separate from execution status and validation level. |

### Required-field policy

The eventual schema should require identity, run kind, source revision, start time, command, parameters, environment, and explicit input/output arrays (which may be empty). Completion time, exit code, seed, RNG, and individual validation checks may be absent when genuinely unavailable, but absence must not be silently interpreted as success.

For an unclean working tree, require an explicit dirty flag and a digest/reference to the captured diff. If the diff itself is unavailable, record that provenance limitation; do not claim the commit SHA alone fully identifies the executed source.

## 4. Integrity and verification rules

1. Use SHA-256 for input/output byte digests and record byte length. Hashes must be computed from the actual bytes, not copied from a report.
2. Paths inside the repository are repository-relative, normalized, and must not escape the repository root. External inputs/outputs need an explicit URI/reference and must not be disguised as repository paths.
3. Record the exact executable argument vector and working directory. Do not store credentials, access tokens, private environment variables, or secrets. Environment capture must use an allowlist.
4. A manifest writer may report that a digest was captured. A separate verifier must recompute it before the status can be called digest-verified.
5. Reproduction verification requires a separately recorded replay with its own run ID and comparison policy. Matching hashes are strong artifact identity evidence, not proof of scientific correctness.
6. A Git SHA is a source reference, not proof that the worktree was clean or that the recorded command actually ran. CI/review can validate reachable revisions and available evidence, but the manifest alone is self-reported data.
7. Formal validation is a distinct check. Only the authoritative `collatz-lean/` project and a successful Lean validation record can support a formal-proof status under the existing proof contract. A successful experiment, digest check, or replay cannot do so.

## 5. Lifecycle and storage proposal

- One manifest per invocation; never reuse a run ID for a retry.
- A retry or replay gets a new run ID and may refer to the prior run through an explicit relation such as `retry_of` or `reproduces_run_id`.
- Write manifests atomically (temporary file then rename) after capturing the final process outcome and output digests. If a process is killed before finalization, a partial manifest may be retained with an explicit incomplete state.
- Proposed location: `data/runs/<run_id>/manifest.json`, subject to a later retention/size decision. Large outputs should be stored separately and referenced by path/URI plus digest; do not duplicate large artifacts inside manifests.
- Do not commit transient caches or secrets merely because they are mentioned in a manifest.
- Define retention, external artifact hosting, and whether manifests are tracked before enabling writers across the experiment corpus.

## 6. Rollout boundaries

**Phase P (this document):** design and compatibility review only.

**Phase 1:** add a new versioned schema, synthetic valid/invalid examples, validator coverage, and documentation. Do not wire producers yet.

**Phase 2:** implement a small shared manifest writer/verifier in an appropriate stable location after reviewing dependencies and architecture boundaries. Exercise it only with synthetic fixtures.

**Phase 3:** pilot one low-risk, deterministic experiment selected after reviewing its inputs and outputs. Emit a new run record without overwriting its historical output. Validate hashes and provenance fields.

**Phase 4:** expand opt-in adoption to other experiment families. Do not force one common runner where CLI/runtime contracts differ.

At every phase, preserve existing experiment commands, output formats, seeds, caches, and evidence semantics unless a separate reviewed change explicitly addresses them.

## 7. Explicit non-goals

- No retroactive conversion or rewriting of historical JSON, text captures, certificates, checkpoints, or reports.
- No automatic execution of the 80-file experiment corpus.
- No claim that a schema-valid manifest is authentic, that a checksum proves correctness, or that reproducibility implies a theorem.
- No migration of the Track B cache or runtime checkpoint format.
- No changes to theorem statements, assumptions, axioms, research claims, or proof status.

## 8. Decisions required before implementation

1. Confirm UUID run IDs and the proposed `data/runs/<run_id>/manifest.json` storage layout.
2. Decide whether manifests for failed/interrupted runs are retained and how partial records are finalized.
3. Decide how external inputs/outputs are referenced and whether artifact hosting is in scope.
4. Decide whether the dirty-tree diff is embedded, stored as a separate artifact, or represented only by digest plus an explicitly unresolved source snapshot.
5. Decide the minimum validation vocabulary and the retention policy before adding producer integration.

**Recommendation:** approve the field model and compatibility boundary first. Do not create the v1.1.0 schema or shared writer until the five storage/operational decisions above are settled.
