# Run manifest writer, verifier, and opt-in experiment runner

The v1.1.0 RunManifest tooling is split into two layers.

## Low-level manifest I/O

The opt-in `scripts/run_manifest.py` module provides the shared I/O boundary:

- `artifact_reference(...)` hashes bytes from a repository-local regular file and records normalized path, SHA-256, and byte size.
- `external_artifact_reference(...)` records an absolute external URI and caller-supplied digest/size. It does not fetch or authenticate remote content.
- `write_manifest(...)` validates against the v1.1.0 schema, rechecks local artifact digests, and atomically creates `data/runs/<run_id>/manifest.json`. It refuses to overwrite an existing run ID.
- `verify_manifest(...)` validates schema and recomputes SHA-256 and byte size for local input/output references. External references are explicitly reported as not checked.
- Verification CLI: `python3 scripts/run_manifest.py verify data/runs/<uuid>/manifest.json`.

## Higher-level experiment runner

The tooling requires the pinned JSON Schema validator used by CI: install it locally with `python3 -m pip install 'jsonschema[format]==4.23.0'` if it is not already available.

The opt-in `scripts/run_experiment.py` wrapper executes one explicit argv command and then writes and verifies its run record. It:

1. Captures the full Git commit and a clean/dirty worktree snapshot before creating the new run directory. Dirty snapshots receive a SHA-256 digest covering tracked diff bytes and untracked file paths/content; the diff itself is not embedded.
2. Requires the caller to list repository-relative input files. It hashes those files before execution.
3. Uses `subprocess` with `shell=False`; arguments are passed as an argv array without shell expansion.
4. Captures stdout and stderr separately under `data/runs/<run_id>/`.
5. Records timestamps, exit status (including non-zero failures and launch failures), parameters, optional seed/RNG metadata, caller-supplied dependency versions, runtime/platform details, and explicit limitations.
6. Writes the manifest only after output files are complete, then runs the verifier against all local input/output files. Missing declared outputs are retained as a failed structural validation in the manifest rather than silently treated as success.

Example using the deterministic residue-descent experiment:

```bash
python3 scripts/run_experiment.py \
  --experiment-id residue_descent \
  --input experiments/residue_descent.py \
  --parameters-json '{"k_values":[2,3,4,5,6,8,10,12,16],"max_steps_per_residue":200}' \
  --evidence-class reproducible_computation \
  --limitation "Finite residue-class computation only; this run does not prove the Collatz conjecture." \
  -- python3 experiments/residue_descent.py
```

The runner is opt-in and does not modify experiment source files or existing experiment commands. It does not install dependencies, infer hidden/dynamic inputs, capture arbitrary environment variables, or automatically establish that caller-supplied parameters/dependency versions are complete. Callers must enumerate all relevant input files (including ignored caches and external files copied into the repository) and accurately describe parameters and dependencies. Declare newly created output files with `--output`; existing output paths are rejected before execution to protect historical artifacts. A dirty-tree digest is a snapshot fingerprint, not a recoverable source diff. The runner preserves failed runs, but a hard machine termination can still prevent finalization.

Neither a valid manifest nor matching checksums authenticate execution or establish scientific or mathematical correctness. Formal proof status remains governed by the separate proof contracts and authoritative Lean validation.
