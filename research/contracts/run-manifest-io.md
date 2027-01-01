# Run manifest writer and verifier

The opt-in `scripts/run_manifest.py` module provides a small shared I/O boundary for the v1.1.0 schema:

- `artifact_reference(...)` hashes bytes from a repository-local regular file and records normalized path, SHA-256 and byte size.
- `external_artifact_reference(...)` records an absolute external URI and caller-supplied digest/size. It does not fetch or authenticate remote content.
- `write_manifest(...)` validates against the v1.1.0 schema, rechecks local artifact digests, and atomically creates `data/runs/<run_id>/manifest.json`. It refuses to overwrite an existing run ID.
- `verify_manifest(...)` validates schema and recomputes SHA-256 and byte size for local input/output references. External references are explicitly reported as not checked.
- CLI: `python3 scripts/run_manifest.py verify data/runs/<uuid>/manifest.json`.

This is an opt-in utility only. No existing experiment calls it, no experiment is run by it, and no historical output is migrated. It does not capture Git state or command execution automatically; callers must supply those fields accurately. A valid manifest and matching hashes do not authenticate a run or establish scientific or mathematical correctness.
