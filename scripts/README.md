# scripts/ — project gates and utilities

| Script | What it does | Runtime |
|---|---|---|
| `check_proof_integrity.py` | Scans Lean sources for prohibited proof tokens and checks the axiom footprints of headline theorems. `--skip-lean` runs the source scan only. | Seconds for source scan; theorem checks depend on the built Lean library. |
| `regression_checks.py` | Runs known-example regressions, verifies checkpoint record holders, and cross-checks the C search implementation against Python. | About 10 seconds on the documented environment. |
| `run_manifest.py` | Creates and verifies RunManifest v1.1.0 records, including local artifact digests. | Depends on artifact sizes. |
| `run_experiment.py` | Opt-in wrapper for one explicit command; captures stdout/stderr, Git provenance, parameters and environment, then writes and verifies a RunManifest. | Depends on the selected command. |

The project gates are wired into `.github/workflows/ci.yml`. The heterogeneous experiment corpus is not automatically run by these gates.

## Run provenance (opt-in)

The low-level writer/verifier and higher-level experiment runner are documented in [RunManifest tooling](../research/contracts/run-manifest-io.md).

Example:

```bash
python3 scripts/run_experiment.py \
  --experiment-id residue_descent \
  --input experiments/residue_descent.py \
  --parameters-json '{"k_values":[2,3,4,5,6,8,10,12,16],"max_steps_per_residue":200}' \
  --evidence-class reproducible_computation \
  --limitation "Finite residue-class computation only; this run does not prove the Collatz conjecture." \
  -- python3 experiments/residue_descent.py
```

The wrapper is deliberately opt-in. It does not edit experiment source code, install dependencies, infer dynamic inputs, or migrate historical outputs. List every relevant input with `--input`; supply parameter and dependency metadata explicitly. It records non-zero exits and launch failures as run records. A hard process/runner termination may still prevent finalization.

A successful process exit and verified artifact hashes are execution/provenance facts only. They do not establish scientific correctness or a mathematical proof.
