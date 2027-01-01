# scripts/ — project gates and utilities

| Script | What it does | Runtime |
|---|---|---|
| `check_proof_integrity.py` | The sorryAx gate `lake build` alone doesn't provide: (1) scans all Lean sources with comments/strings stripped for `sorry`/`admit`/`axiom` declarations/`native_decide`/`unsafe`/`sorryAx`; (2) runs `#print axioms` on the 9 headline theorems (m_loc ≥ 93/92 chain incl. the Composition93 assembly, verification conversion, Hercher segment bound + Lemma 9) and requires only `propext`/`Classical.choice`/`Quot.sound`. Needs a built project for part 2; `--skip-lean` runs part 1 only. | Seconds (part 1); part 2 dominated by importing the built library. |
| `regression_checks.py` | Known-example regressions: 27→111 steps/peak 9232, longest chain ≤1000 is 871→178, `data/search_checkpoint.txt` record holders re-verified exactly, and `src/search.c` compiled warning-free and cross-checked against Python to 10^6 (temp checkpoint; the real one is untouched). | About 10 seconds. |
| `run_manifest.py` | Creates and verifies RunManifest v1.1.0 records, including local artifact digests. | Depends on artifact sizes. |
| `run_experiment.py` | Opt-in wrapper for one explicit command; captures stdout/stderr, Git provenance, parameters and environment, then writes and verifies a RunManifest. | Depends on the selected command. |

The project gates are wired into `.github/workflows/ci.yml` and exit non-zero on failure. The heterogeneous experiment corpus is not automatically run by these gates.

For Track C / future inventory work: the many `track*.py` experiment scripts under `experiments/` are not all covered by these gates. They have heterogeneous dependencies and some use unseeded randomness; see `reports/ARCHITECTURE_AUDIT_2026-12-30.md` finding 5. Representative reproducible experiments are listed in the root `README.md` ("שחזור" section).

## Run provenance (opt-in)

The tools require the pinned JSON Schema validator: `python3 -m pip install 'jsonschema[format]==4.23.0'` if it is not already installed.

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

The wrapper is deliberately opt-in. It does not edit experiment source code, install dependencies, infer dynamic inputs, or migrate historical outputs. List every relevant input with `--input`, including ignored caches and external files copied into the repository; supply parameter and dependency metadata explicitly. Declare newly created outputs with `--output`; pre-existing output paths are rejected to protect historical artifacts, and missing declared outputs become a failed structural validation. It records non-zero exits and launch failures as run records. A hard process/runner termination may still prevent finalization.

A successful process exit and verified artifact hashes are execution/provenance facts only. They do not establish scientific correctness or a mathematical proof.
