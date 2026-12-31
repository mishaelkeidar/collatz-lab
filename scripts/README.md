# scripts/ — project gates

| Script | Purpose | Runtime / requirements |
|---|---|---|
| `ci_self_test.py` | Dependency-free self-tests for the proof-token scanner, Lean performance scanner, and warning parser. | Seconds; Python standard library only. |
| `check_proof_integrity.py` | Scans Lean sources for forbidden proof escapes and checks the axiom footprint of nine headline theorems with `#print axioms`. Requires a successful Lean build for the axiom check; `--skip-lean` runs the token scan only. | Seconds for token scan; theorem check depends on imports. |
| `lean_perf_guard.py` | Flags high-risk Lean constructs before compilation; optional controlled build mode has time and memory guards. | Static scan is fast; controlled build requires elan/Lake. |
| `lean_warnings.py` | Parses Lean build/lint warnings, deduplicates them, compares them with the reviewed baseline, and can write an audit report. | Requires a captured Lean log for `--log`; CI uses `--check --report`. |
| `regression_checks.py` | Checks known Collatz examples, re-verifies the two checkpoint record holders, and compares a fresh C search through 10^6 against an independent Python scan. The real checkpoint is never modified. | Python plus a C compiler; temporary output only. |

## CI execution

`.github/workflows/ci.yml` runs two ordered jobs:

1. Python preflight: syntax compilation, CI guard self-tests, Lean compile-risk scan, and regression checks.
2. Lean build: installs the versioned Elan release after SHA-256 verification, follows the pinned `lean-toolchain` and `lake-manifest.json`, builds Lean, checks warning regressions, and audits proof integrity/axioms.

The workflow uses read-only repository permissions, Node 24-compatible third-party Actions pinned to full commit SHAs, per-ref concurrency cancellation, explicit job timeouts, and a short-lived diagnostics artifact. It does not commit, push, or alter research data.

Run the fast local gates with:

```sh
python3 -m compileall -q scripts src
python3 scripts/ci_self_test.py
python3 scripts/lean_perf_guard.py --check
python3 scripts/regression_checks.py
```

Then run the Lean gates after installing the pinned toolchain:

```sh
cd collatz-lean
lake exe cache get
lake build
cd ..
python3 scripts/lean_warnings.py --log /path/to/lean-build.log --check --report
python3 scripts/check_proof_integrity.py
```
