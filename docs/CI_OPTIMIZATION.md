# CI validation architecture

The required branch-protection check remains **`lean-and-gates`**. It is a final aggregator, not a replacement for the underlying validation: it succeeds only when the repository-integrity lane succeeds and every lane selected by the change-scope policy succeeds.

## Validation lanes

- **Repository integrity — every run:** forbidden-proof-token scan, Lean performance-policy scan, proof-scan coverage test, cleanup safety test, build-guard failure-mode tests, and changed-path policy tests.
- **Python validation — when relevant:** pinned Python runtime, hash-locked dependencies, unit tests, bytecode compilation, and regression checks.
- **Lean validation — when relevant:** pinned Elan/Lean toolchain, Mathlib cache, guarded full build, declaration smoke test, theorem axiom-footprint gate, and warning-baseline gate.

The independent lanes run concurrently.

## Change-scope policy

For pull requests:

- `src/**`, `tests/**`, and `data/**` select Python validation.
- `collatz-lean/**`, `lean/**`, Lean sources under `reports/**`, dependency/toolchain files, CI workflows, and CI/gate scripts select the full Python + Lean matrix.
- `website/**`, `docs/**`, `assets/**`, and Markdown-only changes may skip the Python and Lean lanes; repository-integrity gates still run.
- Unknown or unclassified paths fail closed and select the full matrix.
- A missing base revision or failed diff also selects the full matrix.

Pushes to `main` and manual workflow dispatch always run the full matrix. The workflow is intentionally limited to pushes to `main` plus pull requests, avoiding duplicate branch-push and pull-request runs for the same change.

## Lean build cache

The cache stores only `collatz-lean/.lake/packages` and `collatz-lean/.lake/build`. Its exact key includes the runner OS, pinned Lean toolchain, Lake manifest/configuration, and a fingerprint of all Lean source files. A configuration-scoped restore prefix permits Lake to incrementally rebuild after a Lean source edit while preserving dependency artifacts. An exact cache hit skips the redundant Mathlib cache-fetch command; the guarded `lake build`, smoke test, axiom check, and warning gate still run.

Cache contents are an optimization only. A cache miss falls back to the normal Mathlib cache retrieval and controlled build. No proof, theorem, warning, or integrity gate is weakened or omitted by the cache.

## Required-check invariant

The final `lean-and-gates` aggregator validates that:
1. change-scope detection succeeded and emitted explicit Boolean outputs;
2. repository-integrity gates succeeded;
3. every selected Python/Lean lane succeeded; and
4. an unselected lane is actually skipped, not silently missing or failed.

Do not mark the aggregate check optional or replace it in the `main-protection` ruleset.
