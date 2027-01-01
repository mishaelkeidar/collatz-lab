# Experiment subsystem

## Ownership boundary

This directory is the target home for **reusable experiment infrastructure**:
shared runners, parameter handling, deterministic execution helpers, and
interfaces that are imported by more than one experiment.

It is not a reason to flatten or rewrite the existing research corpus. The
dated programs under the repository-root `experiments/` tree are primary
research artifacts. Preserve their filenames, track grouping, outputs,
comments, and historical behavior during structural migration.

## Source inventory baseline

Inventory inspected on 2027-01-01 at architecture branch commit
`85d460ce642779543e64f989bf34ff441cc3e4f0`:

- 9 top-level Python experiment programs.
- Track A: 27 files (including 2 C programs).
- Track B: 30 files.
- Track C: 14 files.
- Existing experiment corpus total: 80 files.

The corpus is heterogeneous. Representative inspected programs include
`cyclic_experiment.py`, `residue_descent.py`, `cegis_potential.py`,
Track A's K=q and 93-window audits, Track B's ell=1 and state-discontinuity
audits, and Track C's cycle-bound certificate and audit. Some programs are
self-contained exact-arithmetic experiments; others use numerical
dependencies, randomized/adversarial pools, or produce reports and data
artifacts.

## Migration rules

1. Keep `experiments/` as the canonical source location until a complete
   producer/consumer, import, CLI, and output-path inventory is recorded.
2. Do not move dated Track A/B/C research scripts merely to make the tree
   look uniform. They are research history, not automatically reusable
   library modules.
3. Move a shared helper here only after identifying all consumers and adding
   compatibility coverage for existing invocation paths.
4. Preserve repository-root output contracts such as `data/` and
   `reports/`; do not redirect or regenerate historical artifacts as part
   of a path-only migration.
5. Keep computational results distinct from proofs. A successful finite
   search or certificate remains bounded by its stated search range and
   assumptions.
6. Before any source move, test direct script execution from the repository
   root and from a different working directory, imports, CLI arguments,
   deterministic seeds, and output locations.

## Next migration gate

The next increment must complete a file-by-file path and dependency map for
all 80 files, including C compilation commands, generated artifacts,
external inputs, and references from workflows, docs, and tests. Only then
select one small, genuinely shared component for relocation. No research
program or data artifact is moved in this inventory increment.
