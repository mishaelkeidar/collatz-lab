# Experiment execution-contract audit

Status: static source-level audit checkpoint; no experiment source, output, report, proof note, or data artifact was changed.
Branch: `architecture/target-directory-structure`.
Audited revision: `7ef78c5a59f4e0805e7048aac623d01e76595aca`.

## Scope and method

All 80 source files under `experiments/` (78 Python and 2 C) were fetched from the audited branch and scanned for imports, entry points and argument parsing, file operations, random-number use/seeds, and subprocess/compiler/solver use. This is a source-level static inventory, not a claim that all 80 programs have been executed or that every indirect file access has been resolved. No files were run as part of this audit.

## Findings that affect architecture

### 1. The corpus has no demonstrated common execution contract

The programs are a mixture of:
- standalone scripts with no argument parser;
- scripts exposing `main()` but relying on module-level constants;
- scripts reading positional values directly from `sys.argv`;
- one script using `argparse` with `--rounds` and `--quick`;
- C programs with their own positional command-line interface.

Consequently, adding one generic runner or relocating the scripts behind a common package interface would change assumptions unless each invocation is separately preserved.

### 2. Relative paths and generated outputs are material contracts

Observed explicit output behavior includes:
- `experiments/cegis_potential.py` writes `data/cegis_potential_results.json`;
- `experiments/track-b/trackB_2026-12-29_2000.py` writes `data/trackB_2026-12-29_2000_results.json` relative to its script location;
- `experiments/track-b/trackB_memory_2026-12-29.py` writes `data/trackB_memory_2026-12-29_results.json` relative to its script location;
- `experiments/track-c/trackC_bitlaw_2026-12-29.py` writes `data/trackC_bitlaw_2026-12-29_results.json` relative to its script location;
- `experiments/track-b/trackB_untried16_2026-12-30.py` writes a generated Markdown report under `reports/track-b`;
- `experiments/track-b/trackB_extra5chains_2026-12-30.py` writes a temporary Lean text fragment under `/tmp`;
- `experiments/track-b/trackB_2026-12-29_midday.py` reads a sibling Track B source file and creates a NumPy archive.

The path behavior is not uniform: some paths are anchored to `__file__`, while other files use literal relative or temporary paths. Preserve this distinction until every call site and working-directory assumption is explicitly tested.

### 3. Randomness is often intentionally deterministic

Many programs instantiate seeded `random.Random` or `numpy.random.default_rng` generators. Seeds include fixed dated values and experiment-specific values (including 1, 2, 7, 93, 999, 12345, and 20261229/20261230). A few programs use module-level `random.seed`. These seeds are part of reproducibility and must not be centralized, normalized, or changed as a refactor side effect.

### 4. Native compilation and solver subprocesses are isolated concerns

Observed native C compilation includes:
- Track A `trackA_2026-12-29_extra10.py`: temporary C source, `cc -O3 -march=native`, then executes compiled modes;
- Track B `trackB_2026-12-29_extra10.py`: temporary C source and `cc -O3`;
- Track B `trackB_neverbelow_2026-12-30_1400.py`: temporary C source and `cc -O3 -march=native`.

Track B `trackB_smt_2026-12-30.py` uses Z3 and has optional cvc5 subprocess behavior. These must not become import-time dependencies of `core/` or baseline Python validation. The two C files remain independent research programs and need their own documented compile/run commands if they are ever moved.

### 5. Dependency profiles are intentionally heterogeneous

The source imports include standard-library exact arithmetic (`fractions.Fraction`), NumPy, SciPy, mpmath, SymPy, Z3, and optional cvc5. Some scripts combine exact rational calculations with floating-point or high-precision numerical paths. A shared core package must not acquire the union of these optional dependencies. Exact and numerical implementations must remain separate unless a mathematical equivalence and compatibility test is documented.

## File-level notable execution markers

| Source | Marker requiring preservation |
|---|---|
| `experiments/cegis_potential.py` | argparse options `--rounds` and `--quick`; seeded random pools; JSON output |
| `experiments/cyclic_experiment.py` | module-level seed `20261229`; randomized finite checks |
| `experiments/fourier_test_2026-12-30.py` | seeded Python and NumPy generators |
| `experiments/track-a/trackA_2026-12-29_extra10.py` | temp C compilation with `-march=native` |
| `experiments/track-a/trackA_coalescence_2026-12-29.c` | C CLI `N full|scale [random_pairs]`; deterministic xorshift |
| `experiments/track-a/trackA_kq_2026-12-30.py` | positional `sys.argv` controls |
| `experiments/track-a/trackA_kq93_2026-12-30_night.py` | positional argument handling and multiple seeded controls |
| `experiments/track-b/trackB_2026-12-29_2000.py` | seeded randomized pool; script-relative JSON output |
| `experiments/track-b/trackB_2026-12-29_extra10.py` | positional `n`; temp C compilation |
| `experiments/track-b/trackB_2026-12-29_midday.py` | reads sibling source; creates NumPy archive |
| `experiments/track-b/trackB_extra5chains_2026-12-30.py` | writes temporary Lean fragment to `/tmp` |
| `experiments/track-b/trackB_memory_2026-12-29.py` | seeded NumPy generators; script-relative JSON output |
| `experiments/track-b/trackB_neverbelow_2026-12-30_1400.py` | temp C compilation with `-march=native` |
| `experiments/track-b/trackB_smt_2026-12-30.py` | Z3 seeds; optional cvc5; self-subprocess proof-demo path |
| `experiments/track-b/trackB_untried16_2026-12-30.py` | writes generated Markdown under `reports/track-b` |
| `experiments/track-c/trackC_bitlaw_2026-12-29.py` | seeded random pool; script-relative JSON output |
| `experiments/track-c/trackC_compression_2026-12-29.py` | seeded Python and NumPy random generators |

The remaining source files were also fetched and scanned. Where no marker is listed above, the scan did not identify a high-risk CLI, file-output, or subprocess marker; that does not imply the file is side-effect-free or safe to relocate without review.

## CI and validation boundary

The existing CI does not run the full experiment corpus. Passing the repository CI therefore verifies the current protected checks, not reproducibility of every experiment. Before any experiment move, add targeted validation for the exact affected programs and compare outputs or invariants against the current revision. Do not make optional numerical/SMT dependencies mandatory in the baseline matrix.

## Architecture decision

No common runner, shared random utility, numerical abstraction, or experiment base class is justified by this audit. The repeated use of standard-library and third-party primitives is not evidence of a stable shared abstraction: call signatures, precision choices, seeds, output destinations, and runtime requirements differ.

Keep the 80 programs in `experiments/`. Keep `core/experiments/` reserved for a future helper only if repeated source implementations are demonstrated and the helper can be tested independently without importing optional solver/scientific packages. Do not move the two C sources or any dated research program as part of this phase.

## Remaining work before source migration

1. Manually resolve each script's full CLI contract, working-directory assumptions, inputs, outputs, and import-time side effects (including dynamic path construction not captured by simple text patterns).
2. Complete repository-wide reference mapping for every experiment filename across proof notes, reports, docs, scripts, workflows, and tests; update references atomically if a move is later approved.
3. Establish reproducibility baselines for the programs selected for any future move, including exact outputs where deterministic and documented tolerances where numerical.
4. Only then propose a narrowly scoped shared helper or migration. If no repeated abstraction is found, leave the source corpus in place.

This audit is a migration-safety checkpoint, not authorization to move, rename, delete, or rewrite research sources or artifacts.
