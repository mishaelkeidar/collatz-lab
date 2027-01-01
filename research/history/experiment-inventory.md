# Experiment subsystem inventory (architecture migration)

Status: source inventory checkpoint; no experiment source or research artifact has been moved or edited.
Branch: `architecture/target-directory-structure`.

## Scope and counts

The repository contains 80 primary experiment programs:

- Root: 9 Python programs.
- Track A: 27 files (25 Python, 2 C).
- Track B: 30 Python programs.
- Track C: 14 Python programs.

The inventory below is based on reading the source files and checking repository-level references. It is a migration boundary document, not a claim that every experiment has been independently re-executed.

## Ownership and preservation rules

1. Keep `experiments/` as the canonical location for dated, track-specific research programs until every import, invocation, input, output, and document reference has been audited.
2. Preserve track grouping, filenames, CLI behavior, random seeds, exact-arithmetic behavior, numerical precision, compiler flags, and report/data destinations.
3. Treat each experiment and its corresponding report, proof notes, and recorded evidence as a linked research record. Do not upgrade a computational result into a proof.
4. Move only genuinely reusable, stable infrastructure into `core/experiments/`. Candidate shared code must be demonstrated by actual repeated implementations and have a compatibility plan.
5. Keep C compilation and optional solver/scientific dependencies explicit. Do not make these mandatory dependencies of the core mathematical package.
6. Preserve all generated and historical artifacts, including data snapshots and temporary certificate workflows.

## Root experiments

| File | Observed profile / migration note |
|---|---|
| `experiments/adversarial_fingerprint_2026-12-29.py` | Exact/combinatorial fingerprint analysis; standard library. |
| `experiments/adversarial_memory_2026-12-29.py` | Statistical/entropy analysis; NumPy. |
| `experiments/adversarial_tail_2026-12-29.py` | Numerical tail-model analysis; NumPy and SciPy. |
| `experiments/cegis_potential.py` | CEGIS/optimization experiment; NumPy and SciPy `linprog`; writes `data/cegis_potential_results.json`. |
| `experiments/cyclic_experiment.py` | Exact rational cyclic-system experiment; standard library `Fraction`. |
| `experiments/fourier_test_2026-12-30.py` | Finite Fourier/statistical experiment; NumPy. |
| `experiments/residue_descent.py` | Symbolic residue/descent calculation; standard library. |
| `experiments/synthesis_trackB_check_2026-12-30.py` | Exact and floating-point synthesis checks; standard library. |
| `experiments/synthesis_trackC_check_2026-12-30.py` | Exact finite checks; standard library. |

## Track A

| File | Observed profile / migration note |
|---|---|
| `trackA_2026-12-29_2000.py` | Exact rational plus high-precision mpmath. |
| `trackA_2026-12-29_explore.py` | NumPy/SciPy sparse and optimization experiment. |
| `trackA_2026-12-29_extra10.py` | Python/C hybrid; compiles temporary C source with `cc -O3 -march=native`. |
| `trackA_2026-12-29_extra4.py` | Exact rational and mpmath. |
| `trackA_2026-12-29_extra5.py` | Exact rational and mpmath; report-linked derivation. |
| `trackA_2026-12-29_extra6.py` | Exact rational and mpmath; report-linked derivation. |
| `trackA_binary_2026-12-29.py` | Binary/statistical analysis; standard library. |
| `trackA_bitmetrics_2026-12-29.py` | Bit metrics/statistical experiment; NumPy. |
| `trackA_carry_2026-12-30.py` | Carry/state combinatorics; standard library. |
| `trackA_cf.py` | Continued-fraction/high-precision calculations; mpmath. |
| `trackA_coalescence_2026-12-29.c` | Native C computational experiment; preserve as a research source file. |
| `trackA_coalescence_checks_2026-12-29.py` | Independent Python checks; standard library. |
| `trackA_continuation_2026-12-30.py` | Exact rational continuation; standard library. |
| `trackA_cycle_extend.c` | Native C cycle-extension experiment. |
| `trackA_deepen_2026-12-30.py` | Numerical optimization; NumPy/SciPy. |
| `trackA_fingerprint_2026-12-29.py` | Combinatorial/statistical fingerprint experiment; standard library. |
| `trackA_kq93_2026-12-30_night.py` | Reproducibility/audit calculations; exact rational, deterministic/random utilities. |
| `trackA_kq_2026-12-30.py` | Kq exact/combinatorial experiment; standard library. |
| `trackA_kqrepro_2026-12-30.py` | Kq reproducibility; exact rational, seeded random and timing utilities. |
| `trackA_m93chain_2026-12-30_1400.py` | Exact/high-precision chain calculation; mpmath. |
| `trackA_rigorous_2026-12-29_am.py` | Exact rational and interval/high-precision calculations; mpmath. |
| `trackA_rigorous_2026-12-29_extra.py` | Exact rational follow-up. |
| `trackA_rotation_2026-12-29.py` | Exact combinatorics; optional SymPy matrix normal-form path. |
| `trackA_signature_2026-12-30.py` | Exact rational signature enumeration. |
| `trackA_twindow93_2026-12-30_extra_eve.py` | Exact rational and randomized finite audit. |
| `trackA_twindow93_audit_2026-12-30_2000.py` | Exact rational and randomized audit. |
| `trackA_untried16_2026-12-30.py` | Exact combinatorics; SymPy. |

## Track B

| File | Observed profile / migration note |
|---|---|
| `trackB_2026-12-29_1400.py` | Numerical analysis; mpmath, NumPy, SciPy. |
| `trackB_2026-12-29_2000.py` | Mixed exact/numerical optimization; NumPy/SciPy; writes `data/trackB_2026-12-29_2000_results.json`. |
| `trackB_2026-12-29_explore.py` | Numerical exploration; NumPy. |
| `trackB_2026-12-29_extra10.py` | Python/C hybrid; compiles temporary C source with `cc -O3`. |
| `trackB_2026-12-29_extra11.py` | Numerical/special-function analysis; NumPy/SciPy/mpmath. |
| `trackB_2026-12-29_extra6.py` | Numerical/special-function analysis; NumPy/SciPy/mpmath. |
| `trackB_2026-12-29_extra7.py` | Numerical/special-function analysis; NumPy/SciPy/mpmath. |
| `trackB_2026-12-29_midday.py` | Numerical follow-up; reads another Track B source file. |
| `trackB_2026-12-29_midday2.py` | Numerical/combinatorial follow-up; NumPy/SciPy. |
| `trackB_bitruns_2026-12-29.py` | Exact/combinatorial bit-run analysis; standard library. |
| `trackB_boundaries_2026-12-29.py` | Exact and statistical boundary analysis; NumPy. |
| `trackB_bridge_2026-12-30_0800.py` | Exact rational bridge calculation. |
| `trackB_c2_2026-12-29_extra4.py` | Numerical/special-function analysis; NumPy/SciPy/mpmath. |
| `trackB_correction_2026-12-29_extra3.py` | Numerical/special-function correction; NumPy/SciPy/mpmath. |
| `trackB_deepen_2026-12-30.py` | Numerical asymptotic/probability calculation; standard library math. |
| `trackB_dp_2026-12-29_extra5.py` | Numerical dynamic-programming/special-function analysis; NumPy/SciPy/mpmath. |
| `trackB_ell1branch_2026-12-30_extra_eve.py` | Exact rational branch calculation. |
| `trackB_ell1branch_audit_2026-12-30_2000.py` | Exact rational and finite randomized audit. |
| `trackB_extra5chains_2026-12-30.py` | Exact/high-precision chain calculation; writes a Lean text fragment under `/tmp`. |
| `trackB_memory_2026-12-29.py` | Statistical/memory experiment; NumPy; writes `data/trackB_memory_2026-12-29_results.json`. |
| `trackB_neverbelow_2026-12-30_1400.py` | Python/C hybrid; compiles temporary C source with `cc -O3 -march=native`. |
| `trackB_run2run.py` | Run-to-run statistical analysis; NumPy. |
| `trackB_runs.py` | Run statistics; standard library. |
| `trackB_signature_2026-12-30.py` | Exact/combinatorial signature analysis; NumPy. |
| `trackB_smt_2026-12-30.py` | SMT experiment; Z3 and optional cvc5, with subprocess execution. |
| `trackB_state_discontinuity_2026-12-30.py` | Exact rational state-discontinuity analysis. |
| `trackB_tail_2026-12-29_extra.py` | Numerical tail analysis; NumPy/SciPy/mpmath. |
| `trackB_tau_2026-12-29_extra2.py` | Numerical tail/dynamic-programming analysis; NumPy/SciPy. |
| `trackB_transition_graph_2026-12-29.py` | Exact transition-graph experiment; optional NumPy. |
| `trackB_untried16_2026-12-30.py` | Exact combinatorial graph experiment; writes a generated Markdown output via `Path.write_text`. |

## Track C

| File | Observed profile / migration note |
|---|---|
| `trackC_2026-12-29_explore.py` | Sparse numerical exploration; NumPy/SciPy. |
| `trackC_2026-12-29_extra10.py` | Exact rational; optional mpmath high precision. |
| `trackC_automaton_2026-12-30.py` | Exact finite automaton/combinatorial calculation; report-linked. |
| `trackC_bitlaw_2026-12-29.py` | Numerical/optimization experiment; NumPy/SciPy; writes `data/trackC_bitlaw_2026-12-29_results.json`. |
| `trackC_compression_2026-12-29.py` | Compression/statistical experiment; NumPy and standard library. |
| `trackC_cycle_bound_certificate.py` | Exact rational finite certificate; paired with a report that contains the analytic argument. |
| `trackC_deepen_2026-12-30.py` | Exact rational plus NumPy finite calculation. |
| `trackC_entropy_2026-12-29.py` | Statistical entropy experiment; standard library. |
| `trackC_escape_2026-12-30.py` | Exact rational cylinder calculation. |
| `trackC_extra5audit_2026-12-30.py` | Exact rational/high-precision mpmath audit. |
| `trackC_papercomp93_2026-12-30_night.py` | Exact rational paper-composition calculation. |
| `trackC_signature_2026-12-30.py` | Exact rational signature calculation. |
| `trackC_untried16_2026-12-30.py` | Exact combinatorial calculation. |
| `trackC_wcaudit_2026-12-30.py` | Exact rational cylinder audit. |

## Cross-references and integration findings

- `proof_notes.md` contains extensive dated references to experiment paths and uses their outputs as computational evidence. Its references are part of the research record and must be updated atomically if any path ever changes.
- Root `REFERENCES.md` points to dated Track A/B reports; those reports and their experiment counterparts form linked research history.
- `scripts/README.md` explicitly says scripts under `experiments/` are not covered by the current CI gates. Therefore, moving them without first adding targeted validation would reduce protection.
- `.github/workflows/ci.yml` does not directly invoke the experiment corpus as a general suite. Separate workflows and research scripts have their own roles; do not silently add heavy optional solver/scientific packages to baseline CI.
- Existing generated outputs include at least `data/cegis_potential_results.json`, `data/trackB_2026-12-29_2000_results.json`, `data/trackB_memory_2026-12-29_results.json`, `data/trackC_bitlaw_2026-12-29_results.json`, and `data/cyclic_experiment_results.txt`. Preserve their locations and contents.
- Several programs compile C at runtime using `cc`; some use `-march=native`. This is environment-sensitive and must remain isolated from portable core imports.
- Optional scientific/solver dependencies observed across the corpus include NumPy, SciPy, mpmath, SymPy, Z3, and cvc5. Exact-rational scripts should not inherit these dependencies merely because they share a track directory.

## Migration decision

No shared experiment implementation has yet been proven safe to relocate. The corpus is predominantly dated, self-contained research code with different numerical assumptions, dependencies, and report pairings. The next step is a reference and execution-contract audit (CLI arguments, working-directory assumptions, file reads/writes, random seeds, subprocess/compiler use, workflow and documentation references). Only after that audit should a shared helper be extracted, if a true repeated abstraction is found.

This inventory does not authorize moving, deleting, renaming, or rewriting any research source or artifact.
