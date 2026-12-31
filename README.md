![Collatz Lab banner](assets/collatz-lab-banner.svg)

# Collatz Lab

**Computational experiments and formal verification around the Collatz conjecture.**

[![CI](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/ci.yml/badge.svg)](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/ci.yml)
[![Website](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/pages.yml/badge.svg)](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/pages.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4-7F52FF?logo=lean)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.37.1-blue)](https://github.com/leanprover-community/mathlib4)

> **Research status:** This repository does not contain a proof of the Collatz conjecture. No single divergent trajectory has been ruled out, and the novelty of the reported results has not been established through a complete literature review.

Collatz Lab is a research workspace for studying the dynamics of the accelerated Collatz map, investigating possible non-trivial cycles, formalizing conditional arguments in Lean 4, and maintaining reproducible computational experiments. Claims are deliberately separated by evidence level: formally verified, proved on paper, finite computation, conditional on cited inputs, or heuristic.

## Explore Collatz Lab

The project has two connected entry points: an approachable interactive explorer and the underlying research record.

| Start here | What you'll find |
|---|---|
| **[Website preview — current development branch](https://htmlpreview.github.io/?https://github.com/mishaelkeidar/collatz-lab/blob/feat/collatz-lab-explorer-foundation/website/index.html)** | View the in-progress interactive site without waiting for a merge (external HTMLPreview service). |\n| **[Website source](https://github.com/mishaelkeidar/collatz-lab/tree/feat/collatz-lab-explorer-foundation/website)** | Browse the current HTML, styles, scripts and claim snapshot. |\n| **[Published website](https://mishaelkeidar.github.io/collatz-lab/)** | Public GitHub Pages site after the website PR is merged and Pages is enabled. |
| **[Research status](STATUS.md)** | The canonical claim ledger, evidence classes, dependencies and mathematical caveats. |
| **[Website architecture](docs/WEBSITE_PRODUCT_SPEC.md)** | Product vision, data contracts, accessibility and delivery roadmap. |
| **[CI workflow](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/ci.yml)** | Required engineering checks and their run history. |

The website is an interface to the documented research, not evidence for the conjecture. Its interactive calculator runs bounded examples locally in the visitor's browser; it does not access research checkpoints or launch repository searches.

---

## Research snapshot

The current claim ledger is maintained in **[STATUS.md](STATUS.md)**. The summary below is not a replacement for its precise hypotheses and caveats.

| Result | Evidence status | Essential qualification |
|---|---|---|
| m_loc ≥ 92 for a non-trivial cycle | Lean-verified, conditional | Depends on cited verification and Simons–de Weger inputs. |
| m_loc ≥ 93 for a non-trivial cycle | Lean-verified, conditional, plus one paper input | The remaining paper input is hTwin92; cited inputs and exact interfaces are documented in STATUS.md. |
| m_loc ≥ 94 | Conditional, not Lean-verified | Depends on finite exhaustive computation, paper arguments, and cited inputs; not established as novel. |
| Selected structural and obstruction results | Mixed: paper proofs / Lean / computation | Each result has its own scope; obstruction of a proof method is not exclusion of divergent trajectories. |
| Search through 10^10 | Finite computation only | A finite search is not a proof of the conjecture. |

Here m_loc is the number of terminating-run blocks in a cycle under the repository's accelerated-map convention. The Lean formalization of the location-level equivalence with the corresponding m-count is recorded in MlocEquivalence.lean; see STATUS.md and REFERENCES.md for the exact convention and qualifications.

**Do not cite a headline bound without reading its assumptions.** In particular, the m_loc ≥ 94 statement is not a Lean theorem, and none of the bounds proves the Collatz conjecture.

## Start here

| File or directory | Purpose |
|---|---|
| [STATUS.md](STATUS.md) | Canonical claim ledger: result, evidence class, dependencies, and caveats. Start here for the current mathematical status. |
| [SYSTEM.md](SYSTEM.md) | Research workflow, session structure, tracks, and integrity rules. |
| [REFERENCES.md](REFERENCES.md) | Sources for cited constants and external computational inputs. |
| [REPRODUCIBILITY.md](REPRODUCIBILITY.md) | Environment, dependencies, experiment inventory, seeds, and expected checks. |
| [proof_notes.md](proof_notes.md) | Chronological research notebook. Read the newest entries first. |
| [next_session_queue.md](next_session_queue.md) | Open questions and proposed next investigations. |
| [reports/](reports/) | Research reports, audits, track notes, and literature triage. |
| [experiments/](experiments/) | Python experiments and verification scripts. |
| [src/](src/) | Core Python/C utilities and computational search code. |
| [collatz-lean/](collatz-lean/) | Lean 4 / Mathlib formalization. |
| [scripts/](scripts/) | Repository integrity, regression, and performance checks. |
| [data/](data/) | Computational outputs and search checkpoints. Treat checkpoints as research state, not as proof certificates. |

## Repository map

- **Track A / B / C** organize complementary research directions and their reports.
- **Lean formalization** captures selected definitions, lemmas, conditional theorems, and checkable certificates.
- **Computational experiments** test finite cases, explore candidate structures, and reproduce specific calculations.
- **Audits and references** record known limitations, dependencies, and literature checks.

The repository distinguishes a theorem proved inside Lean from a theorem whose hypotheses encode external results, a paper argument that has not been formalized, and a finite computation. These categories are not interchangeable.

## Reproduce

Use the versions and pinned dependencies documented in REPRODUCIBILITY.md and requirements.txt.

Typical entry points:

```bash
# Python dependencies
python3 -m pip install -r requirements.txt

# Run the Lean project
cd collatz-lean
lake build
```

Individual experiments may have their own commands, runtime expectations, and output checks. Consult their report or REPRODUCIBILITY.md before running them. Do not run search experiments against the live checkpoint unless the command and output path are explicitly configured for a separate test copy.

For scripts that rely on Python assertions, do not use python -O.

## Continuous integration and website deployment

The repository has a GitHub Actions workflow at .github/workflows/ci.yml. The workflow badge above links to its run history. CI status is an engineering signal about the checks configured in the workflow; it is not evidence for the truth of the Collatz conjecture or for the novelty of a mathematical result.

The static website is packaged and deployed through .github/workflows/pages.yml after changes reach main. The expected public URL is https://mishaelkeidar.github.io/collatz-lab/. GitHub Pages must be configured to use **GitHub Actions** as its build and deployment source before the first deployment can publish successfully.

## Research principles

1. **No overclaiming.** Every result must state whether it is Lean-verified, proved on paper, finitely computed, conditional, or heuristic.
2. **Explicit dependencies.** Cited inputs and paper assumptions must remain visible at theorem boundaries and in the claim ledger.
3. **Reproducibility.** Record commands, versions, seeds, inputs, outputs, and expected checks.
4. **Integrity first.** Preserve research data and checkpoints; distinguish test artifacts from canonical results.
5. **Literature humility.** A result is not claimed as new until its relevant literature has been checked and documented.

## Current limitations

- The Collatz conjecture remains open in this project: no proof is claimed.
- The possibility of a divergent trajectory remains unresolved.
- The m_loc ≥ 94 result is conditional and is not formalized as a Lean theorem.
- Some paper-level arguments and external inputs require independent mathematical review.
- The literature review is incomplete; novelty claims are therefore withheld.

For the authoritative and most detailed account, see **STATUS.md**, **REFERENCES.md**, and the latest audit reports in **reports/**.

---

<p align="center">
  <sub>Collatz Lab · Computational mathematics · Lean 4 formalization</sub>
</p>
