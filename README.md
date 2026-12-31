![Collatz Lab banner](assets/collatz-lab-banner.svg)

<div align="center">

# 🧪 Collatz Lab

### Explore the dynamics. Inspect the evidence. Verify the mathematics.

**An interactive research environment for the Collatz conjecture — combining computational experiments, reproducible engineering, and Lean 4 formalization.**

[![Open the interactive lab](https://img.shields.io/badge/🚀_OPEN-INTERACTIVE_LAB-00C7B7?style=for-the-badge)](https://mishaelkeidar.github.io/collatz-lab/)
[![CI](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/ci.yml)
[![Pages](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/pages.yml/badge.svg?branch=main)](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/pages.yml)

[![Stars](https://img.shields.io/github/stars/mishaelkeidar/collatz-lab?style=flat-square&logo=github&label=stars)](https://github.com/mishaelkeidar/collatz-lab/stargazers)
[![Forks](https://img.shields.io/github/forks/mishaelkeidar/collatz-lab?style=flat-square&logo=github&label=forks)](https://github.com/mishaelkeidar/collatz-lab/network/members)
[![Open issues](https://img.shields.io/github/issues/mishaelkeidar/collatz-lab?style=flat-square&logo=github&label=open%20issues)](https://github.com/mishaelkeidar/collatz-lab/issues)
[![Last commit](https://img.shields.io/github/last-commit/mishaelkeidar/collatz-lab?style=flat-square&logo=git&label=updated)](https://github.com/mishaelkeidar/collatz-lab/commits/main)
[![Lean 4](https://img.shields.io/badge/Lean-4-7F52FF?style=flat-square&logo=lean)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.37.1-2563EB?style=flat-square)](https://github.com/leanprover-community/mathlib4)

</div>

> [!IMPORTANT]
> **Research integrity notice:** This project does **not** contain a proof of the Collatz conjecture. No divergent trajectory has been ruled out, and novelty has not been established through a complete literature review. Every result must be read with its stated assumptions and evidence class.

---

## ✨ Enter the lab

<table>
<tr>
<td width="50%" valign="top">

### 🎛️ Interactive explorer

Explore trajectories with a browser-based calculator, inspect the visual graph, and navigate the research claim ledger.

**[Launch Collatz Lab →](https://mishaelkeidar.github.io/collatz-lab/)**

</td>
<td width="50%" valign="top">

### 📚 Research record

Read the canonical status, mathematical assumptions, references, reproducibility notes, and open research queue.

**[Open STATUS.md →](STATUS.md)**

</td>
</tr>
</table>

The website is an interface to the documented research — not evidence for the conjecture. Its calculator runs bounded examples locally in the visitor's browser; it does not access research checkpoints or launch repository searches.

## 📡 Repository pulse

The badges above read live repository metadata and workflow status from GitHub (subject to the badge provider's cache). They describe **software activity**, not mathematical progress.

| Signal | What it means | Source |
|---|---|---|
| CI | Current status of the main-branch engineering workflow | [CI runs](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/ci.yml) |
| Website deployment | Status of the GitHub Pages deployment workflow | [Deploy runs](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/pages.yml) |
| Stars / forks / issues | Public repository activity | [Repository](https://github.com/mishaelkeidar/collatz-lab) |
| Last commit | Most recent commit timestamp on main | [Commit history](https://github.com/mishaelkeidar/collatz-lab/commits/main) |

## 🧭 How the lab fits together

The project connects three complementary forms of work. Each has a different job; none substitutes for the others.

```mermaid
flowchart TB
    Q(["Collatz conjecture"])
    Q --> M["Mathematical questions"]
    M --> E["Computational experiments"]
    M --> P["Paper-level arguments"]
    M --> L["Lean 4 formalization"]
    E --> R["Reproducible outputs"]
    P --> H["Explicit hypotheses & cited inputs"]
    L --> V["Machine-checked statements"]
    R --> C["Evidence and claim ledger"]
    H --> C
    V --> C
    C --> S["STATUS.md · canonical research status"]
    S --> W["Interactive explorer"]
    style Q fill:#172554,stroke:#60a5fa,color:#fff
    style E fill:#064e3b,stroke:#34d399,color:#fff
    style P fill:#713f12,stroke:#fbbf24,color:#fff
    style L fill:#4c1d95,stroke:#c4b5fd,color:#fff
    style C fill:#164e63,stroke:#67e8f9,color:#fff
    style S fill:#312e81,stroke:#a5b4fc,color:#fff
    style W fill:#134e4a,stroke:#5eead4,color:#fff
```

### 📈 A trajectory, step by step

A concrete example of the standard Collatz map, starting at `n = 27`. The chart shows only this finite trajectory; it is an illustration, not evidence of a general theorem.

```mermaid
xychart-beta
    title "Collatz trajectory · n = 27 · first 20 steps"
    x-axis "Step" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
    y-axis "Value" 0 --> 10000
    line [27, 82, 41, 124, 62, 31, 94, 47, 142, 71, 214, 107, 322, 161, 484, 242, 121, 364, 182, 91, 274]
```

For an interactive calculator and zoomable trajectory graph, [open the lab](https://mishaelkeidar.github.io/collatz-lab/).

### 🔬 Evidence is not all the same

| Evidence class | Interpretation |
|---|---|
| 🟣 Lean-verified | The stated formal proposition is checked by Lean, subject to its explicit axioms and imported assumptions. |
| 🔵 Paper proof | A mathematical argument is documented but is not necessarily formalized in Lean. |
| 🟢 Finite computation | A program checked a specified finite range or dataset; this does not prove a universal statement. |
| 🟠 Conditional | The conclusion depends on named external inputs or hypotheses. |
| ⚪ Heuristic | Exploratory evidence only; not a proof. |

## 📊 Research snapshot

The following is a compact orientation only. **[STATUS.md](STATUS.md) is authoritative** and records the exact theorem statements, hypotheses, dependencies, and caveats.

| Result | Current evidence | Essential qualification |
|---|---|---|
| $m_{loc} \\geq 92$ for a non-trivial cycle | Lean-verified, conditional | Depends on cited verification and Simons–de Weger inputs. |
| $m_{loc} \\geq 93$ for a non-trivial cycle | Lean-verified, conditional, plus one paper input | The remaining paper input is hTwin92; exact interfaces are documented in STATUS.md. |
| $m_{loc} \\geq 94$ | Conditional; not Lean-verified | Depends on finite exhaustive computation, paper arguments, and cited inputs; novelty is not established. |
| Selected structural and obstruction results | Mixed: paper proofs / Lean / computation | Each result has its own scope. Obstructing a proof method does not exclude divergent trajectories. |
| Search through $10^{10}$ | Finite computation only | A finite search is not a proof of the conjecture. |

Here $m_{loc}$ is the number of terminating-run blocks in a cycle under this repository's accelerated-map convention. The Lean formalization of the location-level equivalence with the corresponding $m$-count is recorded in `MlocEquivalence.lean`.

<details>
<summary><strong>⚠️ Read the mathematical caveats before quoting a bound</strong></summary>

- The $m_{loc} \\geq 94$ statement is **not** a Lean theorem.
- Conditional results inherit the assumptions and correctness obligations of their cited inputs.
- Finite computations establish only the checked finite cases.
- An obstruction to a proposed proof strategy is not a proof that a counterexample exists or cannot exist.
- No headline bound in this README proves the Collatz conjecture.
- Novelty claims are withheld while the literature review remains incomplete.

See [STATUS.md](STATUS.md), [REFERENCES.md](REFERENCES.md), and the latest audit reports in [reports/](reports/).

</details>

## ⚙️ Continuous integration at a glance

The CI system is designed to fail closed: required validation lanes must succeed, and skipped work is accepted only when the changed-path policy explicitly allows it.

```mermaid
flowchart TD
    A["Commit / pull request"] --> B["Classify changed paths"]
    B --> C["Repository integrity gates"]
    B --> D["Python validation"]
    B --> E["Lean build & theorem validation"]
    C --> F["Required-check aggregator"]
    D --> F
    E --> F
    F --> G{"All required lanes passed?"}
    G -->|Yes| H["lean-and-gates · PASS"]
    G -->|No| I["Fail the workflow"]
    style B fill:#1e3a8a,stroke:#93c5fd,color:#fff
    style C fill:#164e63,stroke:#67e8f9,color:#fff
    style D fill:#14532d,stroke:#86efac,color:#fff
    style E fill:#4c1d95,stroke:#c4b5fd,color:#fff
    style H fill:#065f46,stroke:#6ee7b7,color:#fff
    style I fill:#7f1d1d,stroke:#fca5a5,color:#fff
```

- **Reproducible dependencies:** pinned Python runtime and hashed dependency lock.
- **Parallel validation:** repository-integrity, Python, and Lean lanes with a fail-closed aggregator.
- **Lean safeguards:** bounded build execution, diagnostics, proof-integrity checks, and performance-policy validation.
- **Protected main:** changes flow through pull requests and required checks.

See [CI workflow](.github/workflows/ci.yml), [Website architecture](docs/WEBSITE_PRODUCT_SPEC.md), and [Actions history](https://github.com/mishaelkeidar/collatz-lab/actions).

## 🗺️ Repository map

| Area | Purpose |
|---|---|
| [website/](website/) | Interactive explorer and evidence-ledger interface |
| [STATUS.md](STATUS.md) | Canonical research claim ledger |
| [SYSTEM.md](SYSTEM.md) | Research workflow, session structure, tracks, and integrity rules |
| [REFERENCES.md](REFERENCES.md) | Sources for cited constants and external computational inputs |
| [REPRODUCIBILITY.md](REPRODUCIBILITY.md) | Environment, dependencies, experiment inventory, seeds, and expected checks |
| [proof_notes.md](proof_notes.md) | Chronological research notebook; newest entries first |
| [next_session_queue.md](next_session_queue.md) | Open questions and proposed next investigations |
| [reports/](reports/) | Research reports, audits, track notes, and literature triage |
| [experiments/](experiments/) | Python experiments and verification scripts |
| [src/](src/) | Core Python/C utilities and computational search code |
| [collatz-lean/](collatz-lean/) | Lean 4 / Mathlib formalization |
| [scripts/](scripts/) | Repository integrity, regression, and performance checks |
| [data/](data/) | Computational outputs and search checkpoints — research state, not proof certificates |

## 🚀 Reproduce locally

Use the versions and pinned dependencies documented in [REPRODUCIBILITY.md](REPRODUCIBILITY.md) and [requirements.txt](requirements.txt).

```bash
# Install pinned Python dependencies
python3 -m pip install -r requirements.txt

# Build the Lean project
cd collatz-lean
lake build
```

Individual experiments may have their own commands, runtime expectations, and output checks. Consult their report or REPRODUCIBILITY.md before running them. Do not run search experiments against the live checkpoint unless the command and output path are explicitly configured for a separate test copy.

For scripts that rely on Python assertions, do not use `python -O`.

## 🧱 Research principles

1. **No overclaiming.** State whether each result is Lean-verified, proved on paper, finitely computed, conditional, or heuristic.
2. **Explicit dependencies.** Keep cited inputs and paper assumptions visible at theorem boundaries and in the claim ledger.
3. **Reproducibility.** Record commands, versions, seeds, inputs, outputs, and expected checks.
4. **Integrity first.** Preserve research data and checkpoints; distinguish test artifacts from canonical results.
5. **Literature humility.** Do not claim novelty until the relevant literature has been checked and documented.

---

<div align="center">

### 🧪 Follow the evidence. Explore the dynamics.

[**Launch the interactive Collatz Lab →**](https://mishaelkeidar.github.io/collatz-lab/)

<sub>Collatz Lab · Computational mathematics · Lean 4 formalization</sub>

</div>
