![Collatz Lab — Computational Mathematics](assets/collatz-lab-banner.svg)

<div align="center">

# COLLATZ LAB

### A research workspace for one of mathematics' simplest unsolved problems.

**Explore trajectories · inspect evidence · formalize statements · reproduce experiments**

<a href="https://mishaelkeidar.github.io/collatz-lab/"><img src="https://img.shields.io/badge/OPEN-INTERACTIVE_LAB-12D6C5?style=for-the-badge&logo=googleearth&logoColor=white" alt="Open interactive lab"></a>
<a href="https://github.com/mishaelkeidar/collatz-lab/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/mishaelkeidar/collatz-lab/ci.yml?branch=main&label=CI&style=for-the-badge&logo=githubactions&logoColor=white" alt="CI status"></a>
<a href="https://github.com/mishaelkeidar/collatz-lab/actions/workflows/pages.yml"><img src="https://img.shields.io/github/actions/workflow/status/mishaelkeidar/collatz-lab/pages.yml?branch=main&label=WEBSITE&style=for-the-badge&logo=githubpages&logoColor=white" alt="Website deployment status"></a>

<img src="https://img.shields.io/github/stars/mishaelkeidar/collatz-lab?style=flat-square&logo=github&label=stars" alt="GitHub stars">
<img src="https://img.shields.io/github/forks/mishaelkeidar/collatz-lab?style=flat-square&logo=github&label=forks" alt="GitHub forks">
<img src="https://img.shields.io/github/issues/mishaelkeidar/collatz-lab?style=flat-square&logo=github&label=open%20issues" alt="Open issues">
<img src="https://img.shields.io/github/last-commit/mishaelkeidar/collatz-lab?style=flat-square&logo=git&label=last%20update" alt="Last commit">
<img src="https://img.shields.io/badge/Lean-4-7F52FF?style=flat-square" alt="Lean 4">
<img src="https://img.shields.io/badge/Mathlib-v4.37.1-2563EB?style=flat-square" alt="Mathlib">

<sub>Live repository and workflow indicators · refreshed by their providers · not mathematical evidence</sub>

</div>

> [!CAUTION]
> **The Collatz conjecture remains open. This repository does not claim to prove it.**
> No divergent positive trajectory has been ruled out, and no novelty claim is made. Research statements below retain their assumptions, evidence class, and limitations. Read the [canonical research ledger](STATUS.md) before quoting any result.

---

## The idea in 20 seconds

Take any positive integer. If it is even, divide it by two. If it is odd, multiply it by three and add one. Repeat.

\[
T(n)=
\begin{cases}
n/2 & n\equiv 0\pmod 2,\\
3n+1 & n\equiv 1\pmod 2.
\end{cases}
\]

The conjecture says every positive starting value eventually reaches 1.

<div align="center">

| **Explore** | **Investigate** | **Verify** |
|:---:|:---:|:---:|
| Interactive trajectories and visual patterns | Reproducible computation and research tracks | Lean 4 statements and explicit assumptions |
| [Open the lab ↗](https://mishaelkeidar.github.io/collatz-lab/) | [Browse experiments ↗](experiments/) | [Inspect formalization ↗](collatz-lean/) |

</div>

## Inside the lab

<table>
<tr>
<td width="50%" valign="top">

### <sub>01 / EXPLORE</sub><br>Interactive explorer

- Calculate trajectories for user-selected integers.
- Inspect sequence values, peaks, and stopping behaviour.
- Compare finite examples with visual charts.
- Explore the spatial view with a 2D fallback.

**[Launch the interactive website →](https://mishaelkeidar.github.io/collatz-lab/)**

</td>
<td width="50%" valign="top">

### <sub>02 / RESEARCH</sub><br>Evidence & claims

- Follow the claim ledger and its evidence classes.
- Read assumptions and dependencies beside each result.
- Trace claims to reports, code, and formal artifacts.
- Separate proved, computed, conditional, and heuristic work.

**[Read research status →](STATUS.md)**

</td>
</tr>
<tr>
<td width="50%" valign="top">

### <sub>03 / COMPUTE</sub><br>Reproducible experiments

- Python and native search tools.
- Explicit inputs, outputs, and checkpoint handling.
- Regression tests and repository integrity checks.
- Bounded results with documented scope.

**[Browse experiment code →](experiments/)**

</td>
<td width="50%" valign="top">

### <sub>04 / FORMALIZE</sub><br>Lean 4 verification

- Machine-checked propositions and compositions.
- Explicit theorem interfaces and cited assumptions.
- Build and proof-integrity checks in CI.
- Formal verification kept distinct from paper arguments.

**[Explore the Lean project →](collatz-lean/)**

</td>
</tr>
</table>

## One trajectory, many scales

A finite example is useful for exploration, but it is not a universal proof. Below is the beginning of the trajectory from 27.

<div align="center">

| Step | Value | Step | Value | Step | Value | Step | Value |
|:---:|---:|:---:|---:|:---:|---:|:---:|---:|
| 0 | 27 | 5 | 31 | 10 | 214 | 15 | 242 |
| 1 | 82 | 6 | 94 | 11 | 107 | 16 | 121 |
| 2 | 41 | 7 | 47 | 12 | 322 | 17 | 364 |
| 3 | 124 | 8 | 142 | 13 | 161 | 18 | 182 |
| 4 | 62 | 9 | 71 | 14 | 484 | 19 | 91 |
|  |  |  |  |  |  | 20 | 274 |

</div>

For a calculator, sequence controls, and a zoomable chart, use the [interactive explorer](https://mishaelkeidar.github.io/collatz-lab/).

## How the research is organized

The project keeps three kinds of work connected, but deliberately does not treat them as interchangeable.

~~~mermaid
flowchart TB
    A(["Collatz questions"])
    A --> B["Computational experiments"]
    A --> C["Paper-level arguments"]
    A --> D["Lean 4 formalization"]
    B --> E["Reproducible outputs"]
    C --> F["Explicit hypotheses & citations"]
    D --> G["Machine-checked propositions"]
    E --> H["Evidence & claim ledger"]
    F --> H
    G --> H
    H --> I["STATUS.md · canonical research status"]
    I --> J["Interactive research interface"]
    classDef compute fill:#063d36,stroke:#2dd4bf,color:#ecfeff
    classDef paper fill:#57320a,stroke:#fbbf24,color:#fffbeb
    classDef lean fill:#35206b,stroke:#a78bfa,color:#f5f3ff
    classDef record fill:#123b58,stroke:#38bdf8,color:#e0f2fe
    class B,E compute
    class C,F paper
    class D,G lean
    class H,I,J record
~~~

### Evidence has levels

| Label | What it means | What it does **not** mean |
|---|---|---|
| **Lean-verified** | The stated proposition is checked by Lean under its declared axioms and imports. | That every cited input is independently proved here, or that the conjecture is solved. |
| **Paper proof** | A written mathematical argument is documented. | That it has been formalized or independently peer-reviewed. |
| **Finite computation** | A specified finite domain or dataset was checked. | A statement about all positive integers. |
| **Conditional** | The conclusion depends on named hypotheses or external inputs. | An unconditional theorem. |
| **Heuristic** | Exploratory or fitted evidence. | A proof. |

## Research snapshot

The following is a navigation summary, **not a replacement for the detailed claim ledger**. Exact theorem names, hypotheses, evidence dependencies, and caveats are maintained in [STATUS.md](STATUS.md).

<table>
<tr>
<th align="left">Research item</th>
<th align="left">Recorded status</th>
<th align="left">Important boundary</th>
</tr>
<tr>
<td><strong>m_loc ≥ 92</strong></td>
<td>Lean-verified + cited-conditional</td>
<td>Depends on cited verification and Simons–de Weger inputs.</td>
</tr>
<tr>
<td><strong>m_loc ≥ 93</strong></td>
<td>Lean-verified + cited-conditional + one paper input</td>
<td>Depends additionally on hTwin92; retain the exact interfaces and caveats in STATUS.md.</td>
</tr>
<tr>
<td><strong>m_loc ≥ 94</strong></td>
<td>Conditional; not Lean-verified</td>
<td>Combines finite computation, paper arguments, and cited inputs; novelty is not established.</td>
</tr>
<tr>
<td>Search through 10^10</td>
<td>Finite computation</td>
<td>Does not establish a universal result or rule out every divergent trajectory.</td>
</tr>
<tr>
<td>Collatz conjecture</td>
<td><strong>Open</strong></td>
<td>No proof is claimed; the divergent-trajectory case remains unresolved.</td>
</tr>
</table>

<details>
<summary><strong>Important qualifications before citing any bound</strong></summary>

- The documented m_loc ≥ 94 statement is not a Lean theorem.
- Conditional results inherit the assumptions and correctness obligations of their cited inputs.
- Finite computations establish only the finite cases actually checked.
- An obstruction to a proof strategy does not rule out a divergent trajectory.
- The literature review is incomplete; do not claim novelty.
- The notation m_loc and its relationship to other cycle-count conventions must be read with the definitions and qualifications in the research record.

**Primary sources:** [STATUS.md](STATUS.md) · [REFERENCES.md](REFERENCES.md) · [research reports](reports/)

</details>

## Engineering & continuous integration

Every change is checked through a fail-closed workflow. The exact jobs selected can depend on the changed paths; required validation lanes must pass, and skipped work is accepted only when the repository policy permits it.

~~~mermaid
flowchart LR
    A["Commit / pull request"] --> B["Change-scope detection"]
    B --> C["Repository integrity"]
    B --> D["Python validation"]
    B --> E["Lean build & theorem checks"]
    C --> F{"Required checks"}
    D --> F
    E --> F
    F -->|all pass| G["Ready to merge"]
    F -->|any fail| H["Workflow fails"]
    classDef pass fill:#064e3b,stroke:#34d399,color:#ecfdf5
    classDef fail fill:#7f1d1d,stroke:#f87171,color:#fef2f2
    class G pass
    class H fail
~~~

| Engineering concern | How it is handled |
|---|---|
| Integrity | Architecture-boundary checks, repository invariants, regression tests |
| Python | Multi-platform validation |
| Formal methods | Lean build, theorem validation, proof-integrity checks |
| Dependencies | Pinned runtime and dependency lock |
| Delivery | GitHub Actions and GitHub Pages |
| Research state | Data and checkpoints treated as research artifacts, not disposable build output |

**[CI workflow](.github/workflows/ci.yml) · [Pages workflow](.github/workflows/pages.yml) · [All Actions runs](https://github.com/mishaelkeidar/collatz-lab/actions)**

## Repository map

| Path | Role |
|---|---|
| [website/](website/) | Interactive explorer, dashboard, and evidence-ledger interface |
| [core/](core/) | Core mathematical and computational modules |
| [formal/](formal/) | Target architecture for formal research organization |
| [runtime/](runtime/) | Execution, checkpoint, recovery, and verification boundaries |
| [infrastructure/](infrastructure/) | CI, testing, security, and performance infrastructure |
| [interfaces/](interfaces/) | User-facing interface organization |
| [collatz-lean/](collatz-lean/) | Independent Lean 4 / Mathlib project root |
| [experiments/](experiments/) | Historical and active computational experiments |
| [research/](research/) | Claims, hypotheses, evidence, contracts, and research history |
| [data/](data/) | Research data, outputs, and checkpoints |
| [scripts/](scripts/) | Validation, integrity, and build utilities |
| [tests/](tests/) | Automated regression and contract tests |
| [STATUS.md](STATUS.md) | Canonical mathematical claim ledger |
| [SYSTEM.md](SYSTEM.md) | Research workflow and integrity principles |
| [REPRODUCIBILITY.md](REPRODUCIBILITY.md) | Environment, dependencies, commands, and expected checks |
| [REFERENCES.md](REFERENCES.md) | Bibliography and cited computational inputs |
| [next_session_queue.md](next_session_queue.md) | Open research questions and next investigations |

## Run it locally

Use the pinned versions and instructions in [REPRODUCIBILITY.md](REPRODUCIBILITY.md).

~~~bash
# Install Python dependencies
python3 -m pip install -r requirements.txt

# Build the Lean project
cd collatz-lean
lake build
~~~

Individual experiments may have their own commands, runtime expectations, and output checks. Read the corresponding report before running them. Do not run search experiments against the live checkpoint unless the command and output path are explicitly configured for a separate test copy.

For scripts that rely on Python assertions, do not use python -O.

## Research principles

<div align="center">

| <sub>01</sub> | <sub>02</sub> | <sub>03</sub> | <sub>04</sub> |
|:---:|:---:|:---:|:---:|
| **Truth first** | **Traceability** | **Reproducibility** | **Preserve evidence** |
| No overclaiming | Explicit assumptions | Repeatable workflows | Protect research state |

</div>

- State whether each result is formal, written, finite, conditional, or heuristic.
- Keep cited inputs and paper assumptions visible at theorem boundaries.
- Record commands, versions, seeds, inputs, outputs, and expected checks.
- Preserve research data and checkpoints; distinguish test artifacts from canonical results.
- Withhold novelty claims until the relevant literature has been reviewed.

---

<div align="center">

## Follow the evidence. Explore the dynamics.

<a href="https://mishaelkeidar.github.io/collatz-lab/"><img src="https://img.shields.io/badge/ENTER_THE_LAB-12D6C5?style=for-the-badge&logo=googleearth&logoColor=white" alt="Enter Collatz Lab"></a>

<sub>Collatz Lab · Computational mathematics · Reproducible experiments · Lean 4</sub>

</div>
