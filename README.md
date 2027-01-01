<!-- COLLATZ LAB · LIVE RESEARCH PORTAL -->
<p align="center">
  <img src="assets/readme-hero.svg" alt="Collatz Lab — Explore the unknown, map the evidence, verify the mathematics" width="100%">
</p>

<p align="center">
  <a href="https://mishaelkeidar.github.io/collatz-lab/"><img src="https://img.shields.io/badge/ENTER_THE_LAB-00D9C8?style=for-the-badge&logo=googleearth&logoColor=07111F" alt="Enter the interactive lab"></a>
  <a href="https://mishaelkeidar.github.io/collatz-lab/dashboard.html"><img src="https://img.shields.io/badge/LIVE_DATA_DASHBOARD-8B7CFF?style=for-the-badge&logo=grafana&logoColor=white" alt="Open live data dashboard"></a>
  <a href="STATUS.md"><img src="https://img.shields.io/badge/RESEARCH_LEDGER-FFB454?style=for-the-badge&logo=readthedocs&logoColor=07111F" alt="Read the research ledger"></a>
</p>

<p align="center">
  <a href="https://github.com/mishaelkeidar/collatz-lab/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/mishaelkeidar/collatz-lab/ci.yml?branch=main&label=CI&logo=githubactions&logoColor=white&style=flat-square" alt="CI status"></a>
  <a href="https://github.com/mishaelkeidar/collatz-lab/actions/workflows/pages.yml"><img src="https://img.shields.io/github/actions/workflow/status/mishaelkeidar/collatz-lab/pages.yml?branch=main&label=SITE&logo=githubpages&logoColor=white&style=flat-square" alt="Website deployment status"></a>
  <img src="https://img.shields.io/github/stars/mishaelkeidar/collatz-lab?style=flat-square&logo=github&label=stars" alt="GitHub stars">
  <img src="https://img.shields.io/github/forks/mishaelkeidar/collatz-lab?style=flat-square&logo=github&label=forks" alt="GitHub forks">
  <img src="https://img.shields.io/badge/LEAN-4-7C6CFF?style=flat-square" alt="Lean 4">
</p>

> [!CAUTION]
> **The Collatz conjecture remains open. This repository does not claim to prove it.**
> The possibility of a divergent positive-integer trajectory remains unresolved. Every research statement must be read with its exact assumptions, evidence class, and limitations. The canonical source is [STATUS.md](STATUS.md).

---

## Navigate the lab

<p align="center">
  <a href="#live-command-center">◈ Live command center</a> &nbsp;·&nbsp;
  <a href="#the-problem">The problem</a> &nbsp;·&nbsp;
  <a href="#research-at-a-glance">Research</a> &nbsp;·&nbsp;
  <a href="#how-the-lab-works">Architecture</a> &nbsp;·&nbsp;
  <a href="#reproduce">Reproduce</a>
</p>

<table>
  <tr>
    <td width="25%" align="center"><a href="https://mishaelkeidar.github.io/collatz-lab/"><strong>01 · EXPLORE</strong><br>Interactive trajectories</a></td>
    <td width="25%" align="center"><a href="https://mishaelkeidar.github.io/collatz-lab/dashboard.html"><strong>02 · OBSERVE</strong><br>Live engineering data</a></td>
    <td width="25%" align="center"><a href="STATUS.md"><strong>03 · INVESTIGATE</strong><br>Claims and evidence</a></td>
    <td width="25%" align="center"><a href="collatz-lean/"><strong>04 · FORMALIZE</strong><br>Lean 4 mathematics</a></td>
  </tr>
</table>

## Live command center

<p align="center">
  <a href="https://mishaelkeidar.github.io/collatz-lab/dashboard.html">
    <img src="https://mishaelkeidar.github.io/collatz-lab/readme-dashboard.svg" alt="Collatz Lab live repository dashboard: GitHub activity, latest CI and website deployment, research snapshot metadata" width="100%">
  </a>
</p>

<p align="center"><sub>Generated from the GitHub API and validated repository snapshots · scheduled refresh every 30 minutes · GitHub's image cache may delay what appears here.</sub></p>

**What is live, and what is not?**

- **Operational signals:** stars, forks, open issues and pull requests, latest CI run, website deployment, and latest repository push are fetched from GitHub.
- **Research snapshot:** claim counts and formal-performance metadata are read from versioned repository data. They update when their source records change; they are not live mathematical discoveries.
- **Provenance:** the dashboard prints its generation time and source revision. If a source is unavailable, the value is shown as unavailable rather than guessed.
- **Full interaction:** the [Data & Performance dashboard](https://mishaelkeidar.github.io/collatz-lab/dashboard.html) refreshes GitHub Actions data in the browser every five minutes.

[![Open live dashboard](https://img.shields.io/badge/OPEN_FULL_DASHBOARD-8B7CFF?style=for-the-badge)](https://mishaelkeidar.github.io/collatz-lab/dashboard.html)
[![Inspect workflow history](https://img.shields.io/badge/INSPECT_WORKFLOWS-00B8D9?style=for-the-badge)](https://github.com/mishaelkeidar/collatz-lab/actions)

## The problem

Start with any positive integer. If it is even, divide it by two. If it is odd, multiply it by three and add one. Repeat.

\[
T(n)=
\begin{cases}
n/2 & n\equiv 0\pmod 2,\\
3n+1 & n\equiv 1\pmod 2.
\end{cases}
\]

The conjecture says that every positive starting value eventually reaches 1.

### A small orbit — not a proof

For the starting value 27, the first 21 values are:

`27 → 82 → 41 → 124 → 62 → 31 → 94 → 47 → 142 → 71 → 214 → 107 → 322 → 161 → 484 → 242 → 121 → 364 → 182 → 91 → 274`

Explore it yourself with the [exact-integer trajectory explorer](https://mishaelkeidar.github.io/collatz-lab/#explore). The website supports user-selected trajectories, sequence controls, charts, and a spatial view with a 2D fallback.

<details>
<summary><strong>How the rule behaves</strong></summary>

- Even input: the next value is exactly half the current value.
- Odd input: the next value is three times the current value plus one.
- The sequence is deterministic: each positive integer has exactly one next value.
- Reaching 1 in a finite experiment is an observed trajectory result, not a proof that all starting values reach 1.
- A configured step limit is reported as a limit, never as evidence of divergence.

</details>

## Research at a glance

The cards below are a concise orientation. They do not replace the full claim ledger, theorem statements, hypotheses, or references.

| Research line | Recorded evidence | Boundary that matters |
|---|---|---|
| **\(m_{loc}\geq 92\)** | Lean-verified + cited-conditional | Depends on cited verification and Simons–de Weger inputs. |
| **\(m_{loc}\geq 93\)** | Lean-verified + cited-conditional + one paper input | Includes the additional \(hTwin92\) paper input; see the exact interfaces in [STATUS.md](STATUS.md). |
| **\(m_{loc}\geq 94\)** | Conditional; not Lean-verified | Combines finite computation, paper arguments, and cited inputs; novelty is not established. |
| Search through \(10^{10}\) | Finite computation only | A finite search does not establish a universal statement. |
| Positive-integer Collatz conjecture | **Open** | No proof is claimed; divergent trajectories remain unresolved. |

### Evidence is deliberately typed

<p align="center">
  <img src="https://img.shields.io/badge/LEAN_VERIFIED-7C6CFF?style=for-the-badge" alt="Lean verified">
  <img src="https://img.shields.io/badge/PAPER_PROOF-00B8D9?style=for-the-badge" alt="Paper proof">
  <img src="https://img.shields.io/badge/FINITE_COMPUTATION-00B88A?style=for-the-badge" alt="Finite computation">
  <img src="https://img.shields.io/badge/CONDITIONAL-FFB454?style=for-the-badge" alt="Conditional">
  <img src="https://img.shields.io/badge/HEURISTIC-9AA6B2?style=for-the-badge" alt="Heuristic">
</p>

| Evidence class | What it establishes | What it does not establish |
|---|---|---|
| Lean-verified | The stated proposition is checked by Lean under declared axioms and imports. | That every external input is independently proved here, or that Collatz is solved. |
| Paper proof | A written mathematical argument is documented. | That the argument is machine-checked or independently peer-reviewed. |
| Finite computation | A specified finite range or dataset was checked. | A universal statement about all positive integers. |
| Conditional | A conclusion follows under named hypotheses or cited inputs. | An unconditional theorem. |
| Heuristic | Exploratory evidence or a fitted pattern. | A proof. |

<details>
<summary><strong>Research integrity notes — read before quoting a result</strong></summary>

- The documented \(m_{loc}\geq94\) statement is not a Lean theorem.
- Conditional results inherit the assumptions and correctness obligations of their cited inputs.
- Finite computations establish only the cases actually checked.
- An obstruction to a proof strategy does not rule out a divergent trajectory.
- The literature review is incomplete; no novelty claim is made.
- The precise definition of \(m_{loc}\), its relationship to other cycle-count conventions, and every dependency must be taken from the canonical research record.

Primary sources: [STATUS.md](STATUS.md) · [REFERENCES.md](REFERENCES.md) · [research reports](reports/).

</details>

[![Read canonical research status](https://img.shields.io/badge/READ_CANONICAL_STATUS-FFB454?style=for-the-badge)](STATUS.md)

## How the lab works

The project keeps computation, written mathematics, and formal verification connected — but never treats them as interchangeable.

```mermaid
flowchart TB
    Q(["Mathematical questions"])
    Q --> C["Computational experiments"]
    Q --> P["Paper-level arguments"]
    Q --> L["Lean 4 formalization"]
    C --> R["Reproducible outputs"]
    P --> H["Explicit hypotheses and citations"]
    L --> V["Machine-checked propositions"]
    R --> E["Evidence and claim ledger"]
    H --> E
    V --> E
    E --> S["STATUS.md · canonical research state"]
    S --> W["Interactive research interface"]
    classDef compute fill:#063d36,stroke:#2dd4bf,color:#ecfeff
    classDef paper fill:#57320a,stroke:#fbbf24,color:#fffbeb
    classDef lean fill:#35206b,stroke:#a78bfa,color:#f5f3ff
    classDef record fill:#123b58,stroke:#38bdf8,color:#e0f2fe
    class C,R compute
    class P,H paper
    class L,V lean
    class E,S,W record
```

### Repository architecture

| Domain | Location | Responsibility |
|---|---|---|
| Mathematical core | [`core/mathematics/`](core/mathematics/) | Canonical mathematical definitions and exact core logic. |
| Computation | [`core/computation/`](core/computation/) · [`experiments/`](experiments/) | Reusable computation and experiment corpus. |
| Formalization | [`collatz-lean/`](collatz-lean/) | Independent Lean 4 / Mathlib project root. |
| Runtime | [`runtime/`](runtime/) | Execution, checkpoint, recovery, and verification boundaries. |
| Infrastructure | [`infrastructure/`](infrastructure/) · [`.github/workflows/`](.github/workflows/) | CI, testing, security, and performance policy. |
| Research records | [`research/`](research/) · [`STATUS.md`](STATUS.md) | Claims, hypotheses, evidence, contracts, and history. |
| Data | [`data/`](data/) | Research outputs, certificates, snapshots, and checkpoints. |
| Public interface | [`website/`](website/) | Interactive explorer, research interface, and live dashboard. |
| Engineering docs | [`docs/`](docs/) · [`ARCHITECTURE.md`](ARCHITECTURE.md) | Product, architecture, and operational documentation. |

```mermaid
flowchart LR
    subgraph Research["RESEARCH DOMAIN"]
      M["core / mathematics"]
      X["experiments"]
      F["collatz-lean"]
      D["data + evidence"]
    end
    subgraph Product["PUBLIC PRODUCT"]
      U["website explorer"]
      B["live dashboard"]
      R["README portal"]
    end
    subgraph Controls["ENGINEERING CONTROLS"]
      T["tests"]
      I["infrastructure + CI"]
      P["provenance + contracts"]
    end
    M --> X
    X --> D
    F --> D
    D --> U
    D --> B
    P --> B
    I --> U
    I --> R
    T --> I
    U --> R
```

## Engineering signal

The repository uses a fail-closed CI design. Validation scope is classified from changed paths; repository integrity gates always run, while Python and Lean lanes run according to the explicit change policy. A skipped lane is not represented as a passed test.

```mermaid
flowchart TD
    A["Commit or pull request"] --> B["Classify changed paths"]
    B --> C["Repository integrity gates"]
    B --> D["Python validation matrix"]
    B --> E["Lean build and theorem validation"]
    C --> F{"Required checks"}
    D --> F
    E --> F
    F -->|all required checks succeed| G["CI ready"]
    F -->|any required check fails| H["Workflow fails"]
    classDef pass fill:#064e3b,stroke:#34d399,color:#ecfdf5
    classDef fail fill:#7f1d1d,stroke:#f87171,color:#fef2f2
    class G pass
    class H fail
```

- **Integrity:** architecture boundaries, research data contracts, proof-integrity checks, and regression tests.
- **Python:** multi-platform validation on supported GitHub-hosted runners.
- **Lean:** build and theorem validation with explicit performance safeguards.
- **Delivery:** GitHub Actions and GitHub Pages.
- **Research state:** data and checkpoints are preserved as research artifacts, not disposable build output.

[![Browse CI runs](https://img.shields.io/badge/BROWSE_CI_RUNS-00B8D9?style=for-the-badge)](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/ci.yml)
[![Browse website deployments](https://img.shields.io/badge/WEBSITE_DEPLOYMENTS-8B7CFF?style=for-the-badge)](https://github.com/mishaelkeidar/collatz-lab/actions/workflows/pages.yml)

## Reproduce

Use the pinned environment and exact instructions in [REPRODUCIBILITY.md](REPRODUCIBILITY.md).

```bash
python3 -m pip install -r requirements.txt

cd collatz-lean
lake build
```

Individual experiments may have different inputs, runtime expectations, and output checks. Read their report before running them. Do not run searches against the live checkpoint unless a separate test copy and output path are explicitly configured.

For scripts that rely on Python assertions, do not use `python -O`.

## Explore further

<table>
  <tr>
    <td width="50%" valign="top">

**The interactive lab**

- [Trajectory explorer](https://mishaelkeidar.github.io/collatz-lab/#explore)
- [3D / spatial lab](https://mishaelkeidar.github.io/collatz-lab/#lab)
- [Data & Performance dashboard](https://mishaelkeidar.github.io/collatz-lab/dashboard.html)

    </td>
    <td width="50%" valign="top">

**The research record**

- [Canonical claim ledger](STATUS.md)
- [Research system](RESEARCH_SYSTEM.md)
- [Architecture](ARCHITECTURE.md)
- [References](REFERENCES.md)
- [Reproducibility guide](REPRODUCIBILITY.md)
- [Next research queue](next_session_queue.md)

    </td>
  </tr>
</table>

---

<p align="center">
  <a href="https://mishaelkeidar.github.io/collatz-lab/">
    <img src="https://img.shields.io/badge/EXPLORE_THE_LAB-00D9C8?style=for-the-badge&logo=googleearth&logoColor=07111F" alt="Explore the lab">
  </a>
</p>

<p align="center"><strong>COLLATZ LAB</strong><br><sub>Explore the dynamics · inspect the evidence · verify the mathematics</sub></p>
