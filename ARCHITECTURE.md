# Collatz Lab Target Architecture

Layers: Research Orchestrator; Computation Engine; independent Lean Formal Proof Engine; Evidence & Knowledge; Runtime & Recovery; Infrastructure & Reliability; Presentation.

Target paths:
- `core/{mathematics,computation,experiments,interfaces}`
- `formal/{foundations,lemmas,theorems,compositions,research_tracks,legacy}`
- `research/{tasks,hypotheses,claims,evidence,references,history,contracts}`
- `runtime/{execution,checkpoints,recovery,verification,provenance}`
- `infrastructure/{ci,security,testing,performance,monitoring}`
- `interfaces/{website,dashboard,reports,readme}`
- `data/{raw,processed,certificates,snapshots}`
- `docs/`, `scripts/`, `tests/`

## Current-to-target mapping
`src/collatz.py` → core/mathematics; `src/cycle_check.py` → core/mathematics and computation; `src/search.c` → core/computation with persistence moved behind runtime/checkpoints; `experiments/` → core/experiments; `collatz-lean/` remains the authoritative independent Lake project; `lean/Collatz.lean` is a legacy candidate pending reference scan; `data/` requires producer/consumer inventory before classification; `website/` and `reports/` remain canonical until workflows, URLs and links migrate atomically; root scripts/tests remain stable CI entry points during transition.

## Safety invariants
No historical research, data, certificates, checkpoints, or reports are deleted. No theorem statements, assumptions, or mathematical semantics change during structural migration. Preserve imports and CLI behavior with compatibility shims. Every run records code revision, parameters, environment, seed when relevant, and artifact identities. Finite computation is never promoted automatically to proof; formal records retain assumptions and axioms. Migrate one subsystem at a time and update CI filters, scripts, documentation, and publishing triggers together.

## Rollout
A0 target structure and contracts; A1 evidence/data ownership; A2 atomic versioned checkpoints; A3 computation and experiment migration; A4 Lean dependency audit and safe organization; A5 website/CI integration; A6 retire legacy paths only after reference scans and compatibility windows.

A0 leaves existing production paths untouched and adds versioned schemas plus regression tests.