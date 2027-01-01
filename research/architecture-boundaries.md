# Architecture boundary contract

**Contract:** `research/contracts/architecture-boundaries.json`  
**Version:** 1.0.0  
**Status:** normative policy for future code and artifact changes.

## Dependency direction

The repository is organized into ownership layers. The JSON contract is the machine-readable source for allowed and forbidden layer dependencies.

| Layer | Responsibility | Permitted dependencies |
|---|---|---|
| `core` | Pure mathematics and reusable deterministic computation | `core` only |
| `formal` | Lean definitions, lemmas, theorems and proof compositions | `formal` only |
| `research` | Tasks, hypotheses, claims, evidence, references, contracts and history | `research` only |
| `runtime` | Execution, checkpoints, recovery, verification and provenance | `runtime`, `core`, `research` |
| `infrastructure` | CI, security, testing, performance, monitoring and automation | All layers; outermost orchestrator |
| `interfaces` | Website, dashboard and public presentation | `interfaces`, read-only `research` and `data` artifacts |
| `data` | Stored inputs, outputs, certificates, snapshots and checkpoints | No executable dependencies; artifact store only |

<CodeBlock language="mermaid" editable>
flowchart TD
  CORE["core"] 
  FORMAL["formal"]
  RESEARCH["research"]
  DATA["data"]
  RUNTIME["runtime"]
  INTERFACES["interfaces"]
  INFRA["infrastructure"]

  RUNTIME --> CORE
  RUNTIME --> RESEARCH
  INTERFACES --> RESEARCH
  INTERFACES --> DATA
  INFRA --> CORE
  INFRA --> FORMAL
  INFRA --> RESEARCH
  INFRA --> RUNTIME
  INFRA --> INTERFACES
  INFRA --> DATA
</CodeBlock>

Arrows represent permitted dependency direction, not mandatory imports. The formal Lean project and Python core remain separate domains; an arrow from infrastructure to formal means CI may build and validate Lean, not that Lean imports Python.

## Non-negotiable boundaries

1. **Core is inward and deterministic.** No CI, UI, orchestration, network, filesystem, or research-ledger side effects in domain APIs.
2. **Formal is independently authoritative.** `collatz-lean/` remains the sole Lake root at repository root. Do not nest it under `formal/`, duplicate it, or imply Python imports Lean.
3. **Research is provenance, not an executable dependency hub.** Research records may cite source paths, commits, hashes and outputs. Those references do not authorize code imports or claim upgrades.
4. **Runtime orchestrates execution, not truth.** It may use core and versioned research contracts, but cannot own theorem statements or silently change claim status.
5. **Infrastructure is outermost.** It may invoke and validate all layers; application/domain layers must not import CI or repository automation.
6. **Interfaces are read-only consumers.** Website/dashboard presentation consumes reviewed claims and generated snapshots; it must not mutate canonical research, proof sources, experiment outputs or evidence.
7. **Data is an artifact store.** Every meaningful producer/consumer relation must be traceable. Preserve bytes, seeds, commands, hashes and historical provenance unless an explicit reviewed update says otherwise.

## Import and reference policy

- Python modules should import only from their own layer or from layers explicitly listed in `may_depend_on`.
- Tests may cross boundaries to verify contracts; tests are validation code, not production dependencies.
- CI/workflow files may invoke tools across layers, but invocation does not create a runtime import dependency.
- Markdown, JSON records and website links may reference other layers by path or commit. Treat these as traceable artifact references.
- Cross-language relationships between Python and Lean must use explicit generated/committed artifacts or documented verification procedures, never hidden import coupling.
- Compatibility shims such as `src/collatz.py` and `src/cycle_check.py` remain supported until all callers have been inventoried and a tested deprecation is approved.

## Change protocol

Any new cross-layer dependency or physical move must include:

1. The owning layer and reason for the dependency.
2. An update to `architecture-boundaries.json` if the policy changes.
3. A caller/producer/consumer inventory for affected paths.
4. Regression tests for allowed and forbidden dependencies.
5. Atomic updates to workflow paths, docs, public links and compatibility entry points.
6. CI and relevant build validation on the final commit.
7. A provenance note for any historical data or evidence change.

A file move is not automatically an architecture improvement. If it requires exceptions to these rules without a clear ownership benefit, keep the current path.

## Scope and limitations

This contract defines repository architecture policy; it does not assert that all existing source files have already been mechanically checked for imports. The next enforcement step is a source-level dependency scanner with explicit exemptions for tests, scripts, generated code and compatibility shims. Until that scanner is implemented, the contract is normative and review-enforced.
