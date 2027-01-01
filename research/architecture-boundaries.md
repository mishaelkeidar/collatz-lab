# Architecture boundary contract

**Contract:** `research/contracts/architecture-boundaries.json`  
**Version:** 1.2.0  
**Status:** normative policy for future code and artifact changes.

## Dependency direction

The JSON contract is the machine-readable source for allowed and forbidden layer dependencies.

| Layer | Responsibility | Permitted dependencies |
|---|---|---|
| `core` | Pure mathematics and reusable deterministic computation | `core` only |
| `formal` | Lean definitions, lemmas, theorems and proof compositions | `formal` only |
| `research` | Tasks, hypotheses, claims, evidence, references, contracts and history | `research` only |
| `runtime` | Execution, checkpoints, recovery, verification and provenance | `runtime`, `core`, `research` |
| `infrastructure` | CI, security, testing, performance, monitoring and automation | All layers; outermost orchestrator |
| `interfaces` | Website, dashboard and public presentation | `interfaces`, read-only `research` and `data` artifacts |
| `data` | Stored inputs, outputs, certificates, snapshots and checkpoints | No executable dependencies; artifact store only |

## Python source enforcement

The scanner consumes `python_source_roots` from the JSON contract:

- `core/` → `core`
- `runtime/` → `runtime`
- `infrastructure/` → `infrastructure`
- `interfaces/` → `interfaces`
- `scripts/` → `infrastructure` (operational tooling)
- `src/` → `core` (legacy compatibility shims; paths remain stable)

It detects absolute imports and resolvable package-relative imports. A detected target layer is checked against the source layer's `may_depend_on` set. The scanner does not infer dependencies from strings, dynamic imports, subprocess commands, workflow invocations, or data-file references.

Explicit exclusions are recorded in `python_scan_exclusions` with reasons: historical `experiments/`, boundary-crossing `tests/`, the independent `collatz-lean/` build domain, and one-off/generated `reports/` scripts. These are scope decisions, not claims that those files have no dependencies. Promoting excluded content into maintained production code requires an explicit policy update and caller review.


## Static artifact and language-domain enforcement

The same CI boundary command now checks three non-Python boundaries from the JSON contract:

- **Authoritative Lean/Lake root:** the repository must contain exactly the declared Lake project root, currently `collatz-lean/`. The legacy `lean/Collatz.lean` file is not a Lake project and remains a separately referenced compatibility artifact.
- **Static website:** `website/` remains the active Pages source. Every local HTML `href`/`src` and every literal browser `fetch()` target must resolve inside that site root, except explicitly declared generated artifacts. The generated `data/metrics.json` is created during Pages packaging and is therefore declared rather than committed.
- **Browser network boundary:** literal remote `fetch()` hosts must be explicitly allowlisted. The current read-only dashboard uses only `api.github.com` for public Actions metadata; this is not permission for the site to write repository state.
- **Artifact store:** `data/` may contain data and provenance artifacts, not executable source files. Producers remain in maintained source roots.

The static checks are deliberately narrow: they validate literal HTML references and literal `fetch()` arguments, not arbitrary runtime-generated URLs, JavaScript reflection, CSS URL construction, or semantic write behavior. Those require separate tooling and review. They do not treat provenance links as executable dependencies.

## Non-negotiable boundaries

1. **Core is inward and deterministic.** No CI, UI, orchestration, network, filesystem, or research-ledger side effects in domain APIs.
2. **Formal is independently authoritative.** `collatz-lean/` remains the sole Lake root at repository root. Do not nest it under `formal/`, duplicate it, or imply Python imports Lean.
3. **Research is provenance, not an executable dependency hub.** Research records may cite source paths, commits, hashes and outputs. Those references do not authorize code imports or claim upgrades.
4. **Runtime orchestrates execution, not truth.** It may use core and versioned research contracts, but cannot own theorem statements or silently change claim status.
5. **Infrastructure is outermost.** It may invoke and validate all layers; application/domain layers must not import CI or repository automation.
6. **Interfaces are read-only consumers.** Website/dashboard presentation consumes reviewed claims and generated snapshots; it must not mutate canonical research, proof sources, experiment outputs or evidence.
7. **Data is an artifact store.** Every meaningful producer/consumer relation must be traceable. Preserve bytes, seeds, commands, hashes and historical provenance unless an explicit reviewed update says otherwise.

## Change protocol

Any new cross-layer dependency or physical move must include its owning layer and rationale, a policy update where needed, caller/producer/consumer inventory, regression tests, atomic path updates, CI validation, and provenance notes for historical artifact changes.

A file move is not automatically an architecture improvement. If it requires exceptions without a clear ownership benefit, keep the current path.
