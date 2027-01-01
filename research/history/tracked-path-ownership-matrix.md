# Tracked-path ownership matrix — architecture migration checkpoint

**Audited revision:** `2d236391a7d546c7a03bb2619f8de6d49890caf8`
**Branch:** `architecture/target-directory-structure`
**Method:** recursive Git tree inventory plus the root-layout audit and artifact dependency graph.
**Scope:** tracked files grouped by their top-level path. This is an ownership and migration-risk matrix, not a claim that every dynamic/runtime consumer has been exhaustively discovered.

## Inventory snapshot

| Top-level area | Tracked files | Primary ownership | Target disposition | Coupling / migration risk |
|---|---:|---|---|---|
| `.github/` | 5 | GitHub Actions workflows and repository automation | Keep at root | Critical: triggers, path filters, permissions, Pages and cleanup workflows |
| Root files | 14 | Public entry points, canonical research registers, project policy and Python environment | Keep conventional entry points/configuration at root | Critical: human URLs, automation inputs, install tooling and research references |
| `assets/` | 1 | Public presentation assets | Keep stable; optionally owned by `interfaces/website` logically | Medium: README and website references |
| `collatz-lean/` | 45 | Sole authoritative Lean/Lake project | Keep as independent project at root | Critical: Lake root, imports, build graph, proof source paths |
| `core/` | 9 | Canonical reusable Python mathematics and future stable computation/interface primitives | Keep as target canonical home | Medium: compatibility shims in `src/`; avoid speculative abstractions |
| `data/` | 16 | Committed datasets, historical outputs, certificates and checkpoints | Keep stable; logical ownership under `data/` | Critical: producers, consumers, hashes, reproducibility, dashboard inputs |
| `docs/` | 3 | Supplemental project/CI/product documentation | Keep; expand only with genuinely supplemental docs | Low–medium: links from README and operational docs |
| `experiments/` | 80 | Historical and active computational experiment corpus | Keep canonical here for now | Critical: heterogeneous dependencies, CLIs, seeds, outputs, native builds and report provenance |
| `formal/` | 7 | Target taxonomy for proof foundations, lemmas, theorems, compositions and legacy | Keep as target home; current files are ownership markers | Critical if populated by moving Lean sources: authoritative Lake root and module imports must remain intact |
| `infrastructure/` | 6 | Target taxonomy for CI, security, testing, performance and monitoring | Keep as target home; current files are ownership markers | High: active scripts/workflows have stable paths and are imported/invoked directly |
| `interfaces/` | 5 | Target taxonomy for website, dashboard, reports and README surfaces | Keep as target home; current files are ownership markers | High: Pages packaging, relative assets, public URLs and generated data |
| `lean/` | 1 | Legacy Lean source | Keep pending a dedicated reference/proof audit | Critical: referenced by research records; do not delete or relocate casually |
| `reports/` | 114 | Research reports and mixed audit artifacts | Keep canonical history here | Critical: 110 Markdown reports plus mixed Lean/Python/text artifacts and cross-report links |
| `research/` | 19 | Research task/claim/evidence/contracts/history metadata | Keep as target home | Medium–high: schemas are consumed by tests and documentation; history records immutable provenance |
| `runtime/` | 6 | Target taxonomy for execution, checkpoints, recovery, verification and provenance | Keep as target home; current files are ownership markers | High if runtime code/data moves: checkpoint formats and execution contracts |
| `scripts/` | 11 | Operational, validation, build and maintenance commands | Keep stable pending command/import audit | Critical: workflows, tests, docs and users invoke scripts by path |
| `src/` | 3 | Compatibility Python entry points and native search program | Keep compatibility paths; canonical Python logic remains in `core/` | Critical: import/CLI compatibility and `data/search_checkpoint.txt` contract |
| `tests/` | 6 | Architecture, CI, math and website regression tests | Keep stable | High: CI discovery, imports and test-path assumptions |
| `website/` | 10 | Published website, dashboard and curated claim snapshot | Keep as Pages source for now; logical ownership maps to `interfaces/website` | Critical: Pages artifact root, relative fetches, public links and generated metrics |

Counts are the tracked Git-tree counts at the audited revision; they are not counts of runtime-generated or ignored local files.

## Ownership boundaries

### Canonical source of truth

- Mathematical Python implementation: `core/mathematics/`.
- Lean proof project and Lake build root: `collatz-lean/` only.
- Historical/active experiment programs: `experiments/`.
- Research claims and schemas: `STATUS.md` and `research/` (with the root ledger remaining the public canonical claim index).
- Historical narrative reports: `reports/`; do not recast computational reports as proofs.
- Published UI: `website/` remains the deployable Pages source until a separately validated packaging migration exists.
- Operational entry points: `scripts/`, `.github/workflows/`, and compatibility paths under `src/`.

### Compatibility and history constraints

1. Do not create another Lake root or nest `collatz-lean/` under `formal/`.
2. Do not move the 80-file experiment corpus into `core/experiments/`; current evidence does not justify a shared runner or common dependency contract.
3. Keep `src/collatz.py` and `src/cycle_check.py` as compatibility shims unless a dedicated deprecation plan proves all callers are migrated.
4. Keep `src/search.c` and its checkpoint path/format coupled.
5. Keep `lean/Collatz.lean` until explicit source-reference, import, and proof-history review authorizes disposition.
6. Keep report paths stable; reports form a connected historical corpus, including mixed-format audit folders.
7. Preserve committed data bytes and historical producer/command/hash provenance. Never silently regenerate or upgrade evidence.
8. Treat `website/data/claims.json` as curated input and `website/data/metrics.json` as generated packaging output.
9. Keep root-level public documents and Python environment files at their conventional paths unless a concrete compatibility migration is approved.
10. Keep `scripts/cleanup_old_root.sh` and its historical mapping intact until a dedicated review supersedes it.

## Migration readiness assessment

| Candidate area | Decision | Why |
|---|---|---|
| `experiments/` → `core/experiments/` | **Do not migrate** | No common abstraction justified; 80 heterogeneous programs with distinct execution contracts and historical outputs |
| `collatz-lean/` → `formal/` | **Do not migrate** | Would alter the sole authoritative Lake root and likely break build/import assumptions |
| `website/` → `interfaces/website/` | **Defer** | Could be made possible, but Pages currently packages `website/`; relative fetches, artifact root, path filters and public URLs need a dedicated atomic deployment migration |
| `reports/` → `interfaces/reports/` | **Do not migrate** | Reports are research evidence/history, not UI implementation; 110 report links and mixed artifacts |
| `scripts/` → `infrastructure/` | **Defer** | Workflow commands, tests, docs, cleanup procedure and public invocation paths depend on current locations |
| `src/` → `core/` | **Do not bulk-migrate** | Compatibility shims and native search interface must retain stable paths |
| `docs/` content → other target areas | **Selective only** | Supplemental docs may be placed with owners when this improves discoverability; no blanket move |
| Placeholder target directories | **Safe to retain/populate** | Ownership markers create architecture without disrupting active paths |

**Conclusion:** no top-level directory currently qualifies as a safe first physical migration based on the available dependency evidence. The architecture should first establish explicit ownership and contracts; moving files solely to make the tree visually match the target diagram would add risk without a demonstrated benefit.

## Next gated step

Audit the six active operational scripts and their exact workflow/test/documentation callers. If one script is genuinely self-contained, prepare a single-file migration with a compatibility wrapper and regression tests. Otherwise retain `scripts/` and move to a more useful contract improvement. No source, proof, report, experiment or data file is authorized to move by this matrix.
