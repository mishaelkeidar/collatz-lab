# Artifact dependency graph — architecture migration checkpoint

**Audited revision:** `ab0aa0e25117f96cf41d4a7145e53ea222339165` plus the Pages-trigger hardening commits recorded after it.
**Purpose:** identify the repository paths that must move together, remain immutable, or be regenerated if the project directory architecture changes.
**Scope:** all 110 tracked Markdown reports under `reports/`; the root research/status/reproducibility documents; the website pages, data snapshot and build scripts; the tracked data artifacts; experiment producers and consumers checked below; CI and maintenance workflows.
**Limit:** this is a source-level dependency map. It does not re-run experiments, regenerate outputs, validate every external link, or claim that every untracked/external consumer has been discovered.

## 1. High-level graph

```mermaid
flowchart TD
    PN["proof_notes.md<br/>dated research journal"] --> R["reports/**<br/>110 Markdown reports"]
    PN --> E["experiments/**<br/>reproducible computation"]
    R --> E
    R --> L["collatz-lean/**<br/>authoritative Lean project"]
    R --> D["data/**<br/>committed outputs and checkpoints"]
    S["STATUS.md<br/>canonical claim/status ledger"] --> C["website/data/claims.json<br/>curated claim snapshot"]
    C --> DB["website/app.js + dashboard.js"]
    S --> M["scripts/build_website_metrics.py"]
    P["data/lean_perf_baseline.json"] --> M
    PR["data/lean_perf_report.json"] --> M
    WH["data/lean_warnings_history.json"] --> M
    M --> MJ["website/data/metrics.json<br/>generated, not tracked"]
    MJ --> DB
    DB --> API["GitHub Actions public API<br/>live status, browser-side"]
    W[".github/workflows/pages.yml"] --> M
    W --> SITE["GitHub Pages artifact"]
    DB --> SITE
    CL["scripts/cleanup_old_root.sh"] --> E
    CL --> R
    CL --> D
```

The three evidence layers must remain distinct: mathematical proofs in Lean, finite/computational results and their source programs, and operational website/CI snapshots. The graph does not promote a computation to a proof.

## 2. Research journal, reports, and source relationships

- `proof_notes.md` is the chronological research hub. It points to Track A/B/C reports, experiment scripts, `src/` programs, `data/search_checkpoint.txt`, the legacy `lean/Collatz.lean`, and the authoritative `collatz-lean/` modules. It contains dated provenance and should not be mass-rewritten during a directory move.
- The 110 Markdown reports form a connected history rather than independent leaf documents. The report scan found report-to-report links (for example, Track B's 20:00 report links to the Track C bitlaw report; Track C's AM report links to the cycle-bound formalization; synthesis and unified-audit reports link to their component reports).
- Track A/B/C reports point to their corresponding experiment sources when the report is a computational record. Several reports also point directly to Lean modules; examples include `Composition93.lean`, `CycleBound.lean`, `NegativeCycles.lean`, `Bridge.lean`, `MinimalCounterexample.lean`, `PaperInputs93.lean`, and `VerificationConversion.lean`.
- Some reports cite more than one program, including a separate reproducer. Preserve these distinctions: e.g. `trackA_kqrepro_2026-12-30.md` distinguishes the original `trackA_kq_2026-12-30.py` from `trackA_kqrepro_2026-12-30.py`.
- `reports/audit_bridge_2026-12-30/` is a mixed artifact directory containing `Audit.lean`, `Audit_output.txt`, and `audit_controls.py`; it is not just a set of prose reports.
- `STATUS.md` is the canonical claim ledger and links claims to reports, source programs, checkpoints, and the legacy search implementation. `REFERENCES.md` links literature/context to research reports and Lean modules. `SYSTEM.md`, `RESEARCH_SYSTEM.md`, and `next_session_queue.md` also refer to selected reports and operational records.
- `REPRODUCIBILITY.md` preserves a historical command/inventory table and many explicit source/report/output pairs. Its inventory is a historical snapshot: 72 entries (69 Python + 3 C), all still present. The current `experiments/` + `src/` tree has 83 sources (80 Python + 3 C); the 11 additional experiment files are documented in `experiment-reference-map.md`. Do not rewrite historical rows merely to make the counts match.

### Historical and compatibility-sensitive paths

- `lean/Collatz.lean` remains a legacy candidate, but it is explicitly referenced in research records. It must not be deleted or moved until a separate proof/reference audit authorizes it.
- `src/collatz.py` and `src/cycle_check.py` are compatibility entry points around canonical code in `core/mathematics/`; keep their import/CLI behavior stable.
- `collatz-lean/` is the one authoritative independent Lean/Lake project. Do not create a second Lake root or move it into a nested architecture folder.
- `scripts/cleanup_old_root.sh` has a `PAIRS` mapping from old root-level names to their current destinations. The old-name side is historical migration provenance; the destination side is an active dependency. Update only with dedicated safety review and tests.

## 3. Committed data artifacts and producer/consumer edges

| Artifact | Producer or provenance | Consumers / links | Migration rule |
|---|---|---|---|
| `data/cegis_potential_results.json` | `experiments/cegis_potential.py` writes repository-root `data/` JSON. | Referenced by reproducibility documentation; no in-repository executable reader identified in the focused scan. | Preserve file bytes and root-relative output destination. |
| `data/trackB_2026-12-29_2000_results.json` | `experiments/track-b/trackB_2026-12-29_2000.py` writes JSON under root `data/`. | Track B report and reproducibility record. | Keep producer, report and output association intact. |
| `data/trackB_memory_2026-12-29_results.json` | `experiments/track-b/trackB_memory_2026-12-29.py` writes JSON under root `data/`. | Track B memory report and reproducibility record. | Keep producer, report and output association intact. |
| `data/trackC_bitlaw_2026-12-29_results.json` | `experiments/track-c/trackC_bitlaw_2026-12-29.py` writes JSON under root `data/`. | Track C bitlaw report and reproducibility record. | Keep producer, report and output association intact. |
| `data/kq93_t1_certificate_2026-12-30_night.json` | Committed certificate records exact script path, command, SHA-256, input conditions and conditional status. | Track A KQ93 report and status ledger. | Treat as historical provenance; retain old command/path/hash even if a new locator is added. It explicitly does not claim a Lean certificate. |
| `data/search_checkpoint.txt` | Read/written by `src/search.c`. | `proof_notes.md`, `STATUS.md`, `SYSTEM.md`, and reproducibility documentation. | Preserve checkpoint bytes and the search program's path/format contract. |
| `data/cyclic_experiment_results.txt` | Historical captured output; current `experiments/cyclic_experiment.py` prints to stdout and does not contain a writer for this file. | Reproducibility documentation. | Do not assert that the current script regenerates it without identifying its original capture procedure. |
| `data/fourier_test_2026-12-30.txt` | Historical captured output; current `experiments/fourier_test_2026-12-30.py` has no writer for this filename. | Reproducibility documentation. | Preserve as a historical output; producer provenance remains unresolved. |
| `trackB_midday_cache.npz` (root-level, ignored/untracked cache) | `trackB_2026-12-29_midday.py` creates it with `np.savez`. | Read by `trackB_2026-12-29_extra11.py` and `trackB_2026-12-29_1400.py` (and the producer itself for cache reuse). | This is a real three-script runtime dependency. Preserve the root-relative cache path or migrate all participants atomically. It is not a committed certificate. |

No experiment was run as part of this audit. "No in-repository reader identified" is not a claim that no external or untracked consumer exists.

## 4. Website and dashboard dependency graph

### Curated research claims

- `website/data/claims.json` contains 7 curated claims and 15 artifact links.
- All 15 artifact paths were checked against the audited Git tree; none is missing.
- `website/app.js` fetches `./data/claims.json`.
- `website/dashboard.js` also fetches `./data/claims.json` and constructs GitHub blob URLs from each artifact's `path` at runtime. A moved report/module therefore requires either updating the claim JSON or preserving a compatibility path.
- The claims file states that `STATUS.md` is authoritative and that the snapshot must be reviewed when STATUS changes. It is curated, not auto-generated. The metrics builder detects staleness by comparing the claim snapshot's recorded STATUS commit with the current latest STATUS commit and exposes `claim_snapshot_current`; it does not rewrite claims.

### Generated metrics and Pages packaging

- `scripts/build_website_metrics.py` reads `STATUS.md`, `data/lean_perf_baseline.json`, `data/lean_perf_report.json`, `data/lean_warnings_history.json`, and `website/data/claims.json`.
- It writes `website/data/metrics.json`. That file is generated during packaging and is intentionally absent from the tracked Git tree; it must not be treated as a canonical committed data source.
- `website/dashboard.js` fetches the generated `./data/metrics.json` and separately polls the public GitHub Actions API in the browser. The latter is live external status, not part of the committed metrics snapshot.
- `.github/workflows/pages.yml` runs the metrics builder, validates the generated snapshot and website assets, then uploads `website/` as the Pages artifact. Deployment occurs only on `main`, not on pull requests.
- **Fixed in this architecture branch:** Pages push and pull-request path filters now include `scripts/build_website_metrics.py`, `STATUS.md`, and the three `data/lean_*.json` metric inputs, in addition to `website/**` and the Pages workflow. This prevents source-data-only changes from leaving the deployed dashboard snapshot stale. Changes to `STATUS.md` rebuild the freshness indicator; they do not automatically curate or rewrite `claims.json`.

### Website navigation

- `website/index.html` contains repository links to the `main/experiments` directory, `STATUS.md`, and selected reports.
- `website/research/index.html` links to synthesis reports, the Track B SMT report, selected Track C reports, a Lean module and the Track B synthesis-check script.
- Any future relocation of a linked source/report/module must update the corresponding site URL in the same change. Validate both HTML link targets and the deployed Pages artifact after a site-path migration.

## 5. CI and architecture-change behavior

- `.github/workflows/ci.yml` has no narrow top-level path filter. `scripts/ci_change_scope.py` classifies changed files after checkout.
- `data/` changes request Python validation; specific Lean performance/warning baselines request the full Python + Lean matrix. Unknown/unclassified paths fail closed to the full matrix.
- `experiments/` is not a safe documentation-only prefix and currently falls through to full validation. This is conservative; it does not mean the entire experiment corpus is executed by CI.
- `website/` and Markdown-only edits can skip the expensive Python/Lean lanes in the general CI policy, but Pages has its own package/validation workflow.
- `scripts/cleanup_old_root.sh` is invoked by the manual, main-only `reorganize-cleanup.yml` workflow. The workflow creates a maintenance branch and PR; preserve this historical cleanup mechanism and its mapping until explicitly superseded.
- The Pages-trigger regression test is in `tests/test_ci_contract.py` and checks both path filters and the builder's declared inputs/output. Pages packaging also validates that every curated claim artifact path exists as a repository file (`path.is_file()`), preventing a directory migration from silently publishing dead claim links.

## 6. Migration invariants

1. Preserve all report text, research dates, command lines, source hashes, certificate bytes, data outputs and checkpoint formats.
2. Never rewrite historical paths in old reports/certificates just to reflect a new directory layout. Add a current-path index or compatibility shim instead.
3. For every moved experiment, move/update its report association, producer output path, consumers/cache paths, reproducibility command, website URL and cleanup mapping in one atomic change.
4. For every moved Lean file, update imports, Lake project references, smoke tests, claim artifacts, report references and proof-integrity scans. Keep `collatz-lean/` as the only Lake root.
5. Preserve `src/` compatibility entry points unless a separately tested deprecation is approved.
6. Regenerate only derived website metrics during Pages packaging; do not regenerate or overwrite historical research results during a directory migration.
7. Keep computational evidence, conditional claims and Lean-verified theorems epistemically distinct.
8. Run the full CI matrix for architecture moves and validate the packaged Pages artifact; do not merge PR #13 without explicit user approval.

## 7. Remaining unknowns

- No exhaustive byte-level scan of every binary, Git-history object, external mirror, user clone, or untracked local artifact has been performed.
- The original writer/capture command for `data/cyclic_experiment_results.txt` and `data/fourier_test_2026-12-30.txt` is unresolved.
- External consumers of committed JSON/text outputs are unknown.
- The exact live Pages URL behavior after a future directory move still requires a deployment-level check; PR packaging validates the site but does not deploy.
- The research report graph is based on literal source references and report links; dynamic references assembled at runtime or mentioned without a path are not guaranteed to be captured.

**Decision:** the experiment corpus remains in `experiments/`. This graph provides the dependency baseline for a later, narrowly scoped move; it does not authorize moving research programs, reports, data or Lean modules now.


## Related architecture checkpoint

- [Root-level layout audit](root-layout-audit.md): disposition of all tracked root files and migration constraints.
