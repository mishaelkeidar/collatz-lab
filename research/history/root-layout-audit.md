# Root-Level Layout Audit

Checkpoint: 2027-01-01
Branch: `architecture/target-directory-structure`
Base revision inspected: `e2398158a535fe07d63e389016082e3a222d071a`

## Purpose and scope

This is a source-level classification of every tracked file directly at the repository root. It is a migration decision record, not a move plan or an assertion that all dynamic references have been exhaustively resolved. The target architecture is documented in `ARCHITECTURE.md`; the dependency baseline is `research/history/artifact-dependency-graph.md`.

## Root-file inventory and disposition

| Current path | Responsibility | Proposed disposition | Reason / migration constraint |
|---|---|---|---|
| `README.md` | Public repository entry point and interactive-lab link | Keep at root | GitHub's conventional landing page; includes asset and website links. A second README under `interfaces/readme/` may hold generated or specialized material, but must not replace this entry point. |
| `STATUS.md` | Canonical research-claim ledger | Keep at root for now | Consumed by the website metrics builder and linked by the website and other research documents. Moving it requires atomic updates to builder inputs, workflow triggers, links, and published URLs. |
| `proof_notes.md` | Chronological research journal | Keep at root for now | Referenced by `SYSTEM.md`, `RESEARCH_SYSTEM.md`, queue and research documentation; it is the designated persistent journal. |
| `REFERENCES.md` | Canonical cited-constants and literature register | Keep at root for now | Linked by the claim ledger and research system; heavily referenced by the research corpus. |
| `REPRODUCIBILITY.md` | Reproduction guide and script inventory | Keep at root for now | Public operational entry point, with many direct references to scripts, data and Lean project paths. |
| `SYSTEM.md` | Research-session operating protocol | Keep at root for now | Explicitly referenced by `RESEARCH_SYSTEM.md` and describes the project-wide workflow. |
| `RESEARCH_SYSTEM.md` | Canonical research integrity and review policy | Keep at root for now | Explicitly complements `SYSTEM.md`; references the root journal and status ledger. |
| `ARCHITECTURE.md` | Target architecture and migration invariants | Keep at root | Primary architecture entry point; moving it while architecture work is active adds link churn without improving ownership. |
| `next_session_queue.md` | Research task queue | Keep at root for now | Referenced by the session protocol and operationally expected at a stable path. |
| `requirements.in` | Direct Python dependency inputs | Keep at root | Conventional pip-tools input path; `requirements.lock` is generated from it. |
| `requirements.lock` | Fully resolved, hash-pinned dependency lock | Keep at root | Referenced by `requirements.txt` and setup instructions; tooling expects a stable root path. |
| `requirements.txt` | Compatibility/install entry point | Keep at root | Explicitly retained as the compatibility entry point and includes the lock file. |
| `.python-version` | Python runtime-version selector | Keep at root | Tooling convention; moving it would change runtime selection behavior. |
| `.gitignore` | Repository-wide generated-file and local-noise policy | Keep at root | Git convention and root-wide policy. |
 
## Top-level directories that should not be flattened or casually relocated

- `collatz-lean/` remains the sole authoritative independent Lean/Lake project.
- `lean/` is a legacy area; `lean/Collatz.lean` remains a candidate only after reference and compatibility checks.
- `src/` currently contains compatibility entry points and native code with established paths; preserve callers while canonical ownership remains in `core/`.
- `experiments/` remains canonical for the heterogeneous historical experiment corpus. The execution-contract and dependency audits did not justify moving the 80 programs into `core/experiments/`.
- `data/`, `reports/`, `website/`, `scripts/`, `tests/`, and `.github/` have producer/consumer, CI, deployment, URL, or historical dependencies already mapped in the artifact dependency graph. Any move must be subsystem-scoped and update all consumers atomically.
- `assets/` contains public visual assets referenced by repository presentation; keep stable until all README/site references are migrated together.
- `docs/` is a natural home for supplemental documentation, but it is not a reason to relocate canonical root documents whose stable paths are part of the project's interface.

## Architectural decision

**Do not move any root-level file in this phase.** The apparent neatness of moving all Markdown into `docs/` is outweighed by the existing path contracts and public GitHub conventions. Root-level documents are not merely misplaced content: several are canonical interfaces consumed by humans, automation, and the website.

The target structure can be achieved without forcing every file into a target subfolder. Keep conventional project entry points and configuration at root; place new subsystem-owned documentation under its owning target directory. If a future migration has a concrete benefit, introduce a compatibility link or stub and update all consumers in the same change.

## Next safe architectural step

Before the first physical move, complete a tracked-path ownership matrix for the remaining top-level directories and identify a single low-risk subsystem whose consumers can be updated atomically. Do not choose `experiments/`, `collatz-lean/`, `data/`, `reports/`, or `website/` as an initial move without a separate migration-specific plan and validation.
