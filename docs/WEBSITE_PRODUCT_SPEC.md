# Collatz Lab Explorer — Product & Architecture Specification

**Status:** Foundation specification  
**Repository:** `mishaelkeidar/collatz-lab`  
**Scope:** Public-facing interactive website and repository showcase  
**Research integrity:** The website is an interface to documented research; it is not evidence for the conjecture.

## Product vision

One responsive website with two connected levels of depth:
- **Explore:** welcoming explanations, interactive experiments, animated trajectories, and visual discovery for newcomers.
- **Research:** precise claim status, methods, reproducibility, formalization, datasets, limitations, and links to primary repository artifacts.

Visitors can move from a plain-language explanation to the exact research record without changing products or losing context.

## Product principles

1. **Truth before spectacle.** Never imply that finite computation proves the conjecture or that a conditional result is unconditional.
2. **Provenance for every metric.** Each research metric must identify its source file, generation time, code revision, tested range, and evidence class.
3. **Separate live operational state from research state.** CI status, site build status, experiment progress, and mathematical evidence are distinct.
4. **Progressive disclosure.** Beginner explanations first; exact definitions, hypotheses, and caveats one click deeper.
5. **Accessible by default.** Keyboard navigation, semantic HTML, contrast, reduced-motion support, mobile layouts, and non-WebGL fallbacks.
6. **No destructive coupling.** The website reads published snapshots and does not write to research checkpoints or launch production searches.
7. **Reproducibility.** Interactive calculations disclose their algorithm, bounds, and whether they run locally in the browser or come from a published experiment.

## Information architecture

### Primary navigation
- **Home:** project identity, short explanation, key entry points, latest verified snapshot.
- **Explore:** single-number Collatz calculator, trajectory timeline, compare mode, range explorer (bounded and explicitly finite).
- **3D Lab:** spatial trajectory and density views, camera controls, selectable points, accessible 2D fallback.
- **Research:** claim ledger, research tracks, definitions and notation, methods, limitations, literature/references.
- **Data & Performance:** published computation summaries, runtime and memory reports, data freshness and provenance.
- **Reproducibility:** environment, commands, artifacts, version and checksum metadata.
- **About:** project goals, status, citation and contribution guidance.

### Home page hierarchy
1. Distinctive hero with clear statement that Collatz remains an open problem.
2. Interactive sample trajectory, not a fabricated research result.
3. Explore / Research dual entry points.
4. Verified project facts from the canonical status ledger.
5. Research tracks and reproducibility.
6. Latest update timestamp only when backed by generated metadata.
7. Footer with repository, license, references, and research caveat.

## Interactive features

### Trajectory explorer
- Accept positive integer input; reject zero, negatives, malformed and excessively long values.
- Use exact integer arithmetic (BigInt in browser).
- Apply the standard map: even n -> n/2; odd n -> 3n+1.
- Display sequence, step count, peak, peak index, stopping time (only if 1 is reached within the configured cap), and a logarithmic chart for large dynamic ranges.
- Configurable maximum steps; reaching the cap is reported as **limit reached**, never as divergence.
- Pause/resume/step controls and copyable sequence.
- Explain that a single finite trajectory is not a proof of the conjecture.

### Compare and range tools
- Compare only bounded user-selected samples.
- Label every aggregate with its exact interval, count, algorithm version and generation time.
- Never imply that sampled data covers all positive integers.

### 3D Lab
- Render trajectory points/segments in a spatial scene with orbit, zoom, selection, and hover details.
- Define the coordinate mapping mathematically and document it.
- Provide a 2D alternative and textual selected-point details.
- Respect reduced-motion preferences and disable expensive effects on constrained devices.
- Never use 3D decoration to imply mathematical significance that is not present in the data.

## Research data contract

The website consumes versioned, machine-readable snapshots, initially JSON:
- `schema_version`
- `generated_at_utc`
- `source_commit`
- `generator_version`
- `evidence_class`
- `tested_domain` (exact bounds and exclusions)
- `metrics`
- `artifacts` (repository-relative links)
- `limitations`

Required evidence classes: `lean_verified`, `paper_proof`, `finite_computation`, `conditional`, `heuristic`, `open`.

A metric without provenance is omitted or marked unavailable. Do not scrape arbitrary log text and present it as authoritative. Snapshots are immutable per generation and published atomically; the site must remain usable if the latest snapshot is absent or stale.

## Research claims currently safe to surface

Read `STATUS.md` as the canonical claim ledger. The currently documented high-level statements include:
- The Collatz conjecture remains open; no proof is claimed.
- The possibility of a divergent positive trajectory remains unresolved.
- The documented `m_loc ≥ 92` and `m_loc ≥ 93` claims are conditional and carry the exact dependencies and qualifications in STATUS.md.
- The documented `m_loc ≥ 94` result is conditional, not Lean-verified, and not claimed as novel.
- Search through `10^10` is finite computation only.
- Any claim about novelty is withheld pending a complete literature review.

The site must load exact claim wording and caveats from a generated/maintained claim dataset rather than rewriting these claims loosely.

## Technical architecture

### Foundation
- Static, dependency-light web application under `website/`.
- Semantic HTML, CSS design tokens, and modular JavaScript.
- Exact browser arithmetic via BigInt.
- Canvas/SVG for 2D charts; WebGL/Three.js may be introduced in a later isolated 3D milestone after accessibility and performance requirements are tested.
- Static hosting compatible with GitHub Pages; no server or secrets required for the initial experience.

### Later evolution
- Introduce a typed framework only if route complexity, data loading, or component reuse justifies it.
- Keep data generation in separate scripts/workflows, not in the visitor's browser.
- Publish versioned snapshots as static artifacts.
- Add a read-only API only if static snapshots are insufficient.

## Visual design system

- Dark scientific canvas with restrained indigo/cyan/violet accents.
- High-contrast typography, generous spacing, clear hierarchy, restrained glow.
- Color is never the only way to communicate status; use text labels and icons.
- Distinct visual language for educational exploration versus formal research records.
- Motion is purposeful, optional, and reduced-motion aware.
- Mobile-first responsive navigation and charts.

## Quality, security, and performance gates

- HTML validation and link checks.
- JavaScript syntax and unit tests for trajectory edge cases (1, even, odd, powers of two, large BigInt, step cap).
- Accessibility checks: keyboard-only flow, labels, focus states, contrast, reduced motion, screen-reader text.
- Responsive tests at mobile/tablet/desktop widths.
- No third-party runtime dependency unless reviewed and pinned.
- Content Security Policy and restrictive permissions when hosting configuration allows.
- No secrets, write tokens, or privileged GitHub credentials in client code.
- Performance budget: fast first render, lazy-load 3D, avoid blocking main thread, cap particle/point counts.
- Data validation: schema, timestamp, source SHA, exact bounds, evidence class, and artifact existence.

## Delivery phases

1. **Foundation (this PR):** product spec, static site shell, functional exact trajectory explorer, accessible visualizations, research caveat.
2. **Repository integration:** README portal, architecture/data contracts, static hosting workflow, preview and link checks.
3. **Research content:** generated claim ledger, notation glossary, research track pages, references and reproducibility.
4. **Analytics:** validated versioned metrics, performance reports, provenance and freshness indicators.
5. **3D Lab:** dedicated spatial scene, camera/selection controls, 2D fallback and performance gates.
6. **Hardening:** accessibility, browser matrix, security headers, visual regression, content audits and release process.

## Out of scope for this foundation

- Proving or claiming to prove the Collatz conjecture.
- Launching or modifying research computations/checkpoints.
- Editing `src/search.c`, `data/`, Lean proof sources, or canonical research outputs.
- Publishing unverified or unreviewed claims as established results.
- Creating a backend or collecting visitor data.
