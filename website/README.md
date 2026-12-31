# Collatz Lab Explorer

The public-facing interactive website for Collatz Lab.

## Current foundation

- Responsive research/exploration landing page.
- Exact positive-integer trajectory calculator using JavaScript `BigInt`.
- Native WebGL 3D trajectory scene with orbit, zoom, point selection, keyboard controls, and a separate 2D fallback; no third-party runtime dependency.
- Step playback, single-step, reset, copyable sequence and configurable iteration cap.
- 2D trajectory plot and native WebGL 3D scene with orbit, zoom, point inspection and an accessible 2D fallback.
- Clear distinction between finite observations and mathematical proof.
- Filterable claim ledger, mathematical notation guide, and a dedicated Research Paths hub summarizing Tracks A/B/C with links to source reports and primary artifacts.
- Links to the canonical repository research ledger, Lean formalization and experiments.
- Provenance-aware Data & Performance dashboard with generated read-only metrics, warning-history chart, and live public GitHub Actions status.
- Metrics snapshots are generated during Pages packaging from canonical repository files; source blob SHAs and snapshot freshness are exposed. Stale claim snapshots are explicitly flagged.

## Run locally

No build step or package installation is required. Serve this directory with any static HTTP server, for example:

```bash
python3 -m http.server 8000 --directory website
```

Then open http://localhost:8000.

## Important

The spatial view uses a small native WebGL renderer (no external 3D library). Its display coordinates are iteration, within-trajectory normalized log-value, and parity layer; these coordinates are for visualization only and do not encode a mathematical embedding. Up to 1,800 trajectory points are rendered. A separate 2D view remains available when WebGL is unavailable or for users who prefer it. The site does not run research searches, access checkpoints, or claim that any finite trajectory proves the conjecture.

See [the product and architecture specification](../docs/WEBSITE_PRODUCT_SPEC.md).
