# Collatz Lab Explorer

The public-facing interactive website for Collatz Lab.

## Current foundation

- Responsive research/exploration landing page.
- Exact positive-integer trajectory calculator using JavaScript `BigInt`.
- Step playback, single-step, reset, copyable sequence and configurable iteration cap.
- 2D trajectory plot and lightweight interactive perspective view.
- Clear distinction between finite observations and mathematical proof.
- Filterable claim ledger, mathematical notation guide, and a dedicated Research Paths hub summarizing Tracks A/B/C with links to source reports and primary artifacts.
- Links to the canonical repository research ledger, Lean formalization and experiments.

## Run locally

No build step or package installation is required. Serve this directory with any static HTTP server, for example:

```bash
python3 -m http.server 8000 --directory website
```

Then open http://localhost:8000.

## Important

The current spatial view is a lightweight perspective projection, not yet the full Three.js 3D research environment. The site does not run research searches, access checkpoints, or claim that any finite trajectory proves the conjecture.

See [the product and architecture specification](../docs/WEBSITE_PRODUCT_SPEC.md).
