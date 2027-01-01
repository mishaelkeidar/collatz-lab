# Data Contracts

Versioned JSON Schemas for records exchanged across research, computation, formal, and runtime layers. Changes require compatibility notes and regression tests.

See [evidence semantics](evidence-semantics.md) for the mandatory distinction between experiment execution, artifact verification, evidence classes, and formal proof status.

See [run provenance contract design](run-provenance-design.md) for the provenance model and rollout boundaries.

The additive [RunManifest v1.1.0 schema](run-manifest-1.1.0.schema.json) defines the new provenance envelope for future run records. The original [RunManifest v1.0.0 schema](run-manifest.schema.json) remains unchanged for compatibility. Schema validation checks structure and declared formats only; it does not authenticate a run, recompute hashes, establish reproducibility, or prove a theorem.

See [RunManifest writer and verifier](run-manifest-io.md) for the opt-in v1.1.0 utilities and their verification limits.
