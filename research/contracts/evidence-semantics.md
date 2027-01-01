# Evidence semantics and proof-status boundary

## Purpose

These contracts keep execution results, artifact verification, mathematical evidence, and formal proof status distinct. A completed computation is not a proof of a theorem. Reproducibility, successful parsing, checksum validation, and successful website publication are not proof-checking events.

## Experiment results

`experiment-result.schema.json` describes an execution record. Its `status` is limited to execution outcomes (`completed`, `partial`, `failed`, `invalid`, or `inconclusive`). It intentionally has no `proved` value.

Its optional `verification_status` concerns validation of the experiment artifact or reproducibility record only. In particular, `verified` must not be interpreted as a formal mathematical proof.

## Proof results

`proof-result.schema.json` describes a proof-checking result. A record whose status is `proved` must include `formal_validation` with:

- validator fixed to `Lean`;
- project path fixed to the repository's sole authoritative Lean/Lake project, `collatz-lean`;
- the exact command used;
- the code revision checked; and
- a successful checker result.

A toolchain label, source-file list, experiment output, or human assertion alone is insufficient. The schema records provenance; it does not itself execute Lean or certify that a submitted record is truthful. The repository's CI and review process must validate the referenced run and revision before accepting a proof-status claim.

Conditional, incomplete, failed, and unchecked proof records remain distinct and must preserve their assumptions, axioms, and limitations.

## Evidence records

Evidence classes remain explicit: `lean_formal`, `paper_proof`, `reproducible_computation`, `conditional`, `heuristic`, `open_problem`, and `literature_source`. These labels describe the kind of support for a claim; they do not automatically upgrade the claim's status. Every evidence record must retain limitations and a verification status.

## Non-goals and safety

- This contract change does not modify existing research claims, theorem statements, assumptions, axioms, experiment outputs, or historical records.
- It does not assert that any existing result has been formally proved.
- It does not automatically validate the external command or commit named in a proof record.
- The schemas are normative data contracts; enforcement of truthfulness still requires CI checks and provenance review.
- Schema changes require versioning and regression tests. Breaking changes require a new schema version rather than silently changing historical records.
