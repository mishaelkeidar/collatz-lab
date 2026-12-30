# collatz-lean
Lean 4 formalization work for the Collatz cycle bounds in
`~/workspace/collatz/proof_notes.md`. Toolchain and Mathlib are pinned
(`lean-toolchain`: Lean v4.37.1; `lakefile.toml` / `lake-manifest.json`:
Mathlib v4.37.1). Build with `lake build` (PATH must include
`~/.elan/bin`). Imports are specific Mathlib modules only, never all of
Mathlib.

## Headline result

`CollatzFormal.m_loc_ge_93_of_cited` (`CollatzLean/KqExclusion.lean`):
`93 ≤ m_loc` for a nontrivial accelerated cycle, modulo explicit
hypotheses stated in the theorem — the cited Simons–de Weger opening
and upper-bound formula, `hmin`/`hpred` at `2^71`, and two paper inputs
not yet formalized (`hKq92`: `m_loc = 92 → K = plateauK0`; `hTwin92`:
the `T`-window at a smallest block). This is not a proof of the Collatz
conjecture. See the audit of 30 Dec 2026,
`~/workspace/collatz/trackB_audit_2026-12-30.md`, for the exact
hypothesis list and known interface caveats.

## Module map

Main chain (transitive imports of `KqExclusion`, 16 modules):
`CycleBound → Connection → Runs → RunEnd → HercherLemma9`, plus
`SegmentBound`, `ExtraChain → CycleSBound`, `CycleBlocks`, `Bridge`,
`DeltaEnclosure`, `MlocChain`, `Extra5ChainsA` (the 41 extra5 chains,
`m_loc = 50..90`), and `KqChecker → KqDfsCert → KqExclusion` (the
`K = q` exclusion at `m_loc = 92`).

Side branches (proved, built by the root module, not consumed by the
headline theorem): `Extra5ChainsB` (independent certificate-checker
proof of the same `m_loc ≤ 90` exclusion), `Extra5Assembly` +
`PredVerification` + `VerificationConversion` (assembly of
`m_loc ≥ 92` from `StandardVerification (2^71)` + nontriviality),
`BlockCount/BlockIterate/BlockList/BlockAffine`, `JointClass`,
`NextRun`, `HistoryMerge`, `MersenneObstruction`, `NegativeCycles`,
`NegativeCycleEq`, `NegativeConnection`, `Rotation`, and the template
leftover `Basic` (`def hello`).

Every module except `Basic` opens with a header stating what is proved,
what remains cited/hypothesized, and its imports. Most files end with
`#print axioms` checks; only `propext`, `Classical.choice`, `Quot.sound`
(or no axioms) should appear — never `sorryAx`.
