# Track C — Lean formalization, 29 December 2026 (extra session 7)

Both offered tasks were done: (1) finite residue counting for one
block, and (2) two consecutive blocks as a single residue class
(with finite counts for two blocks as a corollary).  Infrastructure
formalization only; the Collatz conjecture remains open and nothing
here is a proof of it, nor any contact with divergent trajectories
or the `2^71` verification bound.

## What was checked

- Read the Track C parts of sessions extra4–extra6 in
  `proof_notes.md` and `JointClass.lean` in full (the single-block
  class iff: `BlockAtLeast t s r x ⟺ x % 2^(t+s+r+2) = c`,
  `BlockExact` modulo `2^(t+s+r+3)`, `c` odd existential).
- New files compile standalone (`lake env lean`) and the whole
  library builds: `lake build` completed successfully, 2281 jobs,
  including Track A's `ExtraChain.lean` (already present and in the
  root when checked; I appended my two imports after it and did not
  touch that file).
- No `sorry` anywhere in the two new files (grep clean, not even in
  comments).  `#print axioms` on all 18 new theorems: only
  `propext`, `Classical.choice`, `Quot.sound`.
- Imports are specific only: `BlockCount.lean` imports
  `CollatzLean.JointClass` + `Mathlib.Data.Finset.Card`;
  `BlockIterate.lean` imports only `CollatzLean.BlockCount`.
  Never all of Mathlib.
- Concrete kernel-checked sanity examples in both files (below).

## What was proved formally

### `CollatzLean/BlockCount.lean` (178 lines, 7 theorems)

- `card_range_filter_mod_pow_two`: one residue class `c < 2^m`
  modulo `2^m` has exactly `2^(N-m)` lifts to `Finset.range (2^N)`
  for `m ≤ N`, via the explicit parametrization `j ↦ c + 2^m * j`
  (`Finset.card_image_of_injOn`).
- `card_range_filter_of_residue_class`: any predicate that is
  exactly one such class has exactly `2^(N-m)` realizations in
  `range (2^N)`.  The filter over the (undecidable) block predicate
  uses `open Classical in` / `Classical.propDecidable`; the proof
  identifies that filter, as a `Finset`, with the decidable
  congruence filter, so the count does not depend on the instance.
- `blockAtLeast_count_range` / `blockExact_count_range`: for
  `s ≥ 1`, exactly `2^(N-(t+s+r+2))` residues `x < 2^N` realize
  `BlockAtLeast t s r` (for `N ≥ t+s+r+2`), and exactly
  `2^(N-(t+s+r+3))` realize `BlockExact t s r`.
- `blockAtLeast_count_mul` / `blockExact_count_mul`: count times
  `2^(t+s+r+2)` (resp. `2^(t+s+r+3)`) equals `2^N` — the exact
  finite proportion `2^(-(t+s+r+2))` (resp. `2^(-(t+s+r+3))`) at
  every finite scale.  No limit/density notion is introduced.
- `block_count_concrete`: `t=2, s=1, r=2, N=10`: 8 at-least and 4
  exact realizations below 1024.

### `CollatzLean/BlockIterate.lean` (516 lines, 11 theorems, 3 defs)

Definitions: `TwoBlocksAtLeast t₁ s₁ t₂ s₂ r₂ x` =
`BlockAtLeast t₁ s₁ t₂ x ∧ BlockAtLeast t₂ s₂ r₂ (accel^[t₁+1] x)`;
`TwoBlocksExact` with `BlockExact` for the second block.  (The
first block's next-run parameter is forced to be `t₂` by the second
block's maximal run, so it is not free; note this also makes the
first block's next run exactly `t₂`.)  `TwoBlocksGen` abstracts the
second block as one affine divisibility `2^M ∣ 3^(t₂+1)*u₂ + d₂`
on the landing cofactor, covering both forms.

Key algebra: with `x+1 = 2^(t₁+1)*u₁`, `y+1 = 2^(t₂+1)*u₂`
(`y = accel^[t₁+1] x`), the ending-step identity gives
`3^(t₁+1)*u₁ + 2^s₁ - 1 = 2^(s₁+t₂+1)*u₂` — the quotient in the
first block's divisibility *is* the second block's cofactor.
Pulling the unique `u₂`-class modulo `2^M` back through this
equation is one affine divisibility on `u₁` modulo
`2^(s₁+t₂+1+M)` (`affine_dvd_of_two_block_eq`,
`exists_u2_of_affine_dvd`, constant term odd so the existing
2-adic lifting `exists_odd_dvd_odd_mul_add` supplies the
representative).

- `twoBlocksGen_iff_exists`: two-block transition ⟺ odd cofactors
  `u₁, u₂` linked by the displayed equation with `u₂` satisfying
  the second divisibility.
- `twoBlocksGen_residue_class`: generic single odd class modulo
  `2^(t₁+1+(s₁+t₂+1+M))`, given one representative cofactor.
- `twoBlocksAtLeast_residue_class`: single odd class modulo
  `2^(t₁+s₁+t₂+s₂+r₂+3)` (iff, uniqueness and realizability of
  every member included), for `s₁, s₂ ≥ 1`.
- `twoBlocksExact_residue_class`: single odd class modulo
  `2^(t₁+s₁+t₂+s₂+r₂+4)`.
  The exponent is exactly the first block's `t₁+s₁+t₂+2` plus the
  second block's extra `s₂+r₂+1` (resp. `+2` exact): each block
  costs exactly its parameters, no more.
- `twoBlocksAtLeast_count_range` / `twoBlocksExact_count_range`:
  exact finite counts `2^(N-(t₁+s₁+t₂+s₂+r₂+3))` /
  `2^(N-(t₁+s₁+t₂+s₂+r₂+4))` in `range (2^N)`, via BlockCount.
- `twoBlocksExact_class_concrete`: parameters `(2,1,2,1,0)` give
  the class `231 mod 1024` (`x=231` lands at `391`, `391+1=8*49`,
  shifted divisibility `8 ∣ 27*49+5=1328`).

Library root `CollatzLean.lean` now also imports
`CollatzLean.BlockCount` and `CollatzLean.BlockIterate`
(appended after Track A's `ExtraChain` import).

## What failed / did not close — honest gaps

- Nothing in the two assigned tasks failed; both closed in full
  (at-least and exact forms, counts included).
- The class representative `c` is still existential (from the
  lifting representative), as in `JointClass.lean`; no closed form
  via the inverse of `3^(t+1)` modulo a power of 2.
- Density as a limit (`Tendsto`, asymptotic density, probability
  measure) is not formalized — only the exact finite count /
  proportion at every scale `N`, from which a density would follow.
- Only two consecutive blocks, not an arbitrary finite sequence:
  the generic core suggests an induction over a list of block
  parameters (exponent = sum of parameters + number of blocks + 1,
  resp. +1 more for exact last block), but that induction is not
  formalized.
- Hypotheses `s₁, s₂ ≥ 1` are required throughout (ending exponent
  at least 2), inherited from the single-block theory.
- This is purely local 2-adic infrastructure: it says prescribed
  finite block patterns are exactly one residue class with the
  expected finite frequency.  It does not constrain any individual
  orbit, rule out divergent trajectories, or interact with cycle
  bounds.

## Next step

Induct the generic pullback to a finite list of consecutive blocks
(one class, exponent additive in the parameters), which is the
form needed to talk about prescribed finite itineraries and their
exact frequencies; and/or give `c` in closed form via
`3^(t+1)`-inversion modulo `2^N`.  Either is self-contained
infrastructure; neither touches the open divergent-trajectory side.
