# Track C (Lean formalization) — 29 Dec 2026, extra session 11

## Task

Prove the connection lemma for `collatzInt`: an actual cycle of the
integer Collatz map (in particular a negative cycle) gives rise to data
satisfying the hypotheses of `NegativeCycleEq.lean`, so the cycle
equation, the sign reversal `2^A < 3^m`, and the bound
`min |x_i| ≤ m·3^(m−1)` apply to a genuine negative `collatzInt` cycle.
This was the explicitly unproved link left by the 14:00 session.

## What was checked first

- `SYSTEM.md`, the last two session entries of `proof_notes.md`
  (extra session 10 and the 14:00 session), `NegativeCycles.lean` and
  `NegativeCycleEq.lean` in full, and `Connection.lean` for the
  positive-side pattern (choice-defined accelerated map + uniqueness +
  payoff theorem applying the abstract bound).
- Baseline `lake build` passed before starting (4667 jobs at that
  moment; a concurrent track's `SegmentBound.lean` appeared during the
  session, bringing the final build to 4673 jobs — not touched here).

## What was proved formally

New file `collatz-lean/CollatzLean/NegativeConnection.lean`
(581 lines, added to the library root `CollatzLean.lean`). It imports
only the three project files `NegativeCycles`, `NegativeCycleEq`,
`Connection` (specific Mathlib modules transitively, never all of
Mathlib). No `sorry` in code (only the word in the axiom-audit
comment). `lake build` passes; `#print axioms` on all 20 listed
theorems shows only `propext`, `Classical.choice`, `Quot.sound`.

Construction, mirroring `Connection.lean`:

- `exists_pow_two_mul_odd_int` / `pow_two_mul_odd_int_unique`: 2-adic
  decomposition over ℤ with sign preserved, and its uniqueness (via
  `natAbs` and the Nat uniqueness from `Connection.lean`).
- `accelInt` / `accelIntExp`: accelerated odd-to-odd map on odd
  integers by classical choice; `accelInt_spec` gives `1 ≤ a`, oddness,
  `2^a · accelInt x = 3x + 1`, and sign preservation (odd negative ↦
  odd negative, since `x ≤ −1` gives `3x + 1 ≤ −2`);
  `accelInt_unique` makes the choice immaterial.
- `collatzInt_iterate_accelInt`: one accelerated step is exactly
  `accelIntExp x + 1` steps of `collatzInt`.
- `exists_accelInt_iterate_of_collatzInt_iterate` (the core): any
  odd-to-odd run `collatzInt^[t] u = v`, `t ≥ 1`, decomposes into
  `m ≥ 1` accelerated steps, `accelInt^[m] u = v`, with step lengths
  summing to exactly `t`. Strong induction on `t`; the first
  accelerated step must fit in the run, else the run would end at an
  even number instead of odd `v`.
- `collatzInt_cycle_accel_data` (main connection theorem): a nonzero
  periodic point `z` of `collatzInt`, period `p ≥ 1`, yields `m ≥ 1`
  and `x a : Nat → _` satisfying every hypothesis of
  `NegativeCycleEq.lean` — all `x i` odd, `1 ≤ a i`, step equation,
  `m`-periodicity (hence `x m = x 0`), all `x i` of the sign of `z`,
  every `x i` an actual orbit point `collatzInt^[t] z` — and moreover
  `∑ i < m, (a i + 1) = p` exactly, so `m` is the number of odd terms
  in one period. (Reduce to an odd point in the cycle by halving, then
  decompose the length-`p` odd-to-odd run from it to itself.)
- `neg_collatzInt_cycle` (payoff): a genuine negative cycle satisfies
  the cycle equation `x 0 · (2^A − 3^m) = cycleC a m > 0`, the reversed
  inequality `2^A < 3^m` (`A = accelPrefix a m`), and
  `∃ i < m, (x i).natAbs ≤ m·3^(m−1)` with `x i` an actual orbit
  point; also `2m ≤ p`.
- `pos_collatzInt_cycle`: positive analogue with `3^m < 2^A`, so the
  sign reversal is now a statement about actual cycles on both sides.

Sanity checks against the three known cycles (all proved, mostly by
`decide` through `accelInt_unique`):

- `accelInt`/`accelIntExp` values on all odd terms:
  `−1 ↦ −1` (exp 1); `−5 ↦ −7 ↦ −5` (exps 1, 2);
  `−17 ↦ −25 ↦ −37 ↦ −55 ↦ −41 ↦ −61 ↦ −91 ↦ −17`
  (exps 1,1,1,2,1,1,4).
- Accelerated periods `accelInt^[1] (−1) = −1`,
  `accelInt^[2] (−5) = −5`, `accelInt^[7] (−17) = −17`, i.e.
  `(m, A) = (1,1), (2,3), (7,11)`, step lengths summing to periods
  2, 5, 18.
- Bound numerically: `1 ≤ 1·3^0`, `5 ≤ 2·3^1`, `17 ≤ 7·3^6`;
  `accelPrefix` of the exponent lists is 1, 3, 11.
- `negCycle1/2/3_connection`: `neg_collatzInt_cycle` applied to
  `−1, −5, −17` with their proved periods 2, 5, 18.

## What failed or remains open (honestly)

Nothing in the assigned task failed; the connection closes fully, for
both signs, with the exact step-length accounting `∑ (a i + 1) = p`
as a bonus. What this does **not** do:

- It does not prove the three known negative cycles are the only ones,
  that every negative integer reaches one of them, or that no negative
  trajectory diverges. The bound `min |x_i| ≤ m·3^(m−1)` grows with
  `m`, so by itself it excludes no large-`m` cycle.
- The zero cycle is excluded (`z ≠ 0`); it has no odd terms, so the
  accelerated formalism does not apply to it. This is the only integer
  cycle not covered.
- No proof of the Collatz conjecture, obviously; this is one formal
  link on the negative side, parallel to the positive-side connection.

## Suggested next step

Two cheap formal corollaries now within reach: (1) classify `m = 1`
negative cycles in Lean (bound gives `min |x_i| ≤ 1`, odd negative, so
the cycle is the `−1` cycle); (2) formalize the arithmetic half of the
`m ≥ 16` floor for a hypothetical fourth cycle — if `min |x_i| > 10^8`
then `m·3^(m−1) > 10^8` forces `m ≥ 16` (since `15·3^14 < 10^8`) —
keeping the `−10^8` verification itself as an explicitly cited
computational input, not a Lean theorem. Beyond that, the negative
side needs a genuinely new ingredient (Diophantine constraints on
`2^A < 3^m` with `A ≥ m`, e.g. `accelIntExp x = 1 ↔ x ≡ 3 (mod 4)` for
negative odd `x`, the mirror of `accelExp_eq_one_iff`), just as the
positive side did.
