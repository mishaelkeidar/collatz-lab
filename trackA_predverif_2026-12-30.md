# Track A — `pred_gt_of_verification` formalized (extra session, 30 Dec 2026 morning)

No proof of the Collatz conjecture, no novelty claim. This closes, in
Lean, the paper argument of track B (08:00 bridge session, direction
21): the two external hypotheses `hmin`/`hpred` of
`segment_bound_of_cycle` (`Bridge.lean`) follow from the cited
verification in accelerated form (V) + nontriviality + Hercher's
Lemma 9. (V) itself remains a cited hypothesis, stated explicitly;
the `2^71` verification and its conversion from the standard map to
accelerated form are **not** proved here.

## What was done

New file `collatz-lean/CollatzLean/PredVerification.lean` (305 lines),
registered in the library root `CollatzLean.lean`. No other Lean file
edited (in particular not `SegmentBound.lean`, `CycleBlocks.lean`,
`ExtraChain.lean`, `CycleSBound.lean`). Import is
`CollatzLean.Bridge` only (specific modules transitively, never all
of Mathlib).

## Exact statements proved (namespace `CollatzFormal`)

- `CitedVerification (X0 : ℕ) : Prop :=
  ∀ y, y % 2 = 1 → 0 < y → y ≤ X0 → ∃ t, accel^[t] y = 1`
  — (V) as an explicit hypothesis; `citedVerification_iff` is the
  `Iff.rfl` unfolding, so nothing is hidden in the definition.
- `accel_iterate_one (t) : accel^[t] 1 = 1`.
- `accel_iterate_cycle (hstep) (j t) : accel^[t] (x j) = x (j + t)`.
- `cycle_ne_one_of_exists_ne_one : 1 ≤ K → hstep → hperiod →
  (∃ j, x j ≠ 1) → ∀ j, x j ≠ 1` (nontriviality at one index spreads
  to all indices; this is the only place periodicity is used).
- `gt_of_merge_into_cycle` (core merge lemma): odd positive `q` with
  `accel^[s] q = x j`, nontrivial cycle, (V) ⟹ `X0 < q`. Proof:
  if `q ≤ X0`, (V) gives `accel^[t] q = 1`, and `accel^[s+t] q`
  computed in the two orders gives the cycle value `x (j + t) = 1`.
  No case split on `t` vs `s` is needed (slightly simpler than the
  paper version), and no minimality.
- `min_gt_of_verification : … → (∃ j, x j ≠ 1) →
  CitedVerification X0 → ∀ j, (X0 : ℝ) < (x j : ℝ)`
  — exactly `hmin` of `segment_bound_of_cycle` with `X0 : ℕ` cast
  to `ℝ` (merge with `q = x j`, `s = 0`).
- `pred_gt_of_verification : … → (∃ j, x j ≠ 1) →
  CitedVerification X0 → ∀ y k, (∃ j, y = x j) → 1 ≤ k →
  2 ^ k ∣ y + 1 → 3 ≤ accelExp (accel^[k - 1] y) →
  (X0 : ℝ) + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)`
  — exactly `hpred` of `segment_bound_of_cycle`, same cast.
  Maximality (`exists_odd_a_of_terminating`) gives `y + 1 = 2^k * a`,
  `a` odd; `accelExp_peak_ge_three_iff` turns `ell ≥ 2` into
  `4 ∣ a * 3^k - 1`; Lemma 9 then supplies the merging odd
  predecessor: `q = (y - 1) / 2` after `k` steps if `k ≥ 2`
  (`accel_iterate_merge_predecessor`), `q = (y - 1) / 4 ≤ (y - 1) / 2`
  after 1 step if `k = 1` (`accel_merge_predecessor_k_eq_one`).
  Boundary `pred = X0` is excluded directly because (V) is `≤ X0`;
  no mod-3/mod-4 boundary argument needed.
- `segment_bound_of_cycle_of_verification`: same conclusion as
  `segment_bound_of_cycle` (existence of `m, T`, `m = m_loc`,
  reciprocal-sum identity, segment bound, full-period bound
  `< ((97m + 73)/54) / X0`), with hypotheses: cycle data,
  `∃ j, x j ≠ 1`, `0 < X0`, `CitedVerification X0`. It is literally
  `segment_bound_of_cycle` fed with the two theorems above, so the
  `hmin`/`hpred` shapes are not weakened — the only specialization
  vs `Bridge.lean` is `X0` restricted from an arbitrary positive
  real to a cast natural, which is the intended `X0 = 2^71` form.

## Adversarial check (trivial cycle)

`citedVerification_one : CitedVerification 1` (proved outright), and
`trivial_cycle_without_nontriviality`: the trivial cycle `x ≡ 1`
satisfies odd/positive/step/period hypotheses at `K = 1` **and**
`CitedVerification 1`, but `¬ ∃ j, x j ≠ 1` and the `hmin`
conclusion `¬ (1 : ℝ) < x 0` is false for it. So nontriviality is
exactly the hypothesis excluding the trivial cycle; it cannot sneak
through, and dropping it would make the derived `hmin` false.
Minimality is not used anywhere (consistent with track B's `3n - 1`
counterexample showing it cannot replace (V)).

## Verification

- `lake build CollatzLean.PredVerification` passes;
  full `lake build` passes (4685 jobs).
- `grep -n "sorry\|admit" CollatzLean/PredVerification.lean`: no hits.
- `#print axioms` on all ten declarations: only
  `[propext, Classical.choice, Quot.sound]`.

## What failed / friction

Only tactic-level: `Function.iterate_succ_apply'` orientation,
`Nat.add_comm` argument order, and binder-type inference for the
constant trivial cycle (fixed by annotating `fun _ : ℕ => (1 : ℕ)`).
No mathematical gap was found in track B's paper proof; the merge
step formalized as stated (in fact without its `t ≤ k` / `t > k`
case split).

## What remains cited / open

- (V) at `X0 = 2^71`: the cited computational verification plus its
  conversion to accelerated form — packaged as `CitedVerification`,
  not proved. Instantiating `segment_bound_of_cycle_of_verification`
  at `2^71` is conditional on exactly that.
- The segment bound is still not connected to the `m_loc ≥ 92`
  chain; divergent orbits untouched.

## Next step

Connect `segment_bound_of_cycle_of_verification` to the
`m_loc ≥ 92` chain (with `CitedVerification (2^71)` and
Simons–de Weger as the named cited inputs), or formalize the
standard-map → accelerated-form conversion so (V) can be stated in
the form the cited verification actually provides.
