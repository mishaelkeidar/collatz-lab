/-
Track A, 30 December 2026 (extra session requested by מישאל):
formalizing the paper proof of track B (08:00 bridge session,
`trackB_bridge_2026-12-30_0800.md`, direction 21) that the two
external hypotheses of `segment_bound_of_cycle` (`Bridge.lean`)

* `hmin  : ∀ j, X0 < (x j : ℝ)`, and
* `hpred : ∀ y k, (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
    3 ≤ accelExp (accel^[k - 1] y) → X0 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)`

follow from exactly three inputs:

1. the cited verification in accelerated form (V), stated below as
   the explicit hypothesis `CitedVerification X0` — this file does
   NOT prove the `2^71` verification, nor the conversion of the
   cited standard-map verification to accelerated form; (V) is the
   packaged cited input, with `X0 : ℕ` left abstract;
2. nontriviality of the cycle, `∃ j, x j ≠ 1`;
3. Hercher's Lemma 9 in accelerated form
   (`accel_iterate_merge_predecessor`,
   `accel_merge_predecessor_k_eq_one` in `HercherLemma9.lean`),
   plus maximality `exists_odd_a_of_terminating` (`Bridge.lean`)
   to obtain `y + 1 = 2^k * a` with `a` odd from `2^k ∣ y + 1`,
   and `accelExp_peak_ge_three_iff` to read `ell ≥ 2` as
   `4 ∣ a * 3^k - 1`.

Minimality of the block minimum is neither used nor sufficient
(track B's `3n - 1` counterexample: block `n = 41`, merging
predecessor `21`); the verification is the load-bearing input.

Proof idea (the merge step).  If an odd positive `q` merges into
the cycle, `accel^[s] q = x j`, and `q ≤ X0`, then by (V) some
`accel^[t] q = 1`.  Computing `accel^[s + t] q` in the two orders
gives `x (j + t) = accel^[t] (x j) = accel^[s] 1 = 1`, contradicting
nontriviality (spread to every index by periodicity).  Hence
`X0 < q`.  For `hmin` take `q = x j`, `s = 0`.  For `hpred`, Lemma 9
supplies the merging odd predecessor: `q = (y - 1) / 2` merging
after `k` steps when `k ≥ 2`, and `q = (y - 1) / 4 ≤ (y - 1) / 2`
merging after `1` step when `k = 1` (there `(y - 1) / 2` is even).
Either way `X0 < q ≤ (y - 1) / 2`, i.e. `X0 + 1 ≤ (y - 1) / 2` in
integers — the boundary `pred = X0` is excluded because (V) is
stated with `≤ X0`, so no mod-3/mod-4 boundary argument is needed.

Adversarial check: the trivial cycle `x ≡ 1` satisfies the cycle
hypotheses and even `CitedVerification 1`, but fails nontriviality,
and the conclusion `hmin` is false for it at `X0 = 1`
(`trivial_cycle_without_nontriviality` below).  So nontriviality
is exactly the hypothesis that keeps the trivial cycle out; it
cannot sneak through.

Corollary `segment_bound_of_cycle_of_verification` feeds `hmin`
and `hpred` into `segment_bound_of_cycle`, so Hercher's segment
bound for an actual cycle now holds modulo exactly (V) +
nontriviality.  This is not a proof of the Collatz conjecture:
(V) at `X0 = 2^71` remains cited, and divergent orbits are
untouched.

Imports: `CollatzLean.Bridge` (hence `HercherLemma9`, `CycleBlocks`,
`SegmentBound`) only; never all of Mathlib.
-/

import CollatzLean.Bridge

namespace CollatzFormal

open Finset

/-! ## The cited verification, as an explicit hypothesis -/

/-- The cited verification in accelerated form (V): every odd
`0 < y ≤ X0` reaches `1` under iteration of `accel`.  This is a
hypothesis packaging the cited computational verification
(`X0 = 2^71` in the intended application) together with its
conversion from the standard map to accelerated form; neither is
proved here. -/
def CitedVerification (X0 : ℕ) : Prop :=
  ∀ y : ℕ, y % 2 = 1 → 0 < y → y ≤ X0 → ∃ t, accel^[t] y = 1

/-- `CitedVerification` unfolds to exactly (V); no weakening. -/
theorem citedVerification_iff (X0 : ℕ) :
    CitedVerification X0 ↔
      ∀ y : ℕ, y % 2 = 1 → 0 < y → y ≤ X0 → ∃ t, accel^[t] y = 1 :=
  Iff.rfl

/-! ## Iterates: `1` is fixed, cycle values are iterates -/

/-- Every iterate of `1` under `accel` is `1`. -/
theorem accel_iterate_one (t : ℕ) : accel^[t] 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih, accel_one]

/-- Along a cycle `x (i + 1) = accel (x i)`, iterates of a cycle
value are later cycle values: `accel^[t] (x j) = x (j + t)`. -/
theorem accel_iterate_cycle {x : ℕ → ℕ}
    (hstep : ∀ i, x (i + 1) = accel (x i)) (j t : ℕ) :
    accel^[t] (x j) = x (j + t) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih, ← hstep (j + t)]
      congr 1

/-- Nontriviality at one index spreads to every index: if some
`x j₀ ≠ 1` then no cycle value equals `1`.  (If `x j = 1`, every
later value is `1` since `accel 1 = 1`, and periodicity moves
`j₀` past `j`.) -/
theorem cycle_ne_one_of_exists_ne_one {K : ℕ} (hK : 1 ≤ K)
    {x : ℕ → ℕ} (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hnontriv : ∃ j, x j ≠ 1) : ∀ j, x j ≠ 1 := by
  obtain ⟨j₀, hj₀⟩ := hnontriv
  intro j hj
  apply hj₀
  -- `x (j₀ + (j + 1) * K) = x j₀` by periodicity, and also `= 1`
  -- since `j₀ + (j + 1) * K = j + (j₀ + K + j₀ * K)` is past `j`.
  have hper : ∀ r, x (j₀ + r * K) = x j₀ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        rw [show j₀ + (r + 1) * K = (j₀ + r * K) + K from by ring,
          hperiod, ih]
  have hpast : x (j₀ + (j + 1) * K) = 1 := by
    have hKj : j < (j + 1) * K := by
      calc j < (j + 1) * 1 := by omega
        _ ≤ (j + 1) * K := Nat.mul_le_mul_left _ hK
    have hsplit : j₀ + (j + 1) * K
        = j + (j₀ + (j + 1) * K - j) := by omega
    rw [hsplit, ← accel_iterate_cycle hstep j (j₀ + (j + 1) * K - j), hj,
      accel_iterate_one]
  rw [hper (j + 1)] at hpast
  exact hpast

/-! ## The merge step: anything merging into a nontrivial cycle
exceeds `X0`, given (V) -/

/-- Core lemma.  If an odd positive `q` merges into a nontrivial
cycle (`accel^[s] q = x j` for some `s, j`), then `X0 < q`,
assuming the cited verification (V).  Otherwise (V) gives
`accel^[t] q = 1`, and `accel^[s + t] q` computed in the two
orders yields the cycle value `x (j + t) = 1`. -/
theorem gt_of_merge_into_cycle {K : ℕ} (hK : 1 ≤ K) {x : ℕ → ℕ}
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hnontriv : ∃ j, x j ≠ 1)
    {X0 : ℕ} (hV : CitedVerification X0)
    {q : ℕ} (hqodd : q % 2 = 1) (hqpos : 0 < q)
    {s j : ℕ} (hmerge : accel^[s] q = x j) :
    X0 < q := by
  by_contra hle
  push_neg at hle
  obtain ⟨t, ht⟩ := hV q hqodd hqpos hle
  have hne := cycle_ne_one_of_exists_ne_one hK hstep hperiod hnontriv
  apply hne (j + t)
  calc x (j + t) = accel^[t] (x j) :=
        (accel_iterate_cycle hstep j t).symm
    _ = accel^[t] (accel^[s] q) := by rw [hmerge]
    _ = accel^[s] (accel^[t] q) := by
        rw [← Function.iterate_add_apply, Nat.add_comm t s,
          Function.iterate_add_apply]
    _ = 1 := by rw [ht, accel_iterate_one]

/-! ## `hmin` and `hpred` from (V) + nontriviality + Lemma 9 -/

/-- `hmin` of `segment_bound_of_cycle`, derived: every value of a
nontrivial cycle exceeds `X0`, assuming (V).  (Merge with
`q = x j`, `s = 0`.)  The statement matches `hmin` in
`Bridge.lean` with `X0` cast from `ℕ` to `ℝ`. -/
theorem min_gt_of_verification {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hnontriv : ∃ j, x j ≠ 1)
    {X0 : ℕ} (hV : CitedVerification X0) :
    ∀ j, (X0 : ℝ) < (x j : ℝ) := by
  intro j
  have h : X0 < x j :=
    gt_of_merge_into_cycle hK hstep hperiod hnontriv hV
      (hxodd j) (hxpos j) (s := 0) (j := j) rfl
  exact_mod_cast h

/-- `hpred` of `segment_bound_of_cycle`, derived
(`pred_gt_of_verification`): the merging predecessor `(y - 1) / 2`
of a block minimum `y` on a nontrivial cycle with `ell ≥ 2`
(terminating exponent `≥ 3`) satisfies `X0 + 1 ≤ (y - 1) / 2`,
assuming (V).  Lemma 9 supplies an odd positive `q ≤ (y - 1) / 2`
merging into the cycle (`q = (y - 1) / 2` if `k ≥ 2`,
`q = (y - 1) / 4` if `k = 1`); the core lemma gives `X0 < q`.
The statement matches `hpred` in `Bridge.lean` with `X0` cast
from `ℕ` to `ℝ`. -/
theorem pred_gt_of_verification {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hnontriv : ∃ j, x j ≠ 1)
    {X0 : ℕ} (hV : CitedVerification X0) :
    ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (X0 : ℝ) + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ) := by
  intro y k hy hk hdvd hterm3
  obtain ⟨j, rfl⟩ := hy
  -- Maximality: `x j + 1 = 2^k * a` with `a` odd.
  obtain ⟨a, haodd, ha⟩ := exists_odd_a_of_terminating
    (hxodd j) (hxpos j) hk hdvd (by omega)
  -- `ell ≥ 2` as the Lemma 9 divisibility condition.
  have hℓ : 4 ∣ a * 3 ^ k - 1 :=
    (accelExp_peak_ge_three_iff hk ha haodd).mp hterm3
  -- An odd positive `q ≤ (x j - 1) / 2` merging into the cycle.
  obtain ⟨q, s, hqodd, hqpos, hqle, hmerge⟩ :
      ∃ q s, q % 2 = 1 ∧ 0 < q ∧ q ≤ (x j - 1) / 2 ∧
        accel^[s] q = x (j + s) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · -- `k = 1`: `q = (x j - 1) / 4`, merging in one step.
      have ha1 : x j + 1 = 2 * a := by simpa using ha
      have hℓ1 : 4 ∣ a * 3 - 1 := by simpa using hℓ
      obtain ⟨hqodd, hqpos, hmerge⟩ :=
        accel_merge_predecessor_k_eq_one ha1 haodd hℓ1
      refine ⟨(x j - 1) / 4, 1, hqodd, hqpos, by omega, ?_⟩
      rw [Function.iterate_one, hmerge, ← hstep j]
    · -- `k ≥ 2`: `q = (x j - 1) / 2`, merging after `k` steps.
      obtain ⟨hqodd, hqpos, -, hmerge⟩ :=
        accel_iterate_merge_predecessor hk2 ha haodd hℓ
      refine ⟨(x j - 1) / 2, k, hqodd, hqpos, le_rfl, ?_⟩
      rw [hmerge]
      exact accel_iterate_cycle hstep j k
  have hq : X0 < q :=
    gt_of_merge_into_cycle hK hstep hperiod hnontriv hV
      hqodd hqpos hmerge
  have hnat : X0 + 1 ≤ (x j - 1) / 2 := by omega
  have hcast : ((X0 + 1 : ℕ) : ℝ) ≤ (((x j - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-! ## End-to-end corollary -/

/-- Hercher's segment bound for an actual accelerated-map cycle,
modulo exactly the cited verification (V) at `X0` and
nontriviality: `segment_bound_of_cycle` with `hmin`/`hpred`
supplied by `min_gt_of_verification` / `pred_gt_of_verification`.
Same conclusion as `segment_bound_of_cycle`, with `X0 : ℕ` cast
to `ℝ`. -/
theorem segment_bound_of_cycle_of_verification {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hnontriv : ∃ j, x j ≠ 1)
    {X0 : ℕ} (hX0 : 0 < X0) (hV : CitedVerification X0) :
    ∃ (m : ℕ) (T : ℕ → ℝ),
      0 < m
      ∧ m = (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      ∧ (∑ i ∈ range m, T i) = ∑ j ∈ range K, 1 / (x j : ℝ)
      ∧ (∀ m₁ s, ∑ j ∈ range m₁, extSeq m T (s + j)
          < ((97 * (m₁ : ℝ) + 73) / 54) / (X0 : ℝ))
      ∧ (∑ j ∈ range K, 1 / (x j : ℝ))
          < ((97 * (m : ℝ) + 73) / 54) / (X0 : ℝ) :=
  segment_bound_of_cycle hK x hxodd hxpos hstep hperiod
    (X0 := (X0 : ℝ)) (by exact_mod_cast hX0)
    (min_gt_of_verification hK x hxodd hxpos hstep hperiod
      hnontriv hV)
    (pred_gt_of_verification hK x hxodd hxpos hstep hperiod
      hnontriv hV)

/-! ## Adversarial check: the trivial cycle -/

/-- (V) holds at `X0 = 1` outright: the only odd `0 < y ≤ 1` is
`y = 1`, already at `1`. -/
theorem citedVerification_one : CitedVerification 1 := by
  intro y _hyodd hypos hyle
  exact ⟨0, by simp [show y = 1 from by omega]⟩

/-- The trivial cycle `x ≡ 1` satisfies every hypothesis of
`segment_bound_of_cycle_of_verification` at `K = 1`, `X0 = 1`
*except* nontriviality — including the verification (V) — while
the `hmin` conclusion is false for it.  So nontriviality is
exactly what excludes the trivial cycle; without it the derived
`hmin`/`hpred` would be false, and with it the trivial cycle
cannot sneak through. -/
theorem trivial_cycle_without_nontriviality :
    (∀ i, ((fun _ : ℕ => (1 : ℕ)) i) % 2 = 1)
      ∧ (∀ i, 0 < (fun _ : ℕ => (1 : ℕ)) i)
      ∧ (∀ i, (fun _ : ℕ => (1 : ℕ)) (i + 1) = accel ((fun _ : ℕ => (1 : ℕ)) i))
      ∧ (∀ i, (fun _ : ℕ => (1 : ℕ)) (i + 1) = (fun _ : ℕ => (1 : ℕ)) i)
      ∧ CitedVerification 1
      ∧ ¬ (∃ j, (fun _ : ℕ => (1 : ℕ)) j ≠ 1)
      ∧ ¬ ((1 : ℝ) < (((fun _ : ℕ => (1 : ℕ)) 0 : ℕ) : ℝ)) := by
  refine ⟨fun _ => rfl, fun _ => one_pos, fun _ => accel_one.symm,
    fun _ => rfl, citedVerification_one, by simp, by norm_num⟩

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.citedVerification_iff
#print axioms CollatzFormal.accel_iterate_one
#print axioms CollatzFormal.accel_iterate_cycle
#print axioms CollatzFormal.cycle_ne_one_of_exists_ne_one
#print axioms CollatzFormal.gt_of_merge_into_cycle
#print axioms CollatzFormal.min_gt_of_verification
#print axioms CollatzFormal.pred_gt_of_verification
#print axioms CollatzFormal.segment_bound_of_cycle_of_verification
#print axioms CollatzFormal.citedVerification_one
#print axioms CollatzFormal.trivial_cycle_without_nontriviality
