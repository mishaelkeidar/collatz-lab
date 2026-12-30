/-
Track A, 29 December 2026 (midday, second session): constructing the
blocks of an actual accelerated-map cycle, and deriving from the
dynamics every block hypothesis that `m91_final_of_blocks`
(`CycleSBound.lean`) still took as an assumption.

Setup.  A cycle is `x : ℕ → ℕ`, odd positive, with
`x (i + 1) = accel (x i)` and period `K ≥ 1` (`x (i + K) = x i`);
`K` is the number of odd terms.  A block is a maximal run of
exponent-`1` steps followed by one terminating step of exponent
`≥ 2` (Hercher's local-minimum blocks, in accelerated form): the
terminating positions in one period are
`F = {j < K | 2 ≤ accelExp (x j)}`, `m = |F|` is `m_loc`, the
`i`-th block starts just after the previous terminating position,
has length `k i ≥ 1` (its first `k i - 1` steps have exponent `1`,
the last has exponent `≥ 2`), starts at the local minimum
`n i`, and `T i` is the sum of reciprocals of its odd terms.

What is proved here, from scratch on top of `CycleSBound.lean` and
`Runs.lean`:

1. `cycle_interval_star`: the interval `(*)` from the product
   equation `2 ^ A * ∏ x = ∏ (3 * x + 1)`, where
   `A = ∑ j < K, accelExp (x j)`:
   `log₂ 3 < A / K < log₂ 3 + (∑ j < K, 1 / x j) / (3 * K * ln 2)`.
   This discharges hypotheses `hA1`, `hA2` of `m91_final_of_blocks`
   once `∑ i, T i = ∑ j < K, 1 / x j` (item 3).

2. Block-local bounds from the dynamics alone:
   `block_reciprocal_le` (`T i ≤ 3 / n i`, geometric growth inside
   a run), `block_growth_logb`
   (`log₂ (n (i+1) + 1) ≤ (317/200) * log₂ (n i + 1)`, Lemma 20
   with `δ < 317/200`; the key point is
   `n (i+1) + 1 ≤ (3/2) * (peak + 1)` because the terminating
   exponent is `≥ 2`, so the logarithmic growth over a block is
   at most `k i * (δ - 1) ≤ (117/200) * log₂ (n i + 1)` using
   `k i ≤ log₂ (n i + 1)`), and `2 ^ (k i) ∣ n i + 1` (Lemma 8,
   via `accel_run_iff_dvd`).

3. `cycle_blocks_exist`: the construction itself.  The terminating
   positions are enumerated in increasing order
   (`Finset.orderEmbOfFin`); block starts are taken cyclically
   (the first block starts after the last terminating position,
   possibly past `K`, using periodicity), so the block intervals
   tile `[s 0, s 0 + K)` consecutively.  Conclusions: `0 < m`,
   `m = |F|`, `∑ i < m, k i = K`, `∑ i < m, T i = ∑ j < K, 1 / x j`,
   and per block `0 < n i`, `T i ≤ 3 / n i`, `2 ^ (k i) ∣ n i + 1`,
   the growth bound, and `n ((i + 1) % m) = accel^[k i] (n i)`.

4. `m91_final_of_cycle`: a cycle with `m_loc = 91` is contradictory
   modulo exactly: the extra5 plateau `plateauK0 ≤ K` (itself
   modulo the cited Simons–de Weger opening, the `2 ^ 71`
   verification, Theorem 14 / Lemma 9, and the exclusion of
   `m_loc ≤ 90`), the tight `δ` enclosure (gap `~6·10⁻⁴³`, not
   closed here), and the cited Simons–de Weger upper bound.
   The block data, `T i ≤ 3 / n i`, `K ≤ ∑ log₂ (n i + 1)`, the
   growth bound, and `(*)` are all derived.  Hercher's Theorem 21
   is not used.  This is still not a formal `m_loc ≥ 92`
   end-to-end, and not a proof of the Collatz conjecture.

Imports: specific Mathlib modules only, never all of Mathlib.
-/

import CollatzLean.CycleSBound
import CollatzLean.Runs
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. Tiling lemmas for consecutive block intervals -/

/-- Block starts are monotone up to `m` if consecutive starts differ
by the block lengths. -/
theorem blockStart_mono {s k : ℕ → ℕ} {m : ℕ}
    (hcons : ∀ i < m, s (i + 1) = s i + k i) :
    ∀ i ≤ m, s 0 ≤ s i := by
  intro i
  induction i with
  | zero => intro _; exact le_refl _
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    rw [hcons i (by omega)]
    omega

/-- Tiling: sums over consecutive block intervals
`[s i, s i + k i)` add up to the sum over `[s 0, s m)`. -/
theorem sum_range_block_tiling (f : ℕ → ℝ) (s k : ℕ → ℕ) (m : ℕ)
    (hcons : ∀ i < m, s (i + 1) = s i + k i) :
    (∑ i ∈ range m, ∑ t ∈ range (k i), f (s i + t))
      = ∑ j ∈ Ico (s 0) (s m), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih (fun i hi => hcons i (by omega))]
    have hsplit : (∑ j ∈ Ico (s 0) (s m), f j)
        + (∑ t ∈ range (k m), f (s m + t))
        = ∑ j ∈ Ico (s 0) (s (m + 1)), f j := by
      rw [hcons m (Nat.lt_succ_self m)]
      have hIco : (∑ t ∈ range (k m), f (s m + t))
          = ∑ j ∈ Ico (s m) (s m + k m), f j := by
        rw [sum_Ico_eq_sum_range]
        simp
      rw [hIco]
      exact sum_Ico_consecutive f
        (blockStart_mono (fun i hi => hcons i (by omega)) m (le_refl m))
        (Nat.le_add_right (s m) (k m))
    exact hsplit

/-- Telescoping: block lengths add up to `s m - s 0`. -/
theorem sum_range_block_lengths (s k : ℕ → ℕ) (m : ℕ)
    (hcons : ∀ i < m, s (i + 1) = s i + k i) :
    (∑ i ∈ range m, k i) = s m - s 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih (fun i hi => hcons i (by omega)),
      hcons m (Nat.lt_succ_self m)]
    have hmono := blockStart_mono (fun i hi => hcons i (by omega)) m
      (le_refl m)
    omega

/-- A `K`-periodic summand has the same sum over any length-`K`
interval as over `[0, K)`. -/
theorem sum_Ico_periodic (f : ℕ → ℝ) {K : ℕ}
    (hper : ∀ j, f (j + K) = f j) (a : ℕ) :
    (∑ j ∈ Ico a (a + K), f j) = ∑ j ∈ range K, f j := by
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  -- Rotation invariance of the period sum, by induction on `a`.
  have hshift : ∀ g : ℕ → ℝ, g K = g 0 →
      (∑ t ∈ range K, g (t + 1)) = ∑ t ∈ range K, g t := by
    intro g hg
    cases K with
    | zero => simp
    | succ n =>
      rw [sum_range_succ (fun t => g (t + 1)) n, sum_range_succ' g n]
      have : g (n + 1) = g 0 := hg
      linarith
  induction a with
  | zero => simp
  | succ a ih =>
    have hcong : (∑ t ∈ range K, f (a + 1 + t))
        = ∑ t ∈ range K, (fun u => f (a + u)) (t + 1) := by
      apply sum_congr rfl
      intro t _
      congr 1
      omega
    rw [hcong, hshift (fun u => f (a + u)) (by
      show f (a + K) = f (a + 0)
      rw [hper a]; simp)]
    exact ih

/-! ## 2. Block-local bounds from the dynamics -/

/-- Reciprocal sum of one block: if the first `k - 1` accelerated
steps from odd positive `n` have exponent `1`, then the sum of
reciprocals of the `k` block terms `accel^[t] n`, `t < k`, is at
most `3 / n` (terms grow by a factor `≥ 3 / 2`). -/
theorem block_reciprocal_le {n k : ℕ} (hnodd : n % 2 = 1)
    (hnpos : 0 < n) (hk : 1 ≤ k)
    (hrun : ∀ t < k - 1, accelExp (accel^[t] n) = 1) :
    (∑ t ∈ range k, 1 / ((accel^[t] n : ℕ) : ℝ)) ≤ 3 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hterm : ∀ t ∈ range k,
      1 / ((accel^[t] n : ℕ) : ℝ) ≤ (2 / 3 : ℝ) ^ t / n := by
    intro t ht
    rw [mem_range] at ht
    set y := accel^[t] n with hy
    have hyoddpos := accel_iterate_odd_pos hnodd hnpos t
    have hyR : (0 : ℝ) < y := by exact_mod_cast hyoddpos.2
    -- Closed form of the run up to `t`: `2 ^ t * (y + 1) = 3 ^ t * (n + 1)`.
    have hclosed := accel_run_closed_form hnodd hnpos t
      (fun i hi => hrun i (by omega))
    have hclosedR : (2 : ℝ) ^ t * ((y : ℝ) + 1)
        = (3 : ℝ) ^ t * ((n : ℝ) + 1) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hclosed
      push_cast at h
      linarith [h]
    have h2t : (0 : ℝ) < 2 ^ t := by positivity
    have hy_eq : (y : ℝ) + 1 = (3 / 2 : ℝ) ^ t * ((n : ℝ) + 1) := by
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff h2t.ne',
        mul_comm ((y : ℝ) + 1)]
      exact hclosedR
    have hA : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hyge : (3 / 2 : ℝ) ^ t * n ≤ y := by
      nlinarith [hy_eq, hA, hnR]
    have hprod : (2 / 3 : ℝ) ^ t * (3 / 2 : ℝ) ^ t = 1 := by
      rw [← mul_pow]
      norm_num
    have hcross : (n : ℝ) ≤ (2 / 3 : ℝ) ^ t * y := by
      calc (n : ℝ) = ((2 / 3 : ℝ) ^ t * (3 / 2 : ℝ) ^ t) * n := by
            rw [hprod, one_mul]
        _ = (2 / 3 : ℝ) ^ t * ((3 / 2 : ℝ) ^ t * n) := by ring
        _ ≤ (2 / 3 : ℝ) ^ t * y :=
            mul_le_mul_of_nonneg_left hyge (by positivity)
    rw [div_le_div_iff₀ hyR hnR]
    simpa using hcross
  calc (∑ t ∈ range k, 1 / ((accel^[t] n : ℕ) : ℝ))
      ≤ ∑ t ∈ range k, (2 / 3 : ℝ) ^ t / n :=
        sum_le_sum hterm
    _ = (∑ t ∈ range k, (2 / 3 : ℝ) ^ t) / n := by
        rw [sum_div]
    _ ≤ 3 / n := by
        have hgeom : (∑ t ∈ range k, (2 / 3 : ℝ) ^ t) ≤ 3 := by
          rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
          rw [div_le_iff_of_neg (by norm_num : (2 / 3 : ℝ) - 1 < 0)]
          have hpow : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ k := by positivity
          nlinarith
        rw [div_le_div_iff₀ hnR hnR]
        exact mul_le_mul_of_nonneg_right hgeom hnR.le

/-- Growth over one block (Lemma 20 form): if the first `k - 1`
steps from odd positive `n` have exponent `1` and the `k`-th step
(the terminating step, at the peak `accel^[k-1] n`) has exponent
`≥ 2`, then `log₂ (accel^[k] n + 1) ≤ (317/200) * log₂ (n + 1)`. -/
theorem block_growth_logb {n k : ℕ} (hnodd : n % 2 = 1)
    (hnpos : 0 < n) (hk : 1 ≤ k)
    (hrun : ∀ t < k - 1, accelExp (accel^[t] n) = 1)
    (hterm : 2 ≤ accelExp (accel^[k - 1] n)) :
    Real.logb 2 ((accel^[k] n : ℝ) + 1)
      ≤ 317 / 200 * Real.logb 2 ((n : ℝ) + 1) := by
  set t := k - 1 with ht
  have hkt : k = t + 1 := by omega
  set z := accel^[t] n with hz
  have hzoddpos := accel_iterate_odd_pos hnodd hnpos t
  have hzR : (0 : ℝ) ≤ z := by exact_mod_cast hzoddpos.2.le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  -- The next block minimum is `accel z`, and `4 * accel z ≤ 3 * z + 1`.
  have hnext : accel^[k] n = accel z := by
    rw [hkt, Function.iterate_succ_apply']
  obtain ⟨-, -, -, hspec⟩ := accel_spec hzoddpos.1 hzoddpos.2
  have hpow4 : 4 ≤ 2 ^ (accelExp z) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (accelExp z) :=
          Nat.pow_le_pow_right (by norm_num) hterm
  have h4 : 4 * accel z ≤ 3 * z + 1 := by
    calc 4 * accel z ≤ 2 ^ (accelExp z) * accel z :=
          Nat.mul_le_mul_right _ hpow4
      _ = 3 * z + 1 := hspec
  have hnext_le : (accel^[k] n : ℝ) + 1 ≤ 3 / 2 * ((z : ℝ) + 1) := by
    rw [hnext]
    have h4R : (4 : ℝ) * accel z ≤ 3 * z + 1 := by
      have h := h4
      have h' : ((4 * accel z : ℕ) : ℝ) ≤ ((3 * z + 1 : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      linarith
    linarith
  -- Closed form of the run: `z + 1 = (3/2) ^ t * (n + 1)`.
  have hclosed := accel_run_closed_form hnodd hnpos t hrun
  have hclosedR : (2 : ℝ) ^ t * ((z : ℝ) + 1)
      = (3 : ℝ) ^ t * ((n : ℝ) + 1) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hclosed
    push_cast at h
    linarith [h]
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  have hz_eq : (z : ℝ) + 1 = (3 / 2 : ℝ) ^ t * ((n : ℝ) + 1) := by
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff h2t.ne',
      mul_comm ((z : ℝ) + 1)]
    exact hclosedR
  -- Logarithms.  Write `δ = log₂ 3`, so `log₂ (3/2) = δ - 1`.
  set δ := Real.logb 2 3 with hδ
  have hlog32 : Real.logb 2 (3 / 2 : ℝ) = δ - 1 := by
    rw [Real.logb_div (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have hx_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) + 1) := by
    apply Real.logb_nonneg (by norm_num)
    linarith
  have hlogz : Real.logb 2 ((z : ℝ) + 1)
      = t * (δ - 1) + Real.logb 2 ((n : ℝ) + 1) := by
    rw [hz_eq, Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, hlog32]
  have hlognext : Real.logb 2 ((accel^[k] n : ℝ) + 1)
      ≤ k * (δ - 1) + Real.logb 2 ((n : ℝ) + 1) := by
    calc Real.logb 2 ((accel^[k] n : ℝ) + 1)
        ≤ Real.logb 2 (3 / 2 * ((z : ℝ) + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hnext_le
      _ = (δ - 1) + Real.logb 2 ((z : ℝ) + 1) := by
          rw [Real.logb_mul (by norm_num) (by positivity), hlog32]
      _ = k * (δ - 1) + Real.logb 2 ((n : ℝ) + 1) := by
          rw [hlogz]
          have hkR : (k : ℝ) = t + 1 := by
            rw [hkt]; push_cast; ring
          rw [hkR]; ring
  -- `k ≤ log₂ (n + 1)` from `2 ^ k ∣ n + 1` (Lemma 8).
  have hdvd : 2 ^ k ∣ n + 1 := by
    have h := (accel_run_iff_dvd t n hnodd hnpos).mp hrun
    rwa [show t + 1 = k from by omega] at h
  have hk_le : (k : ℝ) ≤ Real.logb 2 ((n : ℝ) + 1) := by
    have hle : 2 ^ k ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    have hlog : Real.logb 2 ((2 : ℝ) ^ k)
        ≤ Real.logb 2 ((n : ℝ) + 1) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have h' : ((2 ^ k : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hle
      push_cast at h'
      linarith
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one] at hlog
  obtain ⟨hδlo, hδhi⟩ := logb_two_three_bounds
  have hδ1_nonneg : (0 : ℝ) ≤ δ - 1 := by linarith
  have hδ1_le : δ - 1 ≤ 117 / 200 := by linarith
  have hmul : (k : ℝ) * (δ - 1)
      ≤ Real.logb 2 ((n : ℝ) + 1) * (117 / 200) :=
    mul_le_mul hk_le hδ1_le hδ1_nonneg hx_nonneg
  linarith [hlognext, hmul]

/-! ## 3. The interval `(*)` from the product equation -/

/-- The interval `(*)` for an actual cycle: with
`A = ∑ j < K, accelExp (x j)` the total exponent and
`S = ∑ j < K, 1 / x j` the reciprocal sum,
`log₂ 3 < A / K < log₂ 3 + S / (3 * K * ln 2)`.
From `2 ^ A * ∏ x = ∏ (3 * x + 1)` by taking `log₂` and using
`ln (1 + u) < u`. -/
theorem cycle_interval_star {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i) :
    Real.logb 2 3
        < ((∑ j ∈ range K, accelExp (x j) : ℕ) : ℝ) / K
      ∧ ((∑ j ∈ range K, accelExp (x j) : ℕ) : ℝ) / K
        < Real.logb 2 3
          + (∑ j ∈ range K, 1 / (x j : ℝ)) / (3 * K * Real.log 2) := by
  set A : ℕ := ∑ j ∈ range K, accelExp (x j) with hA
  set S : ℝ := ∑ j ∈ range K, 1 / (x j : ℝ) with hS
  set δ := Real.logb 2 3 with hδ
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Product equation over one period, in ℝ.
  have hprod_nat := cycle_prod_equation K x (fun j => accelExp (x j))
    hperiod (fun i => by
      rw [hstep i]
      exact (accel_spec (hxodd i) (hxpos i)).2.2.2)
  have hprod : (2 : ℝ) ^ A * (∏ j ∈ range K, (x j : ℝ))
      = ∏ j ∈ range K, (3 * (x j : ℝ) + 1) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hprod_nat
    push_cast at h
    convert h using 2
  -- Take `log₂` of both sides.
  have hxR : ∀ j, (0 : ℝ) < x j := fun j => by exact_mod_cast hxpos j
  have hlogL : Real.logb 2 ((2 : ℝ) ^ A * (∏ j ∈ range K, (x j : ℝ)))
      = A + ∑ j ∈ range K, Real.logb 2 (x j : ℝ) := by
    rw [Real.logb_mul (by positivity)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => (hxR j).ne')),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one, Real.logb_prod _ _ (fun j _ => (hxR j).ne')]
  have hterm : ∀ j, Real.logb 2 (3 * (x j : ℝ) + 1)
      = Real.logb 2 (x j : ℝ) + δ
        + Real.logb 2 (1 + 1 / (3 * (x j : ℝ))) := by
    intro j
    have hfact : 3 * (x j : ℝ) + 1
        = (x j : ℝ) * (3 * (1 + 1 / (3 * (x j : ℝ)))) := by
      field_simp [(hxR j).ne']
    have hu_pos : (0 : ℝ) < 1 + 1 / (3 * (x j : ℝ)) := by
      have hnn : (0 : ℝ) ≤ 1 / (3 * (x j : ℝ)) := by positivity
      linarith
    rw [hfact, Real.logb_mul (hxR j).ne'
        (mul_pos (by norm_num) hu_pos).ne',
      Real.logb_mul (by norm_num) hu_pos.ne']
    rw [← hδ]
    ring
  have hlogR : Real.logb 2 (∏ j ∈ range K, (3 * (x j : ℝ) + 1))
      = (∑ j ∈ range K, Real.logb 2 (x j : ℝ)) + K * δ
        + ∑ j ∈ range K, Real.logb 2 (1 + 1 / (3 * (x j : ℝ))) := by
    rw [Real.logb_prod _ _ (fun j _ => by positivity : ∀ j ∈ range K,
      (3 * (x j : ℝ) + 1) ≠ 0)]
    rw [sum_congr rfl (fun j _ => hterm j), sum_add_distrib,
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hA_eq : (A : ℝ) = K * δ
      + ∑ j ∈ range K, Real.logb 2 (1 + 1 / (3 * (x j : ℝ))) := by
    have h := congrArg (Real.logb 2) hprod
    rw [hlogL, hlogR] at h
    linarith
  -- Bound the error sum: `0 < ∑ log₂ (1 + 1/(3 x j)) < S / (3 ln 2)`.
  have herr_pos : ∀ j, 0 < Real.logb 2 (1 + 1 / (3 * (x j : ℝ))) := by
    intro j
    apply Real.logb_pos (by norm_num)
    have : (0 : ℝ) < 1 / (3 * (x j : ℝ)) :=
      one_div_pos.mpr (mul_pos (by norm_num) (hxR j))
    linarith
  have herr_lt : ∀ j, Real.logb 2 (1 + 1 / (3 * (x j : ℝ)))
      < (1 / (x j : ℝ)) / (3 * Real.log 2) := by
    intro j
    have hu : (0 : ℝ) < 1 / (3 * (x j : ℝ)) :=
      one_div_pos.mpr (mul_pos (by norm_num) (hxR j))
    have hloglt : Real.log (1 + 1 / (3 * (x j : ℝ)))
        < 1 / (3 * (x j : ℝ)) := by
      have h := Real.log_lt_sub_one_of_pos
        (show (0 : ℝ) < 1 + 1 / (3 * (x j : ℝ)) by linarith [hu])
        (by linarith [hu] : (1 : ℝ) < 1 + 1 / (3 * (x j : ℝ))).ne'
      linarith
    rw [Real.logb, div_lt_div_iff₀ hlog2pos (by positivity)]
    -- goal: log (1 + 1/(3 x j)) * (3 * log 2) < (1 / x j) * log 2
    have hmul : Real.log (1 + 1 / (3 * (x j : ℝ))) * (3 * Real.log 2)
        < (1 / (3 * (x j : ℝ))) * (3 * Real.log 2) :=
      mul_lt_mul_of_pos_right hloglt (by positivity)
    have heq2 : (1 / (3 * (x j : ℝ))) * (3 * Real.log 2)
        = (1 / (x j : ℝ)) * Real.log 2 := by
      field_simp [(hxR j).ne']
    linarith [hmul, heq2.le]
  have herr_sum_pos : 0
      < ∑ j ∈ range K, Real.logb 2 (1 + 1 / (3 * (x j : ℝ))) :=
    sum_pos (fun j _ => herr_pos j) ⟨0, mem_range.mpr hK⟩
  have herr_sum_lt : (∑ j ∈ range K, Real.logb 2 (1 + 1 / (3 * (x j : ℝ))))
      < S / (3 * Real.log 2) := by
    calc (∑ j ∈ range K, Real.logb 2 (1 + 1 / (3 * (x j : ℝ))))
        < ∑ j ∈ range K, (1 / (x j : ℝ)) / (3 * Real.log 2) :=
          sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hK⟩
            (fun j _ => herr_lt j)
      _ = S / (3 * Real.log 2) := by rw [sum_div]
  have hA_gt : K * δ < A := by linarith [hA_eq, herr_sum_pos]
  have hA_lt : (A : ℝ) < K * δ + S / (3 * Real.log 2) := by
    linarith [hA_eq, herr_sum_lt]
  constructor
  · rw [lt_div_iff₀ hKR]
    linarith [hA_gt]
  · rw [div_lt_iff₀ hKR]
    have heq : (δ + S / (3 * K * Real.log 2)) * K
        = δ * K + S / (3 * Real.log 2) := by
      field_simp [hKR.ne', hlog2pos.ne']
    rw [heq]
    linarith [hA_lt]

/-! ## 4. Constructing the blocks of a cycle -/

/-- Extend an enumeration `q : Fin m → ℕ` to all of `ℕ`
(junk value `0` outside `range m`). -/
def terminatingEnum {m : ℕ} (q : Fin m → ℕ) (i : ℕ) : ℕ :=
  if h : i < m then q ⟨i, h⟩ else 0

/-- Start of block `i`: just after the previous terminating
position, cyclically.  For `i = 0` this is after the last
terminating position `q (m - 1)` (possibly `≥ K`, using
periodicity); for `i ≥ 1` it is shifted by one period so that
block intervals tile consecutively. -/
def cycleBlockStart (K m : ℕ) (q : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then q (m - 1) + 1 else q (i - 1) + 1 + K

/-- Length of block `i`: distance from its start to its
terminating position, inclusive. -/
def cycleBlockLen (K m : ℕ) (q : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then K + q 0 - q (m - 1) else q i - q (i - 1)

/-- The blocks of an actual accelerated-map cycle exist with all
the properties used in `CycleSBound.lean`: there are
`m = #{j < K | 2 ≤ accelExp (x j)} ≥ 1` blocks with local minima
`n i`, lengths `k i ≥ 1` summing to `K`, and reciprocal sums
`T i` summing to `∑ j < K, 1 / x j`, satisfying `T i ≤ 3 / n i`,
`2 ^ (k i) ∣ n i + 1`, the cyclic growth bound, and
`n ((i + 1) % m) = accel^[k i] (n i)`. -/
theorem cycle_blocks_exist {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i) :
    ∃ (m : ℕ) (n k : ℕ → ℕ) (T : ℕ → ℝ),
      0 < m
      ∧ m = (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      ∧ (∀ i < m, 0 < n i)
      ∧ (∀ i < m, (n i) % 2 = 1)
      ∧ (∀ i < m, 1 ≤ k i)
      ∧ (∀ i < m, T i ≤ 3 / (n i : ℝ))
      ∧ (∀ i < m, 2 ^ (k i) ∣ n i + 1)
      ∧ (∑ i ∈ range m, k i) = K
      ∧ (∑ i ∈ range m, T i) = ∑ j ∈ range K, 1 / (x j : ℝ)
      ∧ (∀ i < m, Real.logb 2 ((n ((i + 1) % m) : ℝ) + 1)
          ≤ 317 / 200 * Real.logb 2 ((n i : ℝ) + 1))
      ∧ (∀ i < m, n ((i + 1) % m) = accel^[k i] (n i))
      -- Added 2026-12-30 (bridge session): properties already proved
      -- inside the construction, exposed for `Bridge.lean`.
      ∧ (∀ i < m, ∀ t < k i - 1, accelExp (accel^[t] (n i)) = 1)
      ∧ (∀ i < m, 2 ≤ accelExp (accel^[k i - 1] (n i)))
      ∧ (∀ i < m, T i
          = ∑ t ∈ range (k i), 1 / ((accel^[t] (n i) : ℕ) : ℝ))
      ∧ (∀ i < m, ∃ j, n i = x j) := by
  set F := filter (fun j => 2 ≤ accelExp (x j)) (range K) with hF
  set m := F.card with hm_def
  -- There is at least one terminating step: otherwise `A ≤ K`,
  -- contradicting `A / K > log₂ 3 > 1` from `(*)`.
  have hm_pos : 0 < m := by
    by_contra hcon
    push Not at hcon
    have hm0 : m = 0 := by omega
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK
    obtain ⟨hstar, -⟩ := cycle_interval_star hK x hxodd hxpos hstep hperiod
    obtain ⟨hδlo, -⟩ := logb_two_three_bounds
    have hAgt : (K : ℝ)
        < ((∑ j ∈ range K, accelExp (x j) : ℕ) : ℝ) := by
      have h1 : (1 : ℝ)
          < ((∑ j ∈ range K, accelExp (x j) : ℕ) : ℝ) / K :=
        lt_trans (by linarith) hstar
      rwa [one_lt_div hKR] at h1
    have hAle : (∑ j ∈ range K, accelExp (x j)) ≤ K := by
      calc (∑ j ∈ range K, accelExp (x j))
          ≤ ∑ _j ∈ range K, 1 := by
            apply sum_le_sum
            intro j hj
            by_cases h2 : 2 ≤ accelExp (x j)
            · have hjF : j ∈ F := mem_filter.mpr ⟨hj, h2⟩
              have : 0 < F.card := card_pos.mpr ⟨j, hjF⟩
              omega
            · omega
        _ = K := by simp
    have hAleR : ((∑ j ∈ range K, accelExp (x j) : ℕ) : ℝ) ≤ K := by
      exact_mod_cast hAle
    linarith
  -- Enumerate the terminating positions in increasing order.
  set qEmb := F.orderEmbOfFin rfl with hqEmb_def
  set q := terminatingEnum qEmb with hq_def
  set s := cycleBlockStart K m q with hs_def
  set k := cycleBlockLen K m q with hk_def
  set T : ℕ → ℝ := fun i => ∑ t ∈ range (k i), 1 / (x (s i + t) : ℝ)
    with hT_def
  have hq_apply : ∀ i (hi : i < m), q i = qEmb ⟨i, hi⟩ := by
    intro i hi
    rw [hq_def]
    unfold terminatingEnum
    rw [dite_eq_left hi]
  have hq_mem : ∀ i < m, q i ∈ F := by
    intro i hi
    rw [hq_apply i hi, hqEmb_def]
    exact orderEmbOfFin_mem F rfl ⟨i, hi⟩
  have hq_lt : ∀ i < m, q i < K := by
    intro i hi
    have h := mem_filter.mp (hq_mem i hi)
    exact mem_range.mp h.1
  have hq_exp : ∀ i < m, 2 ≤ accelExp (x (q i)) := by
    intro i hi
    exact (mem_filter.mp (hq_mem i hi)).2
  have hq_mono : ∀ i j, i < j → j < m → q i < q j := by
    intro i j hij hj
    rw [hq_apply i (by omega), hq_apply j hj, hqEmb_def]
    exact (F.orderEmbOfFin rfl).strictMono hij
  have hq_complete : ∀ j < K, 2 ≤ accelExp (x j) →
      ∃ i < m, q i = j := by
    intro j hjK hjexp
    have hjF : j ∈ F := mem_filter.mpr ⟨mem_range.mpr hjK, hjexp⟩
    have hrange : j ∈ Set.range qEmb := by
      rw [hqEmb_def, range_orderEmbOfFin]
      exact hjF
    obtain ⟨i, hi⟩ := hrange
    exact ⟨i.val, i.isLt, by rw [hq_apply i.val i.isLt]; exact hi⟩
  have hq_le_last : ∀ i < m, q i ≤ q (m - 1) := by
    intro i hi
    by_cases h : i = m - 1
    · rw [h]
    · exact le_of_lt (hq_mono i (m - 1) (by omega) (by omega))
  have hq_zero_le : ∀ i < m, q 0 ≤ q i := by
    intro i hi
    by_cases h : i = 0
    · rw [h]
    · exact le_of_lt (hq_mono 0 i (by omega) hi)
  -- Block starts and lengths.
  have hs0 : s 0 = q (m - 1) + 1 := by
    rw [hs_def]; simp [cycleBlockStart]
  have hs_succ : ∀ i, s (i + 1) = q i + 1 + K := by
    intro i
    rw [hs_def]; simp [cycleBlockStart]
  have hk0 : k 0 = K + q 0 - q (m - 1) := by
    rw [hk_def]; simp [cycleBlockLen]
  have hk_of_pos : ∀ i, i ≠ 0 → k i = q i - q (i - 1) := by
    intro i hi
    rw [hk_def]; simp [cycleBlockLen, hi]
  have hs_of_pos : ∀ i, i ≠ 0 → s i = q (i - 1) + 1 + K := by
    intro i hi
    rw [hs_def]; simp [cycleBlockStart, hi]
  have hsk : ∀ i < m, s i + k i = q i + 1 + K := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      rw [hs0, hk0]
      have hlast : q (m - 1) < K := hq_lt (m - 1) (by omega)
      omega
    · rw [hs_of_pos i h0, hk_of_pos i h0]
      have hmono : q (i - 1) < q i := hq_mono (i - 1) i (by omega) hi
      omega
  have hk_pos : ∀ i < m, 1 ≤ k i := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      rw [hk0]
      have hlast : q (m - 1) < K := hq_lt (m - 1) (by omega)
      omega
    · rw [hk_of_pos i h0]
      have hmono : q (i - 1) < q i := hq_mono (i - 1) i (by omega) hi
      omega
  have hcons : ∀ i < m, s (i + 1) = s i + k i := by
    intro i hi
    rw [hs_succ i, hsk i hi]
  have hsm : s m = q (m - 1) + 1 + K := by
    rw [hs_def]
    simp [cycleBlockStart, hm_pos.ne']
  -- Orbit values along a block are accelerated iterates.
  have hiter : ∀ a t, x (a + t) = accel^[t] (x a) := by
    intro a t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show a + (t + 1) = (a + t) + 1 from by omega, hstep, ih,
        Function.iterate_succ_apply']
  -- Inside a block, all steps before the last have exponent `1`.
  have hrun_block : ∀ i < m, ∀ t < k i - 1,
      accelExp (accel^[t] (x (s i))) = 1 := by
    intro i hi t ht
    rw [← hiter (s i) t]
    by_contra hne
    have hexp : 2 ≤ accelExp (x (s i + t)) := by
      have h1 := (accel_spec (hxodd (s i + t)) (hxpos (s i + t))).1
      omega
    by_cases h0 : i = 0
    · subst h0
      rw [hs0] at hexp
      have hlast : q (m - 1) < K := hq_lt (m - 1) (by omega)
      have hq0lt : q 0 < K := hq_lt 0 hm_pos
      have hp_lt : q (m - 1) + 1 + t < K + q 0 := by
        rw [hk0] at ht
        omega
      by_cases hpK : q (m - 1) + 1 + t < K
      · obtain ⟨j, hj, hqj⟩ := hq_complete _ hpK hexp
        have hle := hq_le_last j hj
        omega
      · have hxeq : x (q (m - 1) + 1 + t)
            = x (q (m - 1) + 1 + t - K) := by
          have hper := hperiod (q (m - 1) + 1 + t - K)
          rwa [show q (m - 1) + 1 + t - K + K = q (m - 1) + 1 + t
            from by omega] at hper
        rw [hxeq] at hexp
        obtain ⟨j, hj, hqj⟩ := hq_complete _ (by omega) hexp
        have hle := hq_zero_le j hj
        omega
    · rw [hs_of_pos i h0] at hexp
      have hmono : q (i - 1) < q i := hq_mono (i - 1) i (by omega) hi
      have hqi_lt : q i < K := hq_lt i hi
      rw [hk_of_pos i h0] at ht
      have hxeq : x (q (i - 1) + 1 + K + t)
          = x (q (i - 1) + 1 + K + t - K) := by
        have hper := hperiod (q (i - 1) + 1 + K + t - K)
        rwa [show q (i - 1) + 1 + K + t - K + K
            = q (i - 1) + 1 + K + t from by omega] at hper
      rw [hxeq] at hexp
      obtain ⟨j, hj, hqj⟩ := hq_complete _ (by omega) hexp
      have h1 : i - 1 < j := by
        by_contra hc
        push Not at hc
        rcases eq_or_lt_of_le hc with rfl | hlt
        · omega
        · have := hq_mono j (i - 1) hlt (by omega)
          omega
      have h2 : j < i := by
        by_contra hc
        push Not at hc
        rcases eq_or_lt_of_le hc with rfl | hlt
        · omega
        · have := hq_mono i j hlt hj
          omega
      omega
  -- The last step of a block is terminating.
  have hterm_block : ∀ i < m, 2 ≤ accelExp (accel^[k i - 1] (x (s i))) := by
    intro i hi
    rw [← hiter (s i) (k i - 1)]
    have h1 := hsk i hi
    have h2 := hk_pos i hi
    rw [show s i + (k i - 1) = q i + K from by omega, hperiod]
    exact hq_exp i hi
  -- The next block minimum is the value after the whole block.
  have hnext_block : ∀ i < m,
      x (s ((i + 1) % m)) = accel^[k i] (x (s i)) := by
    intro i hi
    rw [← hiter (s i) (k i), hsk i hi]
    by_cases hi1 : i + 1 < m
    · rw [Nat.mod_eq_of_lt hi1, hs_succ i]
    · have him : i + 1 = m := by omega
      rw [him, Nat.mod_self, hs0]
      have hqi : q i = q (m - 1) := by congr 1; omega
      rw [show q i + 1 + K = (q i + 1) + K from by omega, hperiod, hqi]
  -- Assemble the conclusions.
  refine ⟨m, fun i => x (s i), k, T, hm_pos, rfl,
    fun i _ => hxpos (s i), fun i _ => hxodd (s i), hk_pos, ?_, ?_, ?_,
    ?_, ?_, ?_, hrun_block, hterm_block, ?_,
    fun i _ => ⟨s i, rfl⟩⟩
  · -- `T i ≤ 3 / n i`
    intro i hi
    have hT_eq : T i
        = ∑ t ∈ range (k i), 1 / ((accel^[t] (x (s i)) : ℕ) : ℝ) := by
      rw [hT_def]
      apply sum_congr rfl
      intro t _
      rw [hiter (s i) t]
    rw [hT_eq]
    exact block_reciprocal_le (hxodd (s i)) (hxpos (s i))
      (hk_pos i hi) (hrun_block i hi)
  · -- `2 ^ (k i) ∣ n i + 1`
    intro i hi
    have h := (accel_run_iff_dvd (k i - 1) (x (s i)) (hxodd (s i))
      (hxpos (s i))).mp (hrun_block i hi)
    have h2 := hk_pos i hi
    rwa [show k i - 1 + 1 = k i from by omega] at h
  · -- `∑ k i = K`
    rw [sum_range_block_lengths s k m hcons, hsm, hs0]
    omega
  · -- `∑ T i = ∑ j < K, 1 / x j`
    have htile := sum_range_block_tiling (fun j => 1 / (x j : ℝ)) s k m
      hcons
    have hsm_eq : s m = s 0 + K := by rw [hsm, hs0]
    rw [hsm_eq, sum_Ico_periodic (fun j => 1 / (x j : ℝ))
      (fun j => by rw [hperiod j]) (s 0)] at htile
    exact htile
  · -- Growth bound
    intro i hi
    have hg := block_growth_logb (hxodd (s i)) (hxpos (s i))
      (hk_pos i hi) (hrun_block i hi) (hterm_block i hi)
    rwa [← hnext_block i hi] at hg
  · -- Next block value
    intro i hi
    exact hnext_block i hi
  · -- `T i` is the reciprocal sum over the block terms
    intro i hi
    rw [hT_def]
    apply sum_congr rfl
    intro t _
    rw [hiter (s i) t]

/-! ## 5. Final assembly at `m_loc = 91` from an actual cycle -/

/-- A hypothetical accelerated-map cycle with exactly `91` blocks
(`m_loc = 91`, i.e. `91` terminating steps in one period of `K`
odd terms) is contradictory modulo exactly the remaining cited /
not-yet-formalized inputs: the extra5 plateau `plateauK0 ≤ K`
(itself modulo the Simons–de Weger opening, the `2 ^ 71`
verification, Theorem 14 / Lemma 9, and the exclusion of
`m_loc ≤ 90`), the tight `δ = log₂ 3` enclosure, and the cited
Simons–de Weger upper bound.  The block decomposition, the bounds
`T i ≤ 3 / n i`, `K ≤ ∑ log₂ (n i + 1)`, the cyclic growth bound,
and the interval `(*)` are derived from the dynamics above.
Hercher's Theorem 21 is not used.  This is not yet a formal
`m_loc ≥ 92` end-to-end. -/
theorem m91_final_of_cycle {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm91 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 91)
    (hK0 : plateauK0 ≤ K)
    (hL : (12261796429850908150604 : ℝ) / 7736332199829210068325
      < Real.logb 2 3)
    (hR : Real.logb 2 3 + 19 / 10 ^ 44
      < (325919355854421968365 : ℝ) / 205632218873398596256)
    (hupper : (K : ℝ)
      < 14784 / 10000 * 91 * (Real.logb 2 3) ^ 91) :
    False := by
  obtain ⟨m, n, k, T, _hm_pos, hm_eq, hn_pos, _hn_odd, _hk_pos, hT,
    hdvd, hsum_k, hsum_T, hgrowth, _hnext, _hrun, _hterm, _hTdef,
    _hn_mem⟩ :=
    cycle_blocks_exist hK x hxodd hxpos hstep hperiod
  have hm : m = 91 := by rw [hm_eq, hm91]
  subst hm
  set A : ℕ := ∑ j ∈ range K, accelExp (x j) with hA
  obtain ⟨hstar1, hstar2⟩ :=
    cycle_interval_star hK x hxodd hxpos hstep hperiod
  have hS_eq : (∑ i : Fin 91, T i.val)
      = ∑ j ∈ range K, 1 / (x j : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hsum_T
  have hKsum : (K : ℝ)
      ≤ ∑ i : Fin 91, Real.logb 2 ((n i.val : ℝ) + 1) := by
    have h := sum_run_length_le_sum_logb (fun i : Fin 91 => n i.val)
      (fun i : Fin 91 => k i.val) (fun i => hdvd i.val i.isLt)
    rw [Fin.sum_univ_eq_sum_range k 91, hsum_k] at h
    exact h
  have hgrowthF : ∀ i : Fin 91,
      Real.logb 2 ((n (i + 1).val : ℝ) + 1)
        ≤ 317 / 200 * Real.logb 2 ((n i.val : ℝ) + 1) := by
    intro i
    have hval : (i + 1).val = (i.val + 1) % 91 := by
      simp [Fin.add_def]
    rw [hval]
    exact hgrowth i.val i.isLt
  have hA2 : (A : ℝ) / K < Real.logb 2 3
      + (∑ i : Fin 91, T i.val) / (3 * K * Real.log 2) := by
    rw [hS_eq]
    exact hstar2
  exact m91_final_of_blocks (K := K) (A := A)
    (n := fun i : Fin 91 => n i.val) (T := fun i : Fin 91 => T i.val)
    (S := ∑ i : Fin 91, T i.val) rfl
    (fun i => hn_pos i.val i.isLt) (fun i => hT i.val i.isLt)
    hK0 hKsum hgrowthF hL hstar1 hA2 hR hupper

/-- Sanity check: the trivial cycle `1 → 1` has exactly one block
(`accelExp 1 = 2` is terminating), so the block count definition
is not vacuous and matches `m_loc = 1` there. -/
theorem trivial_cycle_one_block :
    (filter (fun j => 2 ≤ accelExp ((fun _ => 1) j)) (range 1)).card
      = 1 := by
  simp [accelExp_one]

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.sum_range_block_tiling
#print axioms CollatzFormal.sum_Ico_periodic
#print axioms CollatzFormal.block_reciprocal_le
#print axioms CollatzFormal.block_growth_logb
#print axioms CollatzFormal.cycle_interval_star
#print axioms CollatzFormal.cycle_blocks_exist
#print axioms CollatzFormal.m91_final_of_cycle
