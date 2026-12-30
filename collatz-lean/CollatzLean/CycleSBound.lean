/-
Track A, 29 December 2026 (midday): connecting the counting-lemma
core of `ExtraChain.lean` to an actual cycle, at the level of its
blocks (local minima), and closing the cheap logarithm inputs.

What is proved here, from scratch on top of `ExtraChain.lean`:

1. Cheap log closures with `δ = Real.logb 2 3` and `l = Real.log 2`
   as actual real numbers, not abstract variables:
   `69 / 100 ≤ Real.log 2` (`log_two_ge`, from Mathlib's
   `Real.log_two_gt_d9`) and `79 / 50 < δ < 317 / 200`
   (`logb_two_three_bounds`, from the exact integer checks
   `2 ^ 79 < 3 ^ 50`, `3 ^ 200 < 2 ^ 317` already in ExtraChain).
   NOT closed: the tight enclosure
   `pL / qL < δ`, `δ + 19 / 10 ^ 44 < pR / qR` (gap ~6·10⁻⁴³);
   those remain explicit hypotheses in the final assembly.

2. A real cyclic counting lemma (`cyclic_counting_le`): if
   `x : Fin m → ℝ` satisfies the cyclic growth bound
   `x (i + 1) ≤ D * x i` (`D ≥ 1`) and at least `r ≥ 1` of the
   values are `≤ s` (`s ≥ 0`), then
   `∑ i, x i ≤ s * countingGR D m r`, where `countingGR` is the
   real form of ExtraChain's `countingG`.  This is the extra6
   counting/sorting lemma with the sorting and the cyclic segment
   decomposition replaced by induction on `r`: rotate so a global
   minimum sits at position `0`, delete it (the remaining cyclic
   sequence still satisfies the growth bound, because the new
   wrap-around step is controlled by minimality), and apply the
   induction hypothesis with `r - 1`.  The base case `r = 1` is
   the stretch bound from the unique small position.
   In the application `x i = log₂ (n i + 1)` for the block minima
   `n i`, so no sorting of the minima is ever needed.

3. The `S` bound from block data (`S_le_sBound91_of_blocks`):
   given 91 blocks with minima `n i > 0`, block reciprocal sums
   `T i ≤ 3 / n i`, the plateau `plateauK0 ≤ K`, the sum bound
   `K ≤ ∑ i, log₂ (n i + 1)` (this is `∑ k i = K` plus
   `k i ≤ log₂ (n i + 1)`, see `sum_run_length_le_sum_logb`), and
   the cyclic growth bound
   `log₂ (n (i+1) + 1) ≤ (317/200) * log₂ (n i + 1)`
   (Lemma 20 of extra5 plus `δ < 317/200`; see
   `logb_growth_of_rpow_le` for the rpow form), one gets
   `∑ i, T i ≤ sBound91`.  Proof: the counting lemma bounds how
   many blocks can be small (at most `0, 1, 2, 3, 4` blocks below
   the thresholds `2^75, 2^119, 2^189, 2^300, 2^400`, using the
   exact level exponents of ExtraChain), and a layer-cake
   decomposition turns those counts into the sum bound.  This
   discharges the `S ≤ sBound91` hypothesis of
   `m91_final_conditional` from block-level data.

4. Final assembly (`m91_final_of_blocks`): `m91_final_conditional`
   with `δ`, `l` instantiated to the actual logarithms and the
   `S` bound derived as in (3).  Remaining explicit hypotheses,
   i.e. exactly the cited / not-yet-formalized inputs: the extra5
   plateau `plateauK0 ≤ K` (itself modulo the Simons–de Weger
   opening, the `2^71` verification, and the Thm 14 / Lemma 9
   segment bound, and including the exclusion of `m_loc ≤ 90`),
   the block decomposition data itself (that a real cycle with
   `m_loc = 91` produces `n`, `T` with the stated properties;
   in particular `T i ≤ 3 / n i`, `K ≤ ∑ log₂ (n i + 1)` and the
   growth bound are taken as hypotheses about the blocks, with
   helper lemmas showing how the run-length divisibility and the
   rpow growth form feed in), the interval `(*)` for `A / K`,
   the tight `δ` enclosure, and the cited Simons–de Weger upper
   bound.  Hercher's Theorem 21 is not used.  This is not a proof
   of the Collatz conjecture, nor yet a formal `m_loc ≥ 92`.

Imports: specific Mathlib modules only, never all of Mathlib.
-/

import CollatzLean.ExtraChain
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Fin

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. Cheap logarithm closures -/

/-- `69 / 100 ≤ ln 2`, from Mathlib's `Real.log_two_gt_d9`.
This discharges the abstract `l` hypothesis of
`m91_final_conditional` with `l = Real.log 2`. -/
theorem log_two_ge : (69 : ℝ) / 100 ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

/-- `79 / 50 < log₂ 3 < 317 / 200`, from the exact integer power
checks `delta_pow_checks` of ExtraChain.  This discharges the
`0 ≤ δ` and `δ ≤ 317 / 200` hypotheses of `m91_final_conditional`
with `δ = Real.logb 2 3` (the tight enclosure at scale `10⁻⁴³`
is not closed here). -/
theorem logb_two_three_bounds :
    (79 : ℝ) / 50 < Real.logb 2 3 ∧ Real.logb 2 3 < 317 / 200 := by
  have h2 : (0 : ℝ) < Real.log 2 := by linarith [log_two_ge]
  obtain ⟨hlo, hhi⟩ := delta_pow_checks
  have hlog_lo : Real.log ((2 : ℝ) ^ 79) < Real.log ((3 : ℝ) ^ 50) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hlo)
  have hlog_hi : Real.log ((3 : ℝ) ^ 200) < Real.log ((2 : ℝ) ^ 317) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hhi)
  rw [Real.log_pow, Real.log_pow] at hlog_lo hlog_hi
  push_cast at hlog_lo hlog_hi
  constructor
  · rw [Real.logb, lt_div_iff₀ h2]
    linarith
  · rw [Real.logb, div_lt_iff₀ h2]
    linarith

/-! ## 2. The real cyclic counting lemma -/

/-- Real form of `geomPhi`: `φ n = 1 + D + … + D ^ (n-1)`. -/
def geomPhiR (D : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, D ^ j

/-- Real form of `countingG`: `G_r = φ (m - r + 1) + (r - 1)`. -/
def countingGR (D : ℝ) (m r : ℕ) : ℝ :=
  geomPhiR D (m - r + 1) + ((r : ℝ) - 1)

theorem geomPhiR_nonneg {D : ℝ} (hD : 0 ≤ D) (n : ℕ) :
    0 ≤ geomPhiR D n :=
  Finset.sum_nonneg fun j _ => pow_nonneg hD j

theorem one_le_geomPhiR {D : ℝ} (hD : 0 ≤ D) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ geomPhiR D n := by
  have h := Finset.single_le_sum (f := fun j => D ^ j)
    (fun j _ => pow_nonneg hD j) (Finset.mem_range.mpr hn)
  simpa [geomPhiR] using h

theorem countingGR_nonneg {D : ℝ} (hD : 0 ≤ D) {m r : ℕ} (hr : 1 ≤ r) :
    0 ≤ countingGR D m r := by
  unfold countingGR
  have h1 := geomPhiR_nonneg hD (m - r + 1)
  have h2 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  linarith

theorem countingGR_pos {D : ℝ} (hD : 0 ≤ D) {m r : ℕ} (hr : 1 ≤ r) :
    0 < countingGR D m r := by
  unfold countingGR
  have h1 := one_le_geomPhiR hD (n := m - r + 1) (by omega)
  have h2 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  linarith

/-- The real counting factor at `D = 317 / 200` is the cast of the
rational one from ExtraChain, so the exact level-exponent checks
there apply verbatim. -/
theorem cast_countingGR (m r : ℕ) :
    countingGR (317 / 200 : ℝ) m r
      = ((countingG (317 / 200 : ℚ) m r : ℚ) : ℝ) := by
  unfold countingGR countingG geomPhiR geomPhi
  push_cast
  rfl

/-- Exact level exponents at the plateau, in real form:
`e * G_r ≤ K₀` for `(r, e) = (1,75), (2,119), (3,189), (4,300)`,
and `400 * G_5 ≤ K₀` (from ExtraChain's `476 * G_5 ≤ K₀`).
Hence at most `r - 1` blocks can have `log₂ (n i + 1) < e`. -/
theorem level_exponent_bounds_real :
    (75 : ℝ) * countingGR (317 / 200) 91 1 ≤ plateauK0
    ∧ (119 : ℝ) * countingGR (317 / 200) 91 2 ≤ plateauK0
    ∧ (189 : ℝ) * countingGR (317 / 200) 91 3 ≤ plateauK0
    ∧ (300 : ℝ) * countingGR (317 / 200) 91 4 ≤ plateauK0
    ∧ (400 : ℝ) * countingGR (317 / 200) 91 5 ≤ plateauK0 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := level_exponent_bounds
  have cast_le : ∀ {e : ℚ} {r : ℕ},
      e * countingG (317 / 200 : ℚ) 91 r ≤ plateauK0 →
      (e : ℝ) * countingGR (317 / 200 : ℝ) 91 r ≤ plateauK0 := by
    intro e r h
    have h' : ((e * countingG (317 / 200 : ℚ) 91 r : ℚ) : ℝ)
        ≤ ((plateauK0 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [cast_countingGR]
    exact h'
  refine ⟨cast_le h1, cast_le h2, cast_le h3, cast_le h4, ?_⟩
  have h476 := cast_le h5
  have hG := countingGR_nonneg (show (0 : ℝ) ≤ 317 / 200 by norm_num)
    (m := 91) (r := 5) (by norm_num)
  nlinarith [h476, hG]

/-- Cyclic counting lemma (extra6 §2, real form, no sorting):
if `x : Fin m → ℝ` grows by at most a factor `D ≥ 1` per cyclic
step and at least `r ≥ 1` values are `≤ s` (`s ≥ 0`), then
`∑ i, x i ≤ s * G_r`.  Induction on `r`: for `r = 1` this is the
stretch bound from the small position; for `r ≥ 2`, rotate a
global minimum to position `0` and delete it — minimality is
exactly what keeps the growth bound true across the new
wrap-around step — then apply the induction hypothesis. -/
theorem cyclic_counting_le {D s : ℝ} (hD : 1 ≤ D) (_hs : 0 ≤ s) :
    ∀ (r m : ℕ) [NeZero m], 1 ≤ r → r ≤ m → ∀ x : Fin m → ℝ,
      (∀ i, x (i + 1) ≤ D * x i) →
      r ≤ (Finset.univ.filter (fun i => x i ≤ s)).card →
      ∑ i, x i ≤ s * countingGR D m r := by
  intro r
  induction r with
  | zero => intro m _ hr; omega
  | succ r ih =>
    intro m _inst hr hm x hg hsmall
    have hm1 : 1 ≤ m := NeZero.pos m
    have hD0 : (0 : ℝ) ≤ D := by linarith
    -- A small position exists.
    have hcard_pos : 0 < (Finset.univ.filter (fun i => x i ≤ s)).card := by
      omega
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter] at hb₀
    -- Rotation: `y i = x (b + i)` for a chosen origin `b`.
    -- Sum, growth and small-count all transfer.
    have rotate : ∀ b : Fin m,
        (∑ i, (fun i => x (b + i)) i) = ∑ i, x i
        ∧ (∀ i, (fun i => x (b + i)) (i + 1)
            ≤ D * (fun i => x (b + i)) i)
        ∧ (Finset.univ.filter (fun i => (fun i => x (b + i)) i ≤ s)).card
            = (Finset.univ.filter (fun i => x i ≤ s)).card := by
      intro b
      refine ⟨Equiv.sum_comp (Equiv.addLeft b) x, fun i => ?_, ?_⟩
      · show x (b + (i + 1)) ≤ D * x (b + i)
        rw [← add_assoc]
        exact hg (b + i)
      · rw [Finset.card_filter, Finset.card_filter]
        exact Equiv.sum_comp (Equiv.addLeft b)
          (fun i => if x i ≤ s then 1 else 0)
    by_cases hr0 : r = 0
    · -- Base case `r + 1 = 1`: stretch bound from the small position.
      subst hr0
      obtain ⟨hsum_y, hg_y, -⟩ := rotate b₀
      set y : Fin m → ℝ := fun i => x (b₀ + i) with hy
      have hy0 : y 0 ≤ s := by simpa [hy] using hb₀.2
      have hpt : ∀ k : ℕ, ∀ hk : k < m, y ⟨k, hk⟩ ≤ D ^ k * s := by
        intro k
        induction k with
        | zero =>
          intro hk
          have h0 : (⟨0, hk⟩ : Fin m) = 0 := Fin.ext rfl
          rw [h0]
          simpa using hy0
        | succ k ihk =>
          intro hk
          have hk' : k < m := by omega
          have hsucc : (⟨k + 1, hk⟩ : Fin m) = ⟨k, hk'⟩ + 1 := by
            apply Fin.ext
            simp [Fin.add_def, Nat.mod_eq_of_lt hk]
          calc y ⟨k + 1, hk⟩ = y (⟨k, hk'⟩ + 1) := by rw [hsucc]
            _ ≤ D * y ⟨k, hk'⟩ := hg_y _
            _ ≤ D * (D ^ k * s) :=
                mul_le_mul_of_nonneg_left (ihk hk') hD0
            _ = D ^ (k + 1) * s := by rw [pow_succ]; ring
      have hsum_le : ∑ i, y i ≤ geomPhiR D m * s := by
        calc ∑ i, y i ≤ ∑ i : Fin m, D ^ i.val * s := by
                apply Finset.sum_le_sum
                intro i _
                have h := hpt i.val i.isLt
                rwa [Fin.eta i i.isLt] at h
          _ = (∑ i : Fin m, D ^ i.val) * s := by rw [Finset.sum_mul]
          _ = geomPhiR D m * s := by
                rw [geomPhiR, Fin.sum_univ_eq_sum_range]
      have hG : countingGR D m 1 = geomPhiR D m := by
        unfold countingGR
        rw [Nat.sub_add_cancel hm1]
        simp
      calc ∑ i, x i = ∑ i, y i := hsum_y.symm
        _ ≤ geomPhiR D m * s := hsum_le
        _ = s * countingGR D m 1 := by rw [hG, mul_comm]
    · -- Step case `r + 1 ≥ 2`: delete a global minimum.
      have hr1 : 1 ≤ r := by omega
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hm' : 1 ≤ m' := by omega
      haveI : NeZero m' := ⟨by omega⟩
      obtain ⟨b, -, hbmin⟩ := Finset.exists_min_image Finset.univ x
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hb_le_s : x b ≤ s := le_trans (hbmin b₀ (Finset.mem_univ b₀)) hb₀.2
      obtain ⟨hsum_y, hg_y, hcard_y⟩ := rotate b
      set y : Fin (m' + 1) → ℝ := fun i => x (b + i) with hy
      have hy0 : y 0 = x b := by simp [hy]
      have hy0_le : y 0 ≤ s := by rw [hy0]; exact hb_le_s
      have hymin : ∀ i, y 0 ≤ y i := by
        intro i
        rw [hy0]
        exact hbmin (b + i) (Finset.mem_univ _)
      -- The deleted sequence.
      set x' : Fin m' → ℝ := fun i => y i.succ with hx'
      have hsum_x' : ∑ i, x' i = (∑ i, y i) - y 0 := by
        have h := Fin.sum_univ_succAbove y 0
        simp only [Fin.succAbove_zero] at h
        have : ∑ i, x' i = ∑ i : Fin m', y i.succ := rfl
        linarith [h]
      have hcard_x' : r ≤ (Finset.univ.filter (fun i => x' i ≤ s)).card := by
        have hsum_ind := Fin.sum_univ_succAbove
          (fun i => if y i ≤ s then 1 else 0) 0
        simp only [Fin.succAbove_zero] at hsum_ind
        have hind0 : (if y 0 ≤ s then 1 else 0) = 1 := by simp [hy0_le]
        rw [hind0] at hsum_ind
        have hcy : (Finset.univ.filter (fun i => y i ≤ s)).card
            = ∑ i, (if y i ≤ s then 1 else 0) := Finset.card_filter _ _
        have hcx' : (Finset.univ.filter (fun i => x' i ≤ s)).card
            = ∑ i : Fin m', (if y i.succ ≤ s then 1 else 0) := Finset.card_filter _ _
        have hcard_y' : (Finset.univ.filter (fun i => y i ≤ s)).card
            = (Finset.univ.filter (fun i => x i ≤ s)).card := hcard_y
        have hsum_ind' : (∑ i, (if y i ≤ s then 1 else 0))
            = 1 + ∑ i : Fin m', (if y i.succ ≤ s then 1 else 0) := hsum_ind
        omega
      have hg_x' : ∀ i, x' (i + 1) ≤ D * x' i := by
        intro i
        by_cases hi : i.val + 1 < m'
        · have hsucc : (i + 1).succ = i.succ + 1 := by
            apply Fin.ext
            simp only [Fin.val_succ, Fin.add_def, Fin.val_one']
            rw [Nat.mod_eq_of_lt (show 1 < m' by omega),
              Nat.mod_eq_of_lt (show 1 < m' + 1 by omega),
              Nat.mod_eq_of_lt hi,
              Nat.mod_eq_of_lt (show i.val + 1 + 1 < m' + 1 by omega)]
          show y (i + 1).succ ≤ D * y i.succ
          rw [hsucc]
          exact hg_y i.succ
        · have hi2 : i.val + 1 = m' := by
            have := i.isLt; omega
          have h1 : i + 1 = 0 := by
            apply Fin.ext
            simp only [Fin.add_def, Fin.val_one', Fin.val_zero]
            have h2 : (i.val + 1) % m' = 0 := by
              rw [hi2]; exact Nat.mod_self _
            rw [add_comm i.val (1 % m'), Nat.mod_add_mod, add_comm 1 i.val]
            exact h2
          have h01 : (0 : Fin (m' + 1)) + 1 = (0 : Fin m').succ := by
            apply Fin.ext
            simp only [Fin.val_succ, Fin.add_def, Fin.val_zero, Fin.val_one']
            rw [Nat.mod_eq_of_lt (show 1 < m' + 1 by omega),
              Nat.mod_eq_of_lt (show 1 < m' + 1 by omega)]
          show y (i + 1).succ ≤ D * y i.succ
          rw [h1, ← h01]
          calc y (0 + 1) ≤ D * y 0 := hg_y 0
            _ ≤ D * y i.succ :=
                mul_le_mul_of_nonneg_left (hymin i.succ) hD0
      have ih_bound := ih m' hr1 (by omega) x' hg_x' hcard_x'
      have hG : countingGR D (m' + 1) (r + 1)
          = 1 + countingGR D m' r := by
        unfold countingGR
        have hnat : m' + 1 - (r + 1) + 1 = m' - r + 1 := by omega
        rw [hnat]
        push_cast
        ring
      calc ∑ i, x i = ∑ i, y i := hsum_y.symm
        _ = y 0 + ∑ i, x' i := by linarith [hsum_x']
        _ ≤ s + s * countingGR D m' r := by linarith [hy0_le, ih_bound]
        _ = s * countingGR D (m' + 1) (r + 1) := by rw [hG]; ring

/-! ## 3. From block data to the `S` bound -/

/-- Run-length divisibility feeds the sum bound: if `2 ^ (k i)`
divides `n i + 1` for each block (Lemma 8 of extra5), then
`k i ≤ log₂ (n i + 1)`, so `∑ k i ≤ ∑ log₂ (n i + 1)`.  With
`∑ k i = K` this is the hypothesis `K ≤ ∑ log₂ (n i + 1)` of
`S_le_sBound91_of_blocks`. -/
theorem sum_run_length_le_sum_logb {m : ℕ} (n k : Fin m → ℕ)
    (h : ∀ i, 2 ^ (k i) ∣ n i + 1) :
    ((∑ i, k i : ℕ) : ℝ) ≤ ∑ i, Real.logb 2 ((n i : ℝ) + 1) := by
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  have hle : 2 ^ (k i) ≤ n i + 1 :=
    Nat.le_of_dvd (by omega) (h i)
  have hlog : Real.logb 2 ((2 : ℝ) ^ (k i))
      ≤ Real.logb 2 ((n i : ℝ) + 1) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have h' : ((2 ^ (k i) : ℕ) : ℝ) ≤ ((n i + 1 : ℕ) : ℝ) := by
      exact_mod_cast hle
    push_cast at h'
    linarith
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one] at hlog

/-- The rpow form of Lemma 20 of extra5 feeds the growth bound:
if `n' + 1 ≤ (n + 1) ^ (317/200)` then
`log₂ (n' + 1) ≤ (317/200) * log₂ (n + 1)`. -/
theorem logb_growth_of_rpow_le {n n' : ℕ}
    (h : (n' : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ ((317 : ℝ) / 200)) :
    Real.logb 2 ((n' : ℝ) + 1)
      ≤ (317 / 200) * Real.logb 2 ((n : ℝ) + 1) := by
  have hlog : Real.logb 2 ((n' : ℝ) + 1)
      ≤ Real.logb 2 (((n : ℝ) + 1) ^ ((317 : ℝ) / 200)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h
  rwa [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog

/-- The `S` bound from block data at `m_loc = 91`: 91 blocks with
minima `n i > 0` and reciprocal sums `T i ≤ 3 / n i`, plateau
`plateauK0 ≤ K`, sum bound `K ≤ ∑ log₂ (n i + 1)`, and cyclic
growth `log₂ (n (i+1) + 1) ≤ (317/200) * log₂ (n i + 1)` imply
`∑ i, T i ≤ sBound91`.  This discharges the `S` hypothesis of
`m91_final_conditional`; the block data itself (existence of
`n`, `T` with these properties for a real cycle) remains a
hypothesis, as does the plateau. -/
theorem S_le_sBound91_of_blocks {K : ℕ} {n : Fin 91 → ℕ}
    {T : Fin 91 → ℝ}
    (hn : ∀ i, 0 < n i)
    (hT : ∀ i, T i ≤ 3 / (n i : ℝ))
    (hK0 : plateauK0 ≤ K)
    (hKsum : (K : ℝ) ≤ ∑ i, Real.logb 2 ((n i : ℝ) + 1))
    (hgrowth : ∀ i, Real.logb 2 ((n (i + 1) : ℝ) + 1)
      ≤ (317 / 200) * Real.logb 2 ((n i : ℝ) + 1)) :
    ∑ i, T i ≤ (sBound91 : ℝ) := by
  set x : Fin 91 → ℝ := fun i => Real.logb 2 ((n i : ℝ) + 1) with hx
  have hx_nonneg : ∀ i, 0 ≤ x i := by
    intro i
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ n i := by exact_mod_cast (hn i).le
    linarith
  -- How many blocks can be small: at most `r - 1` with `x i < e`
  -- whenever `e * G_r ≤ K₀`.
  have hcount_x : ∀ (r : ℕ) (e : ℝ), 1 ≤ r → r ≤ 91 →
      e * countingGR (317 / 200) 91 r ≤ plateauK0 →
      (Finset.univ.filter (fun i => x i < e)).card < r := by
    intro r e hr hr91 he
    by_contra hcon
    push Not at hcon
    have hB : (Finset.univ.filter (fun i => x i < e)).Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨b, hbB, hbmax⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun i => x i < e)) x hB
    rw [Finset.mem_filter] at hbB
    have hsmall : r ≤ (Finset.univ.filter (fun i => x i ≤ x b)).card := by
      apply le_trans hcon
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hbmax i (Finset.mem_filter.mpr hi)⟩
    have hbound := cyclic_counting_le (D := 317 / 200) (s := x b)
      (by norm_num) (hx_nonneg b) r 91 hr hr91 x hgrowth hsmall
    have hG : 0 < countingGR (317 / 200) 91 r :=
      countingGR_pos (by norm_num) hr
    have hlt : x b * countingGR (317 / 200) 91 r
        < e * countingGR (317 / 200) 91 r :=
      mul_lt_mul_of_pos_right hbB.2 hG
    have hK0' : (plateauK0 : ℝ) ≤ K := by exact_mod_cast hK0
    linarith [hbound, hlt, he, hK0', hKsum]
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := level_exponent_bounds_real
  have hc75 : (Finset.univ.filter (fun i => x i < 75)).card ≤ 0 := by
    have := hcount_x 1 75 (by norm_num) (by norm_num) hl1; omega
  have hc119 : (Finset.univ.filter (fun i => x i < 119)).card ≤ 1 := by
    have := hcount_x 2 119 (by norm_num) (by norm_num) hl2; omega
  have hc189 : (Finset.univ.filter (fun i => x i < 189)).card ≤ 2 := by
    have := hcount_x 3 189 (by norm_num) (by norm_num) hl3; omega
  have hc300 : (Finset.univ.filter (fun i => x i < 300)).card ≤ 3 := by
    have := hcount_x 4 300 (by norm_num) (by norm_num) hl4; omega
  have hc400 : (Finset.univ.filter (fun i => x i < 400)).card ≤ 4 := by
    have := hcount_x 5 400 (by norm_num) (by norm_num) hl5; omega
  -- Thresholds for the reciprocal sums.
  set a : ℕ → ℝ := fun e => 3 / ((2 : ℝ) ^ e - 1) with ha
  have ha_pos : ∀ e : ℕ, 1 ≤ e → 0 < (2 : ℝ) ^ e - 1 := by
    intro e he
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ e :=
      pow_le_pow_right₀ (by norm_num) he
    norm_num at this ⊢
    linarith
  have ha_mono : ∀ e f : ℕ, 1 ≤ e → e ≤ f → a f ≤ a e := by
    intro e f he hef
    show 3 / ((2 : ℝ) ^ f - 1) ≤ 3 / ((2 : ℝ) ^ e - 1)
    rw [div_le_div_iff₀ (ha_pos f (le_trans he hef)) (ha_pos e he)]
    have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ f :=
      pow_le_pow_right₀ (by norm_num) hef
    nlinarith [hpow]
  -- `a e < T i` forces `x i < e`.
  have hcount_T : ∀ e : ℕ, 1 ≤ e →
      (Finset.univ.filter (fun i => a e < T i)).card
        ≤ (Finset.univ.filter (fun i => x i < (e : ℝ))).card := by
    intro e he
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra hxge
    push Not at hxge
    -- `e ≤ log₂ (n i + 1)`, so `2 ^ e ≤ n i + 1`.
    have hrpow : (2 : ℝ) ^ (e : ℝ) ≤ (n i : ℝ) + 1 :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mp hxge
    rw [Real.rpow_natCast] at hrpow
    have hn_ge : (2 : ℝ) ^ e - 1 ≤ n i := by linarith
    have hT_le : T i ≤ a e := by
      calc T i ≤ 3 / (n i : ℝ) := hT i
        _ ≤ 3 / ((2 : ℝ) ^ e - 1) := by
            rw [div_le_div_iff₀ (by exact_mod_cast hn i) (ha_pos e he)]
            nlinarith [hn_ge]
    linarith [hi.2, hT_le]
  have hT75 : (Finset.univ.filter (fun i => a 75 < T i)).card ≤ 0 :=
    le_trans (hcount_T 75 (by norm_num)) hc75
  have hT119 : (Finset.univ.filter (fun i => a 119 < T i)).card ≤ 1 :=
    le_trans (hcount_T 119 (by norm_num)) hc119
  have hT189 : (Finset.univ.filter (fun i => a 189 < T i)).card ≤ 2 :=
    le_trans (hcount_T 189 (by norm_num)) hc189
  have hT300 : (Finset.univ.filter (fun i => a 300 < T i)).card ≤ 3 :=
    le_trans (hcount_T 300 (by norm_num)) hc300
  have hT400 : (Finset.univ.filter (fun i => a 400 < T i)).card ≤ 4 :=
    le_trans (hcount_T 400 (by norm_num)) hc400
  -- Layer-cake decomposition, pointwise.
  have ha75_119 : a 119 ≤ a 75 := ha_mono 75 119 (by norm_num) (by norm_num)
  have ha119_189 : a 189 ≤ a 119 := ha_mono 119 189 (by norm_num) (by norm_num)
  have ha189_300 : a 300 ≤ a 189 := ha_mono 189 300 (by norm_num) (by norm_num)
  have ha300_400 : a 400 ≤ a 300 := ha_mono 300 400 (by norm_num) (by norm_num)
  have hpt : ∀ i, T i ≤ a 400
      + (a 300 - a 400) * (if a 400 < T i then 1 else 0)
      + (a 189 - a 300) * (if a 300 < T i then 1 else 0)
      + (a 119 - a 189) * (if a 189 < T i then 1 else 0)
      + (a 75 - a 119) * (if a 119 < T i then 1 else 0) := by
    intro i
    -- Also `T i ≤ a 75`: no block is below the first threshold.
    have hT_le_a75 : T i ≤ a 75 := by
      by_contra h
      push Not at h
      have : i ∈ Finset.univ.filter (fun i => a 75 < T i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      have hcard := Finset.card_pos.mpr ⟨i, this⟩
      omega
    by_cases h1 : a 400 < T i <;> by_cases h2 : a 300 < T i <;>
      by_cases h3 : a 189 < T i <;> by_cases h4 : a 119 < T i <;>
      simp only [h1, h2, h3, h4, ite_true, ite_false, mul_one, mul_zero,
        add_zero] <;>
      linarith [hT_le_a75, ha75_119, ha119_189, ha189_300, ha300_400]
  -- Sum the layer cake.
  have hind : ∀ (c : ℝ) (p : Fin 91 → Prop) [DecidablePred p],
      (∑ i, c * (if p i then (1 : ℝ) else 0))
        = c * (Finset.univ.filter p).card := by
    intro c p _
    rw [← Finset.mul_sum, Finset.card_filter]
    congr 1
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hsum_le : ∑ i, T i ≤ 91 * a 400
      + (a 300 - a 400) * (Finset.univ.filter (fun i => a 400 < T i)).card
      + (a 189 - a 300) * (Finset.univ.filter (fun i => a 300 < T i)).card
      + (a 119 - a 189) * (Finset.univ.filter (fun i => a 189 < T i)).card
      + (a 75 - a 119) * (Finset.univ.filter (fun i => a 119 < T i)).card := by
    calc ∑ i, T i ≤ ∑ i, (a 400
          + (a 300 - a 400) * (if a 400 < T i then (1 : ℝ) else 0)
          + (a 189 - a 300) * (if a 300 < T i then (1 : ℝ) else 0)
          + (a 119 - a 189) * (if a 189 < T i then (1 : ℝ) else 0)
          + (a 75 - a 119) * (if a 119 < T i then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 91 * a 400
          + (a 300 - a 400)
            * (Finset.univ.filter (fun i => a 400 < T i)).card
          + (a 189 - a 300)
            * (Finset.univ.filter (fun i => a 300 < T i)).card
          + (a 119 - a 189)
            * (Finset.univ.filter (fun i => a 189 < T i)).card
          + (a 75 - a 119)
            * (Finset.univ.filter (fun i => a 119 < T i)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hind, hind, hind, hind]
          push_cast
          ring
  have hsBound : (sBound91 : ℝ)
      = a 75 + a 119 + a 189 + a 300 + 87 * a 400 := by
    unfold sBound91
    simp only [ha]
    push_cast
    ring
  rw [hsBound]
  have hc400' : ((Finset.univ.filter (fun i => a 400 < T i)).card : ℝ) ≤ 4 := by
    exact_mod_cast hT400
  have hc300' : ((Finset.univ.filter (fun i => a 300 < T i)).card : ℝ) ≤ 3 := by
    exact_mod_cast hT300
  have hc189' : ((Finset.univ.filter (fun i => a 189 < T i)).card : ℝ) ≤ 2 := by
    exact_mod_cast hT189
  have hc119' : ((Finset.univ.filter (fun i => a 119 < T i)).card : ℝ) ≤ 1 := by
    exact_mod_cast hT119
  have g1 : (a 300 - a 400)
      * (Finset.univ.filter (fun i => a 400 < T i)).card
      ≤ (a 300 - a 400) * 4 :=
    mul_le_mul_of_nonneg_left hc400' (by linarith)
  have g2 : (a 189 - a 300)
      * (Finset.univ.filter (fun i => a 300 < T i)).card
      ≤ (a 189 - a 300) * 3 :=
    mul_le_mul_of_nonneg_left hc300' (by linarith)
  have g3 : (a 119 - a 189)
      * (Finset.univ.filter (fun i => a 189 < T i)).card
      ≤ (a 119 - a 189) * 2 :=
    mul_le_mul_of_nonneg_left hc189' (by linarith)
  have g4 : (a 75 - a 119)
      * (Finset.univ.filter (fun i => a 119 < T i)).card
      ≤ (a 75 - a 119) * 1 :=
    mul_le_mul_of_nonneg_left hc119' (by linarith)
  linarith [hsum_le, g1, g2, g3, g4]

/-! ## 4. Final assembly with actual logarithms and derived `S` -/

/-- Final extra6 step with the cheap closures discharged and the
`S` bound derived from block data: a hypothetical cycle with
`m_loc = 91` blocks `n`, `T` satisfying the block hypotheses,
the extra5 plateau, the interval `(*)` for `A / K` with
`δ = log₂ 3` and `E = S / (3 * K * ln 2)`, the tight `δ`
enclosure, and the cited Simons–de Weger upper bound, is
contradictory.  Remaining hypotheses are exactly the cited /
not-yet-formalized inputs listed in the file header; in
particular the block decomposition of a real cycle and the
plateau are hypotheses, and Hercher's Theorem 21 is not used. -/
theorem m91_final_of_blocks {K A : ℕ} {n : Fin 91 → ℕ}
    {T : Fin 91 → ℝ} {S : ℝ}
    (hSdef : S = ∑ i, T i)
    (hn : ∀ i, 0 < n i)
    (hT : ∀ i, T i ≤ 3 / (n i : ℝ))
    (hK0 : plateauK0 ≤ K)
    (hKsum : (K : ℝ) ≤ ∑ i, Real.logb 2 ((n i : ℝ) + 1))
    (hgrowth : ∀ i, Real.logb 2 ((n (i + 1) : ℝ) + 1)
      ≤ (317 / 200) * Real.logb 2 ((n i : ℝ) + 1))
    (hL : (12261796429850908150604 : ℝ) / 7736332199829210068325
      < Real.logb 2 3)
    (hA1 : Real.logb 2 3 < (A : ℝ) / K)
    (hA2 : (A : ℝ) / K
      < Real.logb 2 3 + S / (3 * K * Real.log 2))
    (hR : Real.logb 2 3 + 19 / 10 ^ 44
      < (325919355854421968365 : ℝ) / 205632218873398596256)
    (hupper : (K : ℝ)
      < 14784 / 10000 * 91 * (Real.logb 2 3) ^ 91) :
    False := by
  have hS : S ≤ (sBound91 : ℝ) := by
    rw [hSdef]
    exact S_le_sBound91_of_blocks hn hT hK0 hKsum hgrowth
  obtain ⟨hδlo, hδhi⟩ := logb_two_three_bounds
  exact m91_final_conditional hK0 hS log_two_ge rfl hL hA1 hA2 hR
    (by linarith) (by linarith) hupper

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.log_two_ge
#print axioms CollatzFormal.logb_two_three_bounds
#print axioms CollatzFormal.level_exponent_bounds_real
#print axioms CollatzFormal.cyclic_counting_le
#print axioms CollatzFormal.sum_run_length_le_sum_logb
#print axioms CollatzFormal.logb_growth_of_rpow_le
#print axioms CollatzFormal.S_le_sBound91_of_blocks
#print axioms CollatzFormal.m91_final_of_blocks
