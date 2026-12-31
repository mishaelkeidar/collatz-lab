/-
Track C, 30 December 2026 (night session): connecting
`PaperInputs93.lean` to the composition chain
(`Composition93.lean`) and minimizing the remaining paper inputs
of `m_loc ≥ 93`.

Before this file, `m_loc_ge_93_of_standardVerification` took two
paper inputs: `hKq92` (`m_loc = 92 → K = plateauK0`) and
`hTwin92` (the `T`-window).  `PaperInputs93.lean` had formalized
the Farey core of `hKq92`, reducing it to (a) the plateau
`plateauK0 ≤ K` at `m_loc = 92`, (b) the interval margin
`E ≤ 1/10^41` (the interval `(*)` itself is
`cycle_interval_star`; what was missing was the `S` bound at
`m_loc = 92`), and (c) the cited Simons-de Weger upper-bound
formula at `m_loc = 92`.  Its header also still listed the
plateau and the `S` bound as paper inputs.

This file discharges (a) and (b) in Lean, so `hKq92` is no
longer a paper input at all:

1. `plateauK0_le_of_opening92`: the same six extra5 bootstrap
   levels as `plateauK0_le_of_opening` (`MlocChain.lean`, at
   `m_loc = 91`), with the same Farey certificates, run at
   `m_loc = 92`.  The only changes are `m = 92` and each level's
   `E0` lowered by 1: at `m = 92` the bound
   `E0 + 1 ≤ (200/317)^(h-1) * (Klo/92)` fails by less than 1
   for the `m = 91` values, and lowering `E0` by 1 doubles the
   negligible term `3/2^(E0-1)`, which is a tiny fraction of the
   level's `S` bound (the segment term dominates), so every
   Farey check still passes with margin (worst level:
   error/gap ≈ 0.89).  Inputs: the cited opening
   `700000000000 ≤ K` at `m_loc = 92` specifically (not a
   uniform `∀ m` form), and `hmin`/`hpred` at `2^71`.

2. `sum_recip_le_92_of_plateau`: the reciprocal sum
   `S = ∑ j < K, 1 / x j ≤ (319/100) / 2^71` at `m_loc = 92`,
   from the plateau, `hmin`, and the cyclic counting lemma.
   At most `r - 1` blocks have `log₂ (n i + 1) < e_r` for
   `(r, e_r) = (2,75), (3,119), (4,189), (5,300), (6,476)`
   (exact checks `e_r * countingGR (317/200) 92 r ≤ plateauK0`),
   the smallest block is instead bounded by `hmin`
   (`T i ≤ 3 / n i < 3 / 2^71`; the `r = 1` counting threshold
   `47.59` is weaker than the verification), and a layer-cake
   sum gives `S ≤ 3/2^71 + a₇₅ + a₁₁₉ + a₁₈₉ + a₃₀₀ + 87·a₄₇₆`
   with `a_e = 3/(2^e - 1)`, i.e. coefficient `≈ 3.1875` of
   `1/2^71`, matching the paper's `S ≤ 3.1875/X₀`.  The margin
   actually needed for `E ≤ 1/10^41` would allow coefficient
   `≈ 10.05`, so this is not tight.

3. `K_eq_plateauK0_of_opening_upper92`: `hKq92` derived.
   Plateau (1) + `S` bound (2) + interval `(*)`
   (`cycle_interval_star`) give the margin `E ≤ 1/10^41`;
   the cited upper-bound formula at `m_loc = 92` gives
   `K < 344·10^18` (`K_lt_of_cited_upper92`); the Farey core
   (`K_eq_plateauK0_of_farey92`) concludes `K = plateauK0`.

4. `m_loc_ge_93_of_cited92`: the composition with `hKq92`
   replaced by the two cited Simons-de Weger inputs at
   `m_loc = 92` (opening and upper-bound formula, each stated
   only under `m_loc = 92`).  Remaining inputs, exactly:
   cited verification `StandardVerification (2^71)`,
   nontriviality, the cited opening/upper bound for
   `1 ≤ m_loc ≤ 91` (existing form, unchanged), the cited
   opening/upper bound at `m_loc = 92`, and `hTwin92` (still
   entirely on paper: the `S`-identity and residual bound
   behind the `T`-window).  No conclusion is weakened:
   the conclusion is the same `93 ≤ m_loc`.

Sign-sensitivity (glue list): the interval `(*)` uses
`log (1 + 1/(3x)) > 0`, i.e. the `+1` of `3n + 1`; for `3n - 1`
the inequality direction flips and `A/K < log₂ 3`.  `hmin`/
`hpred` come from the cited verification plus the merging
predecessor, which exists only for `3n + 1`.  The counting and
Farey steps are sign-blind arithmetic once those inputs are
granted.  The known negative cycle `{-5, -7}` and the `3n - 1`
cycle `{5, 7}` fail `hmin`/nontriviality-scale inputs, not the
arithmetic.  This is conditional on the cited inputs above; it
is not a proof of the Collatz conjecture, and no novelty claim
is made.

Imports: specific modules only, never all of Mathlib.
-/

import CollatzLean.Composition93
import CollatzLean.PaperInputs93
import CollatzLean.MlocChain
import Mathlib.Tactic.Linarith

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. The plateau at `m_loc = 92` -/

/-- The extra5 plateau at `m_loc = 92`: same six bootstrap levels
and Farey certificates as `plateauK0_le_of_opening` (at
`m_loc = 91`), with each `E0` lowered by 1 (see file header).
Inputs: cited opening `700000000000 ≤ K` and `hmin`/`hpred` at
`2^71`.  The upper-bound formula is not used. -/
theorem plateauK0_le_of_opening92 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm92 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 92)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) :
    plateauK0 ≤ K := by
  have level1 : 5750934602875680 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 74)
      (pL := 766512153894657) (qL := 483615324366283) (r := 9115015689657667) (s := 5750934602875680)
      (pR := 8348503535763010) (qR := 5267319278509397)
      hK x hxodd hxpos hstep hperiod hm92.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 5750934602875680) (h := 60) (E0 := 97)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm92.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 69) (E0 := 107)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm92.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 78)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm92.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level5 : 77692117359936589403 ≤ K := by
    refine bootstrap_level (Klo := 27444133206411171953) (h := 79) (E0 := 73)
      (pL := 79641170620168673833) (qL := 50247984153525417450) (r := 123139092617126647266) (s := 77692117359936589403)
      (pR := 43497921996957973433) (qR := 27444133206411171953)
      hK x hxodd hxpos hstep hperiod hm92.symm level4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level6 : 205632218873398596256 ≤ K := by
    refine bootstrap_level (Klo := 77692117359936589403) (h := 81) (E0 := 82)
      (pL := 202780263237295321099) (qL := 127940101513462006853) (r := 325919355854421968365) (s := 205632218873398596256)
      (pR := 123139092617126647266) (qR := 77692117359936589403)
      hK x hxodd hxpos hstep hperiod hm92.symm level5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact level6

/-! ## 2. The `S` bound at `m_loc = 92` from counting + `hmin` -/

/-- Counting at `m_loc = 92` with the plateau as an inequality:
fewer than `r` blocks can have `log₂ (n i + 1) < e` whenever
`e * countingGR (317/200) 92 r ≤ plateauK0 ≤ K`.  (Generalizes
`counting_card_lt` in `KqExclusion.lean`, which assumes
`∑ k i = plateauK0` exactly; here `∑ k i = K` and
`plateauK0 ≤ K`.) -/
theorem counting_card_lt92_of_plateau_le {K : ℕ} {n k : ℕ → ℕ}
    (hdvd : ∀ i < 92, 2 ^ (k i) ∣ n i + 1)
    (hsum_k : ∑ i ∈ range 92, k i = K)
    (hK0 : plateauK0 ≤ K)
    (hgrowth : ∀ i < 92, Real.logb 2 ((n ((i + 1) % 92) : ℝ) + 1)
      ≤ 317 / 200 * Real.logb 2 ((n i : ℝ) + 1))
    {e : ℝ} {r : ℕ} (hr : 1 ≤ r) (hr92 : r ≤ 92)
    (he : e * countingGR (317 / 200) 92 r ≤ plateauK0) :
    (Finset.univ.filter
      (fun i : Fin 92 => Real.logb 2 ((n i.val : ℝ) + 1) < e)).card
      < r := by
  set x : Fin 92 → ℝ := fun i => Real.logb 2 ((n i.val : ℝ) + 1)
    with hx
  have hx_nonneg : ∀ i, 0 ≤ x i := by
    intro i
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ n i.val := by positivity
    linarith
  have hKsum : (plateauK0 : ℝ) ≤ ∑ i, x i := by
    have h := sum_run_length_le_sum_logb (fun i : Fin 92 => n i.val)
      (fun i : Fin 92 => k i.val) (fun i => hdvd i.val i.isLt)
    rw [Fin.sum_univ_eq_sum_range k 92, hsum_k] at h
    have hK0' : (plateauK0 : ℝ) ≤ K := by exact_mod_cast hK0
    linarith
  have hgrowthF : ∀ i : Fin 92, x (i + 1) ≤ 317 / 200 * x i := by
    intro i
    have hval : (i + 1).val = (i.val + 1) % 92 := by
      simp [Fin.add_def]
    show Real.logb 2 ((n (i + 1).val : ℝ) + 1)
      ≤ 317 / 200 * Real.logb 2 ((n i.val : ℝ) + 1)
    rw [hval]
    exact hgrowth i.val i.isLt
  by_contra hcon
  push Not at hcon
  have hB : (Finset.univ.filter
      (fun i : Fin 92 => Real.logb 2 ((n i.val : ℝ) + 1) < e)).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨b, hbB, hbmax⟩ := Finset.exists_max_image
    (Finset.univ.filter
      (fun i : Fin 92 => Real.logb 2 ((n i.val : ℝ) + 1) < e)) x hB
  rw [Finset.mem_filter] at hbB
  have hsmall : r ≤ (Finset.univ.filter (fun i => x i ≤ x b)).card := by
    apply le_trans hcon
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hbmax i (Finset.mem_filter.mpr hi)⟩
  have hbound := cyclic_counting_le (D := 317 / 200) (s := x b)
    (by norm_num) (hx_nonneg b) r 92 hr hr92 x hgrowthF hsmall
  have hG : 0 < countingGR (317 / 200) 92 r :=
    countingGR_pos (by norm_num) hr
  have hlt : x b * countingGR (317 / 200) 92 r
      < e * countingGR (317 / 200) 92 r :=
    mul_lt_mul_of_pos_right hbB.2 hG
  linarith [hbound, hlt, he, hKsum]

/-- Exact level exponents at `m_loc = 92`, in real form:
`e_r * G_r ≤ plateauK0` for `(r, e_r) = (2,75), (3,119),
(4,189), (5,300), (6,476)`.  Hence at most `r - 1` blocks can
have `log₂ (n i + 1) < e_r`.  (The `r = 1` threshold would be
`47.59`, weaker than the verification bound `2^71` used for the
smallest block instead.) -/
theorem level_exponent_bounds_92 :
    (75 : ℝ) * countingGR (317 / 200) 92 2 ≤ plateauK0
    ∧ (119 : ℝ) * countingGR (317 / 200) 92 3 ≤ plateauK0
    ∧ (189 : ℝ) * countingGR (317 / 200) 92 4 ≤ plateauK0
    ∧ (300 : ℝ) * countingGR (317 / 200) 92 5 ≤ plateauK0
    ∧ (476 : ℝ) * countingGR (317 / 200) 92 6 ≤ plateauK0 := by
  have cast_le : ∀ {e : ℚ} {r : ℕ},
      e * countingG (317 / 200 : ℚ) 92 r ≤ plateauK0 →
      (e : ℝ) * countingGR (317 / 200 : ℝ) 92 r ≤ plateauK0 := by
    intro e r h
    have h' : ((e * countingG (317 / 200 : ℚ) 92 r : ℚ) : ℝ)
        ≤ ((plateauK0 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [cast_countingGR]
    exact h'
  refine ⟨cast_le ?_, cast_le ?_, cast_le ?_, cast_le ?_,
    cast_le ?_⟩ <;>
    · unfold countingG
      rw [geomPhi_eq (by norm_num : (317 / 200 : ℚ) ≠ 1)]
      norm_num [plateauK0]

/-- Abstract five-threshold layer cake: if `t ≤ b` and
`a₁ ≤ a₂ ≤ a₃ ≤ a₄ ≤ a₅ ≤ b`, then `t` is at most `a₁` plus the
successive increments, each counted only when `t` exceeds the
corresponding threshold.  Stated abstractly so the case split
does not unfold the concrete thresholds. -/
theorem layer_cake_five {t b a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ht : t ≤ b) (h₁ : a₁ ≤ a₂) (h₂ : a₂ ≤ a₃) (h₃ : a₃ ≤ a₄)
    (h₄ : a₄ ≤ a₅) (_h₅ : a₅ ≤ b) :
    t ≤ a₁ + (a₂ - a₁) * (if a₁ < t then 1 else 0)
      + (a₃ - a₂) * (if a₂ < t then 1 else 0)
      + (a₄ - a₃) * (if a₃ < t then 1 else 0)
      + (a₅ - a₄) * (if a₄ < t then 1 else 0)
      + (b - a₅) * (if a₅ < t then 1 else 0) := by
  by_cases c₁ : a₁ < t <;> by_cases c₂ : a₂ < t <;>
    by_cases c₃ : a₃ < t <;> by_cases c₄ : a₄ < t <;>
    by_cases c₅ : a₅ < t <;>
    simp only [c₁, c₂, c₃, c₄, c₅, ite_true, ite_false, mul_one,
      mul_zero, add_zero] <;>
    linarith

/-- Indicator sums over `Fin 92` count the filter card. -/
theorem indicator_sum_card_fin92 (c : ℝ) (p : Fin 92 → Prop)
    [DecidablePred p] :
    (∑ i, c * (if p i then (1 : ℝ) else 0))
      = c * (Finset.univ.filter p).card := by
  rw [← Finset.mul_sum, Finset.card_filter]
  congr 1
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]

/-- Exact numeric coefficient bound for the layer cake:
`3/2^71 + a₇₅ + a₁₁₉ + a₁₈₉ + a₃₀₀ + 87·a₄₇₆ ≤ 3.19/2^71`
with `a_e = 3/(2^e - 1)` (value `≈ 3.1875/2^71`). -/
theorem layer_cake_coeff_bound :
    3 / (2 : ℝ) ^ 71 + 3 / ((2 : ℝ) ^ 75 - 1)
      + 3 / ((2 : ℝ) ^ 119 - 1) + 3 / ((2 : ℝ) ^ 189 - 1)
      + 3 / ((2 : ℝ) ^ 300 - 1) + 87 * (3 / ((2 : ℝ) ^ 476 - 1))
      ≤ 319 / 100 / (2 : ℝ) ^ 71 := by
  have ha75' : 3 / ((2 : ℝ) ^ 75 - 1)
      ≤ 188 / 1000 / (2 : ℝ) ^ 71 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    norm_num
  have ha119' : 3 / ((2 : ℝ) ^ 119 - 1)
      ≤ 1 / 10000 / (2 : ℝ) ^ 71 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    norm_num
  have ha189' : 3 / ((2 : ℝ) ^ 189 - 1)
      ≤ 1 / 10000 / (2 : ℝ) ^ 71 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    norm_num
  have ha300' : 3 / ((2 : ℝ) ^ 300 - 1)
      ≤ 1 / 10000 / (2 : ℝ) ^ 71 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    norm_num
  have ha476' : 87 * (3 / ((2 : ℝ) ^ 476 - 1))
      ≤ 1 / 10000 / (2 : ℝ) ^ 71 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num)
      (by positivity)]
    norm_num
  have hsplit : 319 / 100 / (2 : ℝ) ^ 71
      = 3 / (2 : ℝ) ^ 71 + 188 / 1000 / (2 : ℝ) ^ 71
        + 1 / 10000 / (2 : ℝ) ^ 71 + 1 / 10000 / (2 : ℝ) ^ 71
        + 1 / 10000 / (2 : ℝ) ^ 71 + 1 / 10000 / (2 : ℝ) ^ 71
        + 16 / 10000 / (2 : ℝ) ^ 71 := by
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div,
      ← add_div]
    norm_num
  have hnn : (0 : ℝ) ≤ 16 / 10000 / (2 : ℝ) ^ 71 := by positivity
  linarith [ha75', ha119', ha189', ha300', ha476', hsplit, hnn]

/-- The reciprocal-sum bound at `m_loc = 92`: from the plateau
`plateauK0 ≤ K` and `hmin` at `2^71`,
`S = ∑ j < K, 1 / x j ≤ (319/100) / 2^71`
(coefficient `3.19`; the layer-cake value is `≈ 3.1875`, the
paper's `S ≤ 3.1875/X₀`).  Counting bounds how many blocks can
be small (`level_exponent_bounds_92`); the smallest block is
bounded by `hmin` directly. -/
theorem sum_recip_le_92_of_plateau {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm92 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      = 92)
    (hK0 : plateauK0 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ)) :
    (∑ j ∈ range K, 1 / (x j : ℝ)) ≤ 319 / 100 / (2 : ℝ) ^ 71 := by
  obtain ⟨m, n, k, T, _hm_pos, hm_eq, hn_pos, _hn_odd, _hk_pos,
    hT_le, hdvd, hsum_k, hsum_T, hgrowth, _hnext, _hrun, _hterm,
    _hTdef, hn_mem⟩ :=
    cycle_blocks_exist hK x hxodd hxpos hstep hperiod
  have hm : m = 92 := by rw [hm_eq, hm92]
  subst hm
  -- Work with the blocks as a `Fin 92` family.
  set TF : Fin 92 → ℝ := fun i => T i.val with hTF
  have hTF_le : ∀ i : Fin 92, TF i ≤ 3 / (n i.val : ℝ) :=
    fun i => hT_le i.val i.isLt
  have hnR : ∀ i : Fin 92, (0 : ℝ) < n i.val :=
    fun i => by exact_mod_cast hn_pos i.val i.isLt
  -- Every block minimum exceeds `2^71` (it is a cycle value).
  have hn_gt : ∀ i : Fin 92, (2 : ℝ) ^ 71 < (n i.val : ℝ) := by
    intro i
    obtain ⟨j, hj⟩ := hn_mem i.val i.isLt
    rw [hj]
    exact hmin j
  set b : ℝ := 3 / (2 : ℝ) ^ 71 with hb
  have hTF_b : ∀ i : Fin 92, TF i ≤ b := by
    intro i
    refine le_trans (hTF_le i) ?_
    rw [hb, div_le_div_iff₀ (hnR i) (by positivity)]
    nlinarith [hn_gt i]
  -- Thresholds for the reciprocal sums.
  set a : ℕ → ℝ := fun e => 3 / ((2 : ℝ) ^ e - 1) with ha
  have ha_pos : ∀ e : ℕ, 1 ≤ e → 0 < (2 : ℝ) ^ e - 1 := by
    intro e he
    have h : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ e :=
      pow_le_pow_right₀ (by norm_num) he
    norm_num at h ⊢
    linarith
  have ha_mono : ∀ e f : ℕ, 1 ≤ e → e ≤ f → a f ≤ a e := by
    intro e f he hef
    show 3 / ((2 : ℝ) ^ f - 1) ≤ 3 / ((2 : ℝ) ^ e - 1)
    rw [div_le_div_iff₀ (ha_pos f (le_trans he hef)) (ha_pos e he)]
    have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ f :=
      pow_le_pow_right₀ (by norm_num) hef
    nlinarith [hpow]
  -- `a e < TF i` forces `log₂ (n i + 1) < e`.
  have hcount_T : ∀ e : ℕ, 1 ≤ e →
      (Finset.univ.filter (fun i : Fin 92 => a e < TF i)).card
        ≤ (Finset.univ.filter
            (fun i : Fin 92 =>
              Real.logb 2 ((n i.val : ℝ) + 1) < (e : ℝ))).card := by
    intro e he
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra hxge
    push Not at hxge
    have hrpow : (2 : ℝ) ^ (e : ℝ) ≤ (n i.val : ℝ) + 1 :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mp hxge
    rw [Real.rpow_natCast] at hrpow
    have hn_ge : (2 : ℝ) ^ e - 1 ≤ n i.val := by linarith
    have hT_le_a : TF i ≤ a e := by
      calc TF i ≤ 3 / (n i.val : ℝ) := hTF_le i
        _ ≤ 3 / ((2 : ℝ) ^ e - 1) := by
            rw [div_le_div_iff₀ (hnR i) (ha_pos e he)]
            nlinarith [hn_ge]
    linarith [hi.2, hT_le_a]
  obtain ⟨hl75, hl119, hl189, hl300, hl476⟩ :=
    level_exponent_bounds_92
  have hc : ∀ (e : ℕ) (r : ℕ), 1 ≤ e → 1 ≤ r → r ≤ 92 →
      (e : ℝ) * countingGR (317 / 200) 92 r ≤ plateauK0 →
      (Finset.univ.filter (fun i : Fin 92 => a e < TF i)).card
        ≤ r - 1 := by
    intro e r he hr hr92 hle
    have h1 := hcount_T e he
    have h2 := counting_card_lt92_of_plateau_le hdvd hsum_k hK0
      hgrowth hr hr92 hle
    omega
  have hT75 := hc 75 2 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hl75)
  have hT119 := hc 119 3 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hl119)
  have hT189 := hc 189 4 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hl189)
  have hT300 := hc 300 5 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hl300)
  have hT476 := hc 476 6 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast hl476)
  -- Layer-cake decomposition, pointwise.
  have ha75_b : a 75 ≤ b := by
    show 3 / ((2 : ℝ) ^ 75 - 1) ≤ 3 / (2 : ℝ) ^ 71
    rw [div_le_div_iff₀ (ha_pos 75 (by norm_num)) (by positivity)]
    norm_num
  have hmono1 : a 476 ≤ a 300 :=
    ha_mono 300 476 (by norm_num) (by norm_num)
  have hmono2 : a 300 ≤ a 189 :=
    ha_mono 189 300 (by norm_num) (by norm_num)
  have hmono3 : a 189 ≤ a 119 :=
    ha_mono 119 189 (by norm_num) (by norm_num)
  have hmono4 : a 119 ≤ a 75 :=
    ha_mono 75 119 (by norm_num) (by norm_num)
  have hpt : ∀ i : Fin 92, TF i ≤ a 476
      + (a 300 - a 476) * (if a 476 < TF i then 1 else 0)
      + (a 189 - a 300) * (if a 300 < TF i then 1 else 0)
      + (a 119 - a 189) * (if a 189 < TF i then 1 else 0)
      + (a 75 - a 119) * (if a 119 < TF i then 1 else 0)
      + (b - a 75) * (if a 75 < TF i then 1 else 0) := by
    intro i
    exact layer_cake_five (hTF_b i) hmono1 hmono2 hmono3 hmono4
      ha75_b
  have hsum_le : ∑ i, TF i ≤ 92 * a 476
      + (a 300 - a 476)
        * (Finset.univ.filter (fun i : Fin 92 => a 476 < TF i)).card
      + (a 189 - a 300)
        * (Finset.univ.filter (fun i : Fin 92 => a 300 < TF i)).card
      + (a 119 - a 189)
        * (Finset.univ.filter (fun i : Fin 92 => a 189 < TF i)).card
      + (a 75 - a 119)
        * (Finset.univ.filter (fun i : Fin 92 => a 119 < TF i)).card
      + (b - a 75)
        * (Finset.univ.filter (fun i : Fin 92 => a 75 < TF i)).card := by
    calc ∑ i, TF i ≤ ∑ i, (a 476
          + (a 300 - a 476) * (if a 476 < TF i then (1 : ℝ) else 0)
          + (a 189 - a 300) * (if a 300 < TF i then (1 : ℝ) else 0)
          + (a 119 - a 189) * (if a 189 < TF i then (1 : ℝ) else 0)
          + (a 75 - a 119) * (if a 119 < TF i then (1 : ℝ) else 0)
          + (b - a 75) * (if a 75 < TF i then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 92 * a 476
          + (a 300 - a 476)
            * (Finset.univ.filter (fun i : Fin 92 => a 476 < TF i)).card
          + (a 189 - a 300)
            * (Finset.univ.filter (fun i : Fin 92 => a 300 < TF i)).card
          + (a 119 - a 189)
            * (Finset.univ.filter (fun i : Fin 92 => a 189 < TF i)).card
          + (a 75 - a 119)
            * (Finset.univ.filter (fun i : Fin 92 => a 119 < TF i)).card
          + (b - a 75)
            * (Finset.univ.filter (fun i : Fin 92 => a 75 < TF i)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            indicator_sum_card_fin92, indicator_sum_card_fin92,
            indicator_sum_card_fin92, indicator_sum_card_fin92,
            indicator_sum_card_fin92]
          push_cast
          ring
  -- Insert the counting bounds (cards as reals).
  have hc476 : ((Finset.univ.filter
      (fun i : Fin 92 => a 476 < TF i)).card : ℝ) ≤ 5 := by
    have h := hT476; norm_num at h ⊢; exact_mod_cast h
  have hc300 : ((Finset.univ.filter
      (fun i : Fin 92 => a 300 < TF i)).card : ℝ) ≤ 4 := by
    have h := hT300; norm_num at h ⊢; exact_mod_cast h
  have hc189 : ((Finset.univ.filter
      (fun i : Fin 92 => a 189 < TF i)).card : ℝ) ≤ 3 := by
    have h := hT189; norm_num at h ⊢; exact_mod_cast h
  have hc119 : ((Finset.univ.filter
      (fun i : Fin 92 => a 119 < TF i)).card : ℝ) ≤ 2 := by
    have h := hT119; norm_num at h ⊢; exact_mod_cast h
  have hc75 : ((Finset.univ.filter
      (fun i : Fin 92 => a 75 < TF i)).card : ℝ) ≤ 1 := by
    have h := hT75; norm_num at h ⊢; exact_mod_cast h
  have g1 : (a 300 - a 476)
      * (Finset.univ.filter (fun i : Fin 92 => a 476 < TF i)).card
      ≤ (a 300 - a 476) * 5 :=
    mul_le_mul_of_nonneg_left hc476 (by linarith)
  have g2 : (a 189 - a 300)
      * (Finset.univ.filter (fun i : Fin 92 => a 300 < TF i)).card
      ≤ (a 189 - a 300) * 4 :=
    mul_le_mul_of_nonneg_left hc300 (by linarith)
  have g3 : (a 119 - a 189)
      * (Finset.univ.filter (fun i : Fin 92 => a 189 < TF i)).card
      ≤ (a 119 - a 189) * 3 :=
    mul_le_mul_of_nonneg_left hc189 (by linarith)
  have g4 : (a 75 - a 119)
      * (Finset.univ.filter (fun i : Fin 92 => a 119 < TF i)).card
      ≤ (a 75 - a 119) * 2 :=
    mul_le_mul_of_nonneg_left hc119 (by linarith)
  have g5 : (b - a 75)
      * (Finset.univ.filter (fun i : Fin 92 => a 75 < TF i)).card
      ≤ (b - a 75) * 1 :=
    mul_le_mul_of_nonneg_left hc75 (by linarith)
  -- `∑ TF = S`, and the final exact numeric bound
  -- `b + a75 + a119 + a189 + a300 + 87 * a476 ≤ 3.19 / 2^71`.
  have hsum_eq : ∑ i, TF i = ∑ j ∈ range K, 1 / (x j : ℝ) := by
    rw [← hsum_T]
    exact Fin.sum_univ_eq_sum_range T 92
  rw [← hsum_eq]
  have hnum : b + a 75 + a 119 + a 189 + a 300 + 87 * a 476
      ≤ 319 / 100 / (2 : ℝ) ^ 71 :=
    layer_cake_coeff_bound
  calc ∑ i, TF i ≤ 92 * a 476 + 5 * (a 300 - a 476)
        + 4 * (a 189 - a 300) + 3 * (a 119 - a 189)
        + 2 * (a 75 - a 119) + (b - a 75) := by
        linarith [hsum_le, g1, g2, g3, g4, g5]
    _ = b + a 75 + a 119 + a 189 + a 300 + 87 * a 476 := by ring
    _ ≤ 319 / 100 / (2 : ℝ) ^ 71 := hnum

/-! ## 3. `hKq92` derived, and the composition without it -/

/-- `hKq92` derived in Lean: an actual cycle with `m_loc = 92`,
the cited opening and upper-bound formula at `m_loc = 92`, and
`hmin`/`hpred` at `2^71` satisfy `K = plateauK0`.  This is the
former paper input `hKq92`, now a theorem modulo exactly those
cited inputs: plateau (`plateauK0_le_of_opening92`) + `S` bound
(`sum_recip_le_92_of_plateau`) + interval `(*)`
(`cycle_interval_star`) give the Farey margin `E ≤ 1/10^41`,
the cited upper bound gives `K < 344·10^18`
(`K_lt_of_cited_upper92`), and `K_eq_plateauK0_of_farey92`
concludes. -/
theorem K_eq_plateauK0_of_opening_upper92 {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm92 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      = 92)
    (hopening : 700000000000 ≤ K)
    (hupper : (K : ℝ)
      < 14784 / 10000 * 92 * (Real.logb 2 3) ^ 92)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) :
    K = plateauK0 := by
  have hplateau : plateauK0 ≤ K :=
    plateauK0_le_of_opening92 hK x hxodd hxpos hstep hperiod hm92
      hopening hmin hpred
  have hS : (∑ j ∈ range K, 1 / (x j : ℝ))
      ≤ 319 / 100 / (2 : ℝ) ^ 71 :=
    sum_recip_le_92_of_plateau hK x hxodd hxpos hstep hperiod hm92
      hplateau hmin
  obtain ⟨hlo, hhi⟩ := cycle_interval_star hK x hxodd hxpos hstep
    hperiod
  -- The Farey margin: `E = S / (3 K ln 2) ≤ 1 / 10^41`.
  have hS_nonneg : 0 ≤ ∑ j ∈ range K, 1 / (x j : ℝ) := by
    apply Finset.sum_nonneg
    intro j _
    positivity
  have hplateauR : (plateauK0 : ℝ) ≤ K := by exact_mod_cast hplateau
  have hden_pos : (0 : ℝ) < 3 * plateauK0 * (69 / 100) := by
    unfold plateauK0
    positivity
  have hden_le : 3 * (plateauK0 : ℝ) * (69 / 100)
      ≤ 3 * K * Real.log 2 := by
    have h1 : (3 : ℝ) * plateauK0 ≤ 3 * K := by linarith
    have h2 : (69 : ℝ) / 100 ≤ Real.log 2 := log_two_ge
    have h3 : (0 : ℝ) ≤ 69 / 100 := by norm_num
    have h4 : (0 : ℝ) ≤ 3 * K := by positivity
    nlinarith [mul_le_mul h1 h2 h3 h4]
  have hE : (∑ j ∈ range K, 1 / (x j : ℝ)) / (3 * K * Real.log 2)
      ≤ 1 / 10 ^ 41 := by
    calc (∑ j ∈ range K, 1 / (x j : ℝ)) / (3 * K * Real.log 2)
        ≤ (∑ j ∈ range K, 1 / (x j : ℝ))
            / (3 * plateauK0 * (69 / 100)) :=
          div_le_div_of_nonneg_left hS_nonneg hden_pos hden_le
      _ ≤ (319 / 100 / (2 : ℝ) ^ 71)
            / (3 * plateauK0 * (69 / 100)) :=
          div_le_div_of_nonneg_right hS hden_pos.le
      _ ≤ 1 / 10 ^ 41 := by
          rw [div_le_div_iff₀ hden_pos (by norm_num)]
          unfold plateauK0
          norm_num
  exact K_eq_plateauK0_of_farey92 hplateau
    (K_lt_of_cited_upper92 hupper) hlo hhi hE

/-- Control: the cited opening/upper-bound pair at `m_loc = 92`
is not vacuous at `K = plateauK0` itself: the opening holds,
and even with `log₂ 3` replaced by its lower bound `79/50`
(`logb_two_three_bounds`), the upper-bound right-hand side
exceeds `plateauK0`.  Exact rational check. -/
theorem plateauK0_opening_upper92_numeric :
    700000000000 ≤ plateauK0
    ∧ (plateauK0 : ℝ) < 14784 / 10000 * 92 * (79 / 50 : ℝ) ^ 92 := by
  constructor <;> norm_num [plateauK0]

/-- The composition with `hKq92` discharged: `93 ≤ m_loc` modulo
exactly (i) cited verification `StandardVerification (2^71)`,
(ii) nontriviality, (iii) cited opening/upper bound for
`1 ≤ m_loc ≤ 91` (existing form), (iv) cited opening/upper
bound at `m_loc = 92` (each stated only under `m_loc = 92`),
and (v) `hTwin92`, still on paper.  Same conclusion as
`m_loc_ge_93_of_standardVerification`; the former paper input
`hKq92` is derived inside via
`K_eq_plateauK0_of_opening_upper92`.  Conditional on those
inputs; not a proof of the Collatz conjecture. -/
theorem m_loc_ge_93_of_cited92 {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hnontriv : ∃ j, x j ≠ 1)
    (hstd : StandardVerification (2 ^ 71))
    (hopening : ∀ m : ℕ, 1 ≤ m → m ≤ 91 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      700000000000 ≤ K)
    (hupper : ∀ m : ℕ, 1 ≤ m → m ≤ 91 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      (K : ℝ) < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m)
    (hopening92 : (filter (fun j => 2 ≤ accelExp (x j))
        (range K)).card = 92 → 700000000000 ≤ K)
    (hupper92 : (filter (fun j => 2 ≤ accelExp (x j))
        (range K)).card = 92 →
      (K : ℝ) < 14784 / 10000 * 92 * (Real.logb 2 3) ^ 92)
    (hTwin92 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        = 92 → ∀ (n k : ℕ → ℕ) (T : ℕ → ℝ),
        (∀ i < 92, 0 < n i) → (∀ i < 92, (n i) % 2 = 1) →
        (∀ i < 92, 1 ≤ k i) → (∀ i < 92, 2 ^ (k i) ∣ n i + 1) →
        (∑ i ∈ range 92, k i = K) →
        (∀ i < 92, Real.logb 2 ((n ((i + 1) % 92) : ℝ) + 1)
          ≤ 317 / 200 * Real.logb 2 ((n i : ℝ) + 1)) →
        (∀ i < 92, n ((i + 1) % 92) = accel^[k i] (n i)) →
        (∀ i < 92, ∀ t < k i - 1, accelExp (accel^[t] (n i)) = 1) →
        (∀ i < 92, 2 ≤ accelExp (accel^[k i - 1] (n i))) →
        (∀ i < 92, T i
          = ∑ t ∈ range (k i), 1 / ((accel^[t] (n i) : ℕ) : ℝ)) →
        (∀ i < 92, ∃ j, n i = x j) →
        (∑ i ∈ range 92, T i) = ∑ j ∈ range K, 1 / (x j : ℝ) →
        K = plateauK0 →
        ∃ i0, i0 < 92 ∧ (∀ i < 92, n i0 ≤ n i)
          ∧ 48839 / 100000 / (2 : ℝ) ^ 71 ≤ T i0
          ∧ T i0 ≤ 63049 / 100000 / (2 : ℝ) ^ 71) :
    93 ≤ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card := by
  -- `hmin`/`hpred` derived from the cited verification, as in
  -- `Composition93.lean`.
  have hV : CitedVerification (2 ^ 71) :=
    citedVerification_two_pow_71_of_standard hstd
  have hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ) := by
    intro j
    have h := min_gt_of_verification hK x hxodd hxpos hstep hperiod
      hnontriv hV j
    norm_num at h ⊢
    linarith
  have hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ) := by
    intro y k hy hk hdvd hterm
    have h := pred_gt_of_verification hK x hxodd hxpos hstep hperiod
      hnontriv hV y k hy hk hdvd hterm
    norm_num at h ⊢
    linarith
  exact m_loc_ge_93_of_standardVerification hK x hxodd hxpos hstep
    hperiod hnontriv hstd hopening hupper
    (fun hm92 => K_eq_plateauK0_of_opening_upper92 hK x hxodd hxpos
      hstep hperiod hm92 (hopening92 hm92) (hupper92 hm92) hmin
      hpred)
    hTwin92

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.plateauK0_le_of_opening92
#print axioms CollatzFormal.counting_card_lt92_of_plateau_le
#print axioms CollatzFormal.level_exponent_bounds_92
#print axioms CollatzFormal.sum_recip_le_92_of_plateau
#print axioms CollatzFormal.K_eq_plateauK0_of_opening_upper92
#print axioms CollatzFormal.plateauK0_opening_upper92_numeric
#print axioms CollatzFormal.m_loc_ge_93_of_cited92
