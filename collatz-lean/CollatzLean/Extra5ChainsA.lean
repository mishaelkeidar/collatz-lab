/-
Track A, 30 December 2026 (extra session requested by מישאל):
extra5 chains batch 1 — formalizing the exclusion of `m_loc ≤ 90`
(the `hexcl90` hypothesis of `m_loc_ge_92_of_cited` in
`MlocChain.lean`) by installing exact rational certificates on the
generic bootstrap level `bootstrap_level` proved there.

What is proved here, with no `sorry` and only the standard axioms:

* For every `m_loc = 50, …, 90` (all 41 extra5 chains):
  `m{m}_false_of_opening_upper_min_pred` — an actual accelerated
  cycle with exactly `m` terminating steps per period is
  contradictory modulo exactly (i) the cited Simons–de Weger opening
  `700000000000 ≤ K`, (ii) `hmin`/`hpred` at `X0 = 2^71` (on paper:
  the cited `2^71` verification plus nontriviality; Hercher's
  Lemma 9 is formalized and wired in `Bridge.lean`), and (iii) the
  cited Simons–de Weger upper-bound formula at that `m`,
  `K < 14784/10000 * m * (log₂ 3)^m`.  Each chain iterates
  `bootstrap_level` (segment bound at every level, Farey denominator
  step with exact rational certificates checked by
  `norm_num`/`decide` and the `δ` checks
  `delta_gt_of_rat`/`delta_add_lt_of_rat`) until the resulting lower
  bound `s ≤ K` exceeds even the crude upper bound with
  `log₂ 3 < 317/200` (`logb_two_three_bounds`) in place of `log₂ 3`,
  checked exactly by `norm_num`.  86 bootstrap levels in total;
  chain lengths grow from 1 level (`m = 50..70`) to 6 levels
  (`m = 89, 90`), the last reaching the extra5 plateau denominator
  `205632218873398596256`.

* `m_le_49_false_of_opening_upper`: `m_loc ≤ 49` is contradictory
  modulo only the cited opening and the cited upper-bound formula
  (no segment bound, no `hmin`/`hpred`): the formula is at most its
  `m = 49` crude value `< 700000000000`, checked exactly.

* `hexcl90_of_cited`: the assembly matching `hexcl90` in
  `m_loc_ge_92_of_cited` verbatim — from `m_loc ≤ 90` derive
  `False`, modulo the cited opening and cited upper-bound formula
  stated conditionally at the actual `m_loc ≤ 90`, plus
  `hmin`/`hpred` at `2^71`.  The statement is not weakened: the
  conclusion and the `m_loc ≤ 90` hypothesis are exactly those of
  `hexcl90`; the cited inputs are explicit hypotheses, as they are
  for the `m_loc = 91` case in `MlocChain.lean`.

* `m_loc_ge_92_of_cited_inputs`: composing `hexcl90_of_cited` with
  `m_loc_ge_92_of_cited`, so `92 ≤ m_loc` follows modulo exactly:
  the cited Simons–de Weger opening `700000000000 ≤ K` whenever
  `m_loc ≤ 91`, the cited upper-bound formula whenever
  `m_loc ≤ 91`, and `hmin`/`hpred` at `2^71`.  No unformalized
  extra5 piece remains; what remains cited is precisely those
  inputs (opening, upper-bound formula, and on paper the `2^71`
  verification behind `hmin`/`hpred`).

Adversarial checks at the end: the trivial cycle (`K = 1`,
`m_loc = 1`) fails `hmin` and the opening, so it cannot enter any
chain above (its `m_loc = 1 ≤ 49` case is excluded only via the
opening hypothesis it does not satisfy); no chain assumes
`m_loc ≥ 92` or the upper bound before the final step of each
chain, and the opening is used only as the first level's `Klo`.
This is not a proof of the Collatz conjecture, and `m_loc ≥ 92`
remains conditional on the cited inputs above.

Certificate generation (offline, not part of the proof): candidate
Farey fractions were guessed numerically and then certified in
exact rational arithmetic against the same `log 2` / `log (3/2)`
enclosures used by `delta_gt_of_rat`/`delta_add_lt_of_rat`; Lean
rechecks every certificate (`norm_num`/`decide`), so no floating
point decides anything in the formal proof.

Imports: specific modules only, never all of Mathlib.
-/

import CollatzLean.MlocChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. Final step of a chain: lower bound vs cited upper bound -/

/-- If `s ≤ K`, the cited upper-bound formula holds at `m`, and the
exact rational check `14784/10000 * m * (317/200)^m ≤ s` passes,
then contradiction, using `log₂ 3 < 317/200`
(`logb_two_three_bounds`).  This is the closing step of every
extra5 chain below; the upper bound is used nowhere else. -/
theorem false_of_s_le_K_of_upper {K m s : ℕ} (hsK : s ≤ K)
    (hupper : (K : ℝ)
      < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m)
    (hcheck : 14784 / 10000 * (m : ℝ) * (317 / 200 : ℝ) ^ m
      ≤ (s : ℝ)) :
    False := by
  obtain ⟨hlo, hhi⟩ := logb_two_three_bounds
  have hpow : (Real.logb 2 3) ^ m ≤ (317 / 200 : ℝ) ^ m :=
    pow_le_pow_left₀ (by linarith) hhi.le m
  have hcoeff : (0 : ℝ) ≤ 14784 / 10000 * (m : ℝ) := by positivity
  have hle : 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m
      ≤ 14784 / 10000 * (m : ℝ) * (317 / 200 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_left hpow hcoeff
  have hsK' : (s : ℝ) ≤ (K : ℝ) := by exact_mod_cast hsK
  linarith

/-- `m_loc ≤ 49` excluded by opening vs upper bound alone: the cited
formula at any `m ≤ 49` is at most its crude `m = 49` value
`14784/10000 * 49 * (317/200)^49 < 700000000000` (exact `norm_num`
check), contradicting the cited opening.  No segment bound and no
`hmin`/`hpred` are used. -/
theorem m_le_49_false_of_opening_upper {K m : ℕ} (hm : m ≤ 49)
    (hopening : 700000000000 ≤ K)
    (hupper : (K : ℝ)
      < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m) :
    False := by
  obtain ⟨hlo, hhi⟩ := logb_two_three_bounds
  have hpow1 : (Real.logb 2 3) ^ m ≤ (317 / 200 : ℝ) ^ m :=
    pow_le_pow_left₀ (by linarith) hhi.le m
  have hpow2 : (317 / 200 : ℝ) ^ m ≤ (317 / 200 : ℝ) ^ 49 :=
    pow_le_pow_right₀ (by norm_num) hm
  have hm' : (m : ℝ) ≤ 49 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hprod : (m : ℝ) * (Real.logb 2 3) ^ m
      ≤ 49 * (317 / 200 : ℝ) ^ 49 :=
    mul_le_mul hm' (le_trans hpow1 hpow2)
      (pow_nonneg (by linarith) m) (by norm_num)
  have hcheck : 14784 / 10000 * 49 * (317 / 200 : ℝ) ^ 49
      < 700000000000 := by norm_num
  have hopen' : (700000000000 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hopening
  have hscale : 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m
      ≤ 14784 / 10000 * 49 * (317 / 200 : ℝ) ^ 49 := by
    have := mul_le_mul_of_nonneg_left hprod
      (show (0 : ℝ) ≤ 14784 / 10000 by norm_num)
    linarith [this]
  linarith

/-! ## 2. The 41 extra5 chains, `m_loc = 50, …, 90`

Each theorem has exactly the hypotheses of
`m91_false_of_opening_upper_min_pred` with `91` replaced by `m`:
the cited opening, `hmin`/`hpred` at `2^71`, and the cited
upper-bound formula at `m`.  Levels are listed in the docstring of
each theorem as `(h, E0, Klo → s)`. -/


/-- `m_loc = 50` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 50`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 87, 700000000000 → 30689134311843532). -/
theorem m50_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 50)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (50 : ℝ) * (Real.logb 2 3) ^ 50) :
    False := by
  have level1 : 30689134311843532 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 87)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 48641127063866963) (s := 30689134311843532)
      (pR := 38759599220314639) (qR := 24454584384601569)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 51` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 51`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 85, 700000000000 → 30689134311843532). -/
theorem m51_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 51)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (51 : ℝ) * (Real.logb 2 3) ^ 51) :
    False := by
  have level1 : 30689134311843532 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 85)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 48641127063866963) (s := 30689134311843532)
      (pR := 38759599220314639) (qR := 24454584384601569)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 52` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 52`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 83, 700000000000 → 24454584384601569). -/
theorem m52_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 52)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (52 : ℝ) * (Real.logb 2 3) ^ 52) :
    False := by
  have level1 : 24454584384601569 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 83)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 38759599220314639) (s := 24454584384601569)
      (pR := 28878071376762315) (qR := 18220034457359606)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 53` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 53`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 82, 700000000000 → 24454584384601569). -/
theorem m53_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 53)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (53 : ℝ) * (Real.logb 2 3) ^ 53) :
    False := by
  have level1 : 24454584384601569 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 82)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 38759599220314639) (s := 24454584384601569)
      (pR := 28878071376762315) (qR := 18220034457359606)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 54` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 54`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 80, 700000000000 → 24454584384601569). -/
theorem m54_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 54)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (54 : ℝ) * (Real.logb 2 3) ^ 54) :
    False := by
  have level1 : 24454584384601569 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 80)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 38759599220314639) (s := 24454584384601569)
      (pR := 28878071376762315) (qR := 18220034457359606)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 55` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 55`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 79, 700000000000 → 24454584384601569). -/
theorem m55_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 55)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (55 : ℝ) * (Real.logb 2 3) ^ 55) :
    False := by
  have level1 : 24454584384601569 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 79)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 38759599220314639) (s := 24454584384601569)
      (pR := 28878071376762315) (qR := 18220034457359606)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 56` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 56`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 77, 700000000000 → 18220034457359606). -/
theorem m56_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 56)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (56 : ℝ) * (Real.logb 2 3) ^ 56) :
    False := by
  have level1 : 18220034457359606 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 77)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 28878071376762315) (s := 18220034457359606)
      (pR := 18996543533209991) (qR := 11985484530117643)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 57` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 57`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 76, 700000000000 → 18220034457359606). -/
theorem m57_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 57)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (57 : ℝ) * (Real.logb 2 3) ^ 57) :
    False := by
  have level1 : 18220034457359606 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 76)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 28878071376762315) (s := 18220034457359606)
      (pR := 18996543533209991) (qR := 11985484530117643)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 58` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 58`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 74, 700000000000 → 18220034457359606). -/
theorem m58_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 58)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (58 : ℝ) * (Real.logb 2 3) ^ 58) :
    False := by
  have level1 : 18220034457359606 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 74)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 28878071376762315) (s := 18220034457359606)
      (pR := 18996543533209991) (qR := 11985484530117643)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 59` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 59`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(42, 73, 700000000000 → 18220034457359606). -/
theorem m59_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 59)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (59 : ℝ) * (Real.logb 2 3) ^ 59) :
    False := by
  have level1 : 18220034457359606 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 42) (E0 := 73)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 28878071376762315) (s := 18220034457359606)
      (pR := 18996543533209991) (qR := 11985484530117643)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 60` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 60`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 18220034457359606). -/
theorem m60_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 60)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (60 : ℝ) * (Real.logb 2 3) ^ 60) :
    False := by
  have level1 : 18220034457359606 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 28878071376762315) (s := 18220034457359606)
      (pR := 18996543533209991) (qR := 11985484530117643)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 61` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 61`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 18220034457359606). -/
theorem m61_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 61)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (61 : ℝ) * (Real.logb 2 3) ^ 61) :
    False := by
  have level1 : 18220034457359606 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 28878071376762315) (s := 18220034457359606)
      (pR := 18996543533209991) (qR := 11985484530117643)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 62` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 62`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 18220034457359606). -/
theorem m62_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 62)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (62 : ℝ) * (Real.logb 2 3) ^ 62) :
    False := by
  have level1 : 18220034457359606 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 28878071376762315) (s := 18220034457359606)
      (pR := 18996543533209991) (qR := 11985484530117643)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 63` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 63`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 18220034457359606). -/
theorem m63_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 63)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (63 : ℝ) * (Real.logb 2 3) ^ 63) :
    False := by
  have level1 : 18220034457359606 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 28878071376762315) (s := 18220034457359606)
      (pR := 18996543533209991) (qR := 11985484530117643)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 64` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 64`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643). -/
theorem m64_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 64)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (64 : ℝ) * (Real.logb 2 3) ^ 64) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 65` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 65`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643). -/
theorem m65_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 65)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (65 : ℝ) * (Real.logb 2 3) ^ 65) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 66` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 66`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643). -/
theorem m66_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 66)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (66 : ℝ) * (Real.logb 2 3) ^ 66) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 67` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 67`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643). -/
theorem m67_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 67)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (67 : ℝ) * (Real.logb 2 3) ^ 67) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 68` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 68`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643). -/
theorem m68_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 68)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (68 : ℝ) * (Real.logb 2 3) ^ 68) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 69` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 69`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643). -/
theorem m69_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 69)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (69 : ℝ) * (Real.logb 2 3) ^ 69) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 70` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 70`, by
1 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643). -/
theorem m70_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 70)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (70 : ℝ) * (Real.logb 2 3) ^ 70) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level1 hupper (by norm_num)

/-- `m_loc = 71` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 71`, by
2 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 4640282259296926456). -/
theorem m71_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 71)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (71 : ℝ) * (Real.logb 2 3) ^ 71) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level2 hupper (by norm_num)

/-- `m_loc = 72` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 72`, by
2 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 4640282259296926456). -/
theorem m72_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 72)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (72 : ℝ) * (Real.logb 2 3) ^ 72) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level2 hupper (by norm_num)

/-- `m_loc = 73` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 73`, by
2 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 4640282259296926456). -/
theorem m73_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 73)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (73 : ℝ) * (Real.logb 2 3) ^ 73) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level2 hupper (by norm_num)

/-- `m_loc = 74` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 74`, by
2 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 4640282259296926456). -/
theorem m74_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 74)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (74 : ℝ) * (Real.logb 2 3) ^ 74) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level2 hupper (by norm_num)

/-- `m_loc = 75` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 75`, by
2 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 4640282259296926456). -/
theorem m75_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 75)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (75 : ℝ) * (Real.logb 2 3) ^ 75) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level2 hupper (by norm_num)

/-- `m_loc = 76` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 76`, by
2 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 90, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 4640282259296926456). -/
theorem m76_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 76)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (76 : ℝ) * (Real.logb 2 3) ^ 76) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 90)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level2 hupper (by norm_num)

/-- `m_loc = 77` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 77`, by
2 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 89, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 4640282259296926456). -/
theorem m77_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 77)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (77 : ℝ) * (Real.logb 2 3) ^ 77) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 89)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level2 hupper (by norm_num)

/-- `m_loc = 78` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 78`, by
2 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 88, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 4640282259296926456). -/
theorem m78_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 78)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (78 : ℝ) * (Real.logb 2 3) ^ 78) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 88)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level2 hupper (by norm_num)

/-- `m_loc = 79` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 79`, by
2 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 87, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 4640282259296926456). -/
theorem m79_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 79)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (79 : ℝ) * (Real.logb 2 3) ^ 79) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 87)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level2 hupper (by norm_num)

/-- `m_loc = 80` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 80`, by
3 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 86, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 397560349370386783), (70, 77, 397560349370386783 → 4640282259296926456). -/
theorem m80_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 80)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (80 : ℝ) * (Real.logb 2 3) ^ 80) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 86)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 70) (E0 := 77)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level3 hupper (by norm_num)

/-- `m_loc = 81` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 81`, by
3 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 85, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 397560349370386783), (70, 76, 397560349370386783 → 4640282259296926456). -/
theorem m81_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 81)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (81 : ℝ) * (Real.logb 2 3) ^ 81) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 85)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 70) (E0 := 76)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level3 hupper (by norm_num)

/-- `m_loc = 82` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 82`, by
3 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 84, 700000000000 → 11985484530117643), (62, 90, 11985484530117643 → 397560349370386783), (70, 75, 397560349370386783 → 4640282259296926456). -/
theorem m82_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 82)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (82 : ℝ) * (Real.logb 2 3) ^ 82) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 84)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 90)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 70) (E0 := 75)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level3 hupper (by norm_num)

/-- `m_loc = 83` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 83`, by
4 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 83, 700000000000 → 11985484530117643), (62, 89, 11985484530117643 → 397560349370386783), (70, 74, 397560349370386783 → 4640282259296926456), (75, 87, 4640282259296926456 → 27444133206411171953). -/
theorem m83_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 83)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (83 : ℝ) * (Real.logb 2 3) ^ 83) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 83)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 89)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 70) (E0 := 74)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 87)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level4 hupper (by norm_num)

/-- `m_loc = 84` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 84`, by
4 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 82, 700000000000 → 11985484530117643), (62, 88, 11985484530117643 → 397560349370386783), (70, 73, 397560349370386783 → 4640282259296926456), (75, 86, 4640282259296926456 → 27444133206411171953). -/
theorem m84_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 84)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (84 : ℝ) * (Real.logb 2 3) ^ 84) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 82)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 88)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 70) (E0 := 73)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 86)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level4 hupper (by norm_num)

/-- `m_loc = 85` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 85`, by
4 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 81, 700000000000 → 11985484530117643), (62, 87, 11985484530117643 → 397560349370386783), (69, 90, 397560349370386783 → 4640282259296926456), (75, 85, 4640282259296926456 → 27444133206411171953). -/
theorem m85_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 85)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (85 : ℝ) * (Real.logb 2 3) ^ 85) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 81)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 87)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 69) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 85)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level4 hupper (by norm_num)

/-- `m_loc = 86` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 86`, by
4 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 80, 700000000000 → 11985484530117643), (62, 86, 11985484530117643 → 397560349370386783), (69, 90, 397560349370386783 → 4640282259296926456), (75, 84, 4640282259296926456 → 27444133206411171953). -/
theorem m86_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 86)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (86 : ℝ) * (Real.logb 2 3) ^ 86) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 80)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 86)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 69) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 84)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level4 hupper (by norm_num)

/-- `m_loc = 87` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 87`, by
5 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 79, 700000000000 → 11985484530117643), (62, 85, 11985484530117643 → 397560349370386783), (69, 90, 397560349370386783 → 4640282259296926456), (75, 83, 4640282259296926456 → 27444133206411171953), (79, 77, 27444133206411171953 → 77692117359936589403). -/
theorem m87_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 87)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (87 : ℝ) * (Real.logb 2 3) ^ 87) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 79)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 85)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 69) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 83)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level5 : 77692117359936589403 ≤ K := by
    refine bootstrap_level (Klo := 27444133206411171953) (h := 79) (E0 := 77)
      (pL := 79641170620168673833) (qL := 50247984153525417450) (r := 123139092617126647266) (s := 77692117359936589403)
      (pR := 43497921996957973433) (qR := 27444133206411171953)
      hK x hxodd hxpos hstep hperiod hm.symm level4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level5 hupper (by norm_num)

/-- `m_loc = 88` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 88`, by
5 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 78, 700000000000 → 11985484530117643), (62, 84, 11985484530117643 → 397560349370386783), (69, 90, 397560349370386783 → 4640282259296926456), (75, 82, 4640282259296926456 → 27444133206411171953), (79, 76, 27444133206411171953 → 77692117359936589403). -/
theorem m88_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 88)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (88 : ℝ) * (Real.logb 2 3) ^ 88) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 78)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 84)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 69) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 82)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level5 : 77692117359936589403 ≤ K := by
    refine bootstrap_level (Klo := 27444133206411171953) (h := 79) (E0 := 76)
      (pL := 79641170620168673833) (qL := 50247984153525417450) (r := 123139092617126647266) (s := 77692117359936589403)
      (pR := 43497921996957973433) (qR := 27444133206411171953)
      hK x hxodd hxpos hstep hperiod hm.symm level4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level5 hupper (by norm_num)

/-- `m_loc = 89` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 89`, by
6 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 77, 700000000000 → 11985484530117643), (62, 83, 11985484530117643 → 397560349370386783), (69, 90, 397560349370386783 → 4640282259296926456), (75, 81, 4640282259296926456 → 27444133206411171953), (79, 76, 27444133206411171953 → 77692117359936589403), (81, 85, 77692117359936589403 → 205632218873398596256). -/
theorem m89_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 89)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (89 : ℝ) * (Real.logb 2 3) ^ 89) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 77)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 83)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 69) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 81)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level5 : 77692117359936589403 ≤ K := by
    refine bootstrap_level (Klo := 27444133206411171953) (h := 79) (E0 := 76)
      (pL := 79641170620168673833) (qL := 50247984153525417450) (r := 123139092617126647266) (s := 77692117359936589403)
      (pR := 43497921996957973433) (qR := 27444133206411171953)
      hK x hxodd hxpos hstep hperiod hm.symm level4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level6 : 205632218873398596256 ≤ K := by
    refine bootstrap_level (Klo := 77692117359936589403) (h := 81) (E0 := 85)
      (pL := 202780263237295321099) (qL := 127940101513462006853) (r := 325919355854421968365) (s := 205632218873398596256)
      (pR := 123139092617126647266) (qR := 77692117359936589403)
      hK x hxodd hxpos hstep hperiod hm.symm level5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level6 hupper (by norm_num)

/-- `m_loc = 90` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m = 90`, by
6 bootstrap level(s) `(h, E0, Klo → s)`:
(41, 76, 700000000000 → 11985484530117643), (62, 82, 11985484530117643 → 397560349370386783), (69, 90, 397560349370386783 → 4640282259296926456), (75, 80, 4640282259296926456 → 27444133206411171953), (79, 75, 27444133206411171953 → 77692117359936589403), (81, 84, 77692117359936589403 → 205632218873398596256). -/
theorem m90_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 90)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * (90 : ℝ) * (Real.logb 2 3) ^ 90) :
    False := by
  have level1 : 11985484530117643 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 76)
      (pL := 9881527843552324) (qL := 6234549927241963) (r := 18996543533209991) (s := 11985484530117643)
      (pR := 9115015689657667) (qR := 5750934602875680)
      hK x hxodd hxpos hstep hperiod hm.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 11985484530117643) (h := 62) (E0 := 82)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 69) (E0 := 90)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 80)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level5 : 77692117359936589403 ≤ K := by
    refine bootstrap_level (Klo := 27444133206411171953) (h := 79) (E0 := 75)
      (pL := 79641170620168673833) (qL := 50247984153525417450) (r := 123139092617126647266) (s := 77692117359936589403)
      (pR := 43497921996957973433) (qR := 27444133206411171953)
      hK x hxodd hxpos hstep hperiod hm.symm level4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level6 : 205632218873398596256 ≤ K := by
    refine bootstrap_level (Klo := 77692117359936589403) (h := 81) (E0 := 84)
      (pL := 202780263237295321099) (qL := 127940101513462006853) (r := 325919355854421968365) (s := 205632218873398596256)
      (pR := 123139092617126647266) (qR := 77692117359936589403)
      hK x hxodd hxpos hstep hperiod hm.symm level5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact false_of_s_le_K_of_upper level6 hupper (by norm_num)

/-! ## 3. Assembly: `hexcl90` discharged modulo cited inputs -/

/-- The `hexcl90` hypothesis of `m_loc_ge_92_of_cited`, proved
modulo exactly the cited inputs, stated conditionally at the
actual `m_loc`: if `m_loc ≤ 90`, the cited opening
`700000000000 ≤ K` holds, the cited upper-bound formula holds at
that `m_loc`, and `hmin`/`hpred` hold at `2^71`, then `False`.
The conclusion and the `m_loc ≤ 90` hypothesis match `hexcl90`
verbatim; nothing is weakened.  Cases: `m_loc ≤ 49` by
`m_le_49_false_of_opening_upper`, `m_loc = 50, …, 90` by the 41
extra5 chains above. -/
theorem hexcl90_of_cited {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hopening : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        ≤ 90 → 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        ≤ 90 → (K : ℝ)
        < 14784 / 10000
          * ((filter (fun j => 2 ≤ accelExp (x j)) (range K)).card : ℝ)
          * (Real.logb 2 3)
            ^ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card)
    (hm90 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      ≤ 90) :
    False := by
  set m := (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card with hmdef
  have hopen := hopening hm90
  have hup := hupper hm90
  by_cases hm49 : m ≤ 49
  · exact m_le_49_false_of_opening_upper hm49 hopen hup
  · interval_cases m
    · exact m50_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m51_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m52_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m53_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m54_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m55_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m56_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m57_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m58_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m59_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m60_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m61_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m62_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m63_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m64_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m65_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m66_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m67_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m68_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m69_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m70_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m71_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m72_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m73_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m74_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m75_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m76_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m77_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m78_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m79_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m80_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m81_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m82_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m83_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m84_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m85_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m86_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m87_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m88_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m89_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup
    · exact m90_false_of_opening_upper_min_pred hK x hxodd hxpos hstep hperiod hmdef.symm hopen hmin hpred hup

/-- `m_loc ≥ 92` with `hexcl90` discharged: composing
`hexcl90_of_cited` with `m_loc_ge_92_of_cited`.  Remaining inputs
are exactly the cited ones: the Simons–de Weger opening
`700000000000 ≤ K` whenever `m_loc ≤ 91`, the Simons–de Weger
upper-bound formula whenever `m_loc ≤ 91`, and `hmin`/`hpred` at
`2^71` (on paper the cited `2^71` verification plus nontriviality;
Hercher's Lemma 9 is formalized and wired in `Bridge.lean`).  No
unformalized extra5 piece remains.  This is not a proof of the
Collatz conjecture. -/
theorem m_loc_ge_92_of_cited_inputs {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hopening : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        ≤ 91 → 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        ≤ 91 → (K : ℝ)
        < 14784 / 10000
          * ((filter (fun j => 2 ≤ accelExp (x j)) (range K)).card : ℝ)
          * (Real.logb 2 3)
            ^ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card) :
    92 ≤ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card := by
  refine m_loc_ge_92_of_cited hK x hxodd hxpos hstep hperiod ?_
    (fun hm91 => hopening (by omega)) hmin hpred ?_
  · intro hm90
    exact hexcl90_of_cited hK x hxodd hxpos hstep hperiod
      (fun h => hopening (by omega)) hmin hpred
      (fun h => hupper (by omega)) hm90
  · intro hm91
    have := hupper (by omega)
    rw [hm91] at this
    exact_mod_cast this

/-! ## 4. Adversarial sanity checks -/

/-- Adversarial check: the trivial cycle (`K = 1`, `m_loc = 1`, see
`trivial_cycle_m_loc`) does not satisfy the cited opening, so the
`m_loc ≤ 49` exclusion above — the only case its `m_loc` falls
into — cannot be applied to it; it also fails `hmin`
(`trivial_cycle_fails_hmin`), so no bootstrap level can start.
Sign control: every chain's closing check is
`14784/10000 * m * (317/200)^m ≤ s` with `log₂ 3 < 317/200`, i.e.
the crude bound is an overestimate of the cited formula, and
`s ≤ K` contradicts `K < formula`; reversing either inequality
would not typecheck against `false_of_s_le_K_of_upper`. -/
theorem trivial_cycle_fails_opening' :
    ¬ (700000000000 : ℕ) ≤ 1 :=
  trivial_cycle_fails_opening

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.false_of_s_le_K_of_upper
#print axioms CollatzFormal.m_le_49_false_of_opening_upper
#print axioms CollatzFormal.hexcl90_of_cited
#print axioms CollatzFormal.m_loc_ge_92_of_cited_inputs
#print axioms CollatzFormal.trivial_cycle_fails_opening'

#print axioms CollatzFormal.m50_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m51_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m52_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m53_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m54_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m55_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m56_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m57_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m58_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m59_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m60_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m61_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m62_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m63_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m64_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m65_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m66_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m67_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m68_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m69_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m70_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m71_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m72_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m73_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m74_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m75_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m76_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m77_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m78_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m79_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m80_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m81_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m82_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m83_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m84_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m85_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m86_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m87_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m88_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m89_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m90_false_of_opening_upper_min_pred
