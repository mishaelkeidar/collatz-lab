/-
Track C, 29 December 2026 (early afternoon): the tight enclosure of
`δ = log₂ 3` needed by the conditional `m_loc = 91` assembly,
proved from the atanh (log-ratio) series in exact rational
arithmetic, and the assembly with the enclosure hypotheses
discharged.

Choice of task: of the two remaining closable pieces, the tight
`δ` enclosure (this file) closes a whole hypothesis group of
`m91_final_of_cycle` (`CycleBlocks.lean`) with no cited inputs at
all, whereas formalizing the extra5 bootstrap level is a
multi-level chain that would still rest on the cited
Theorem 14 / Lemma 9 segment bound.  So this session does (a).

What is proved here, from scratch on top of `CycleBlocks.lean`
and Mathlib's atanh partial-sum bounds
(`Real.sum_range_le_log_div`, `Real.log_div_le_sum_range_add`:
for `0 ≤ x < 1`,
`∑ i < n, x^(2i+1)/(2i+1) ≤ (1/2) log ((1+x)/(1-x))
  ≤ ∑ i < n, x^(2i+1)/(2i+1) + x^(2n+1)/(1-x^2)`,
a rigorous remainder bound, not a truncation heuristic):

1. `log_two_series_bounds`: with `x = 1/3` (so `(1+x)/(1-x) = 2`)
   and `n = 48`,
   `2 * S ≤ log 2 ≤ 2 * S + 2 * (1/3)^97 / (1 - (1/3)^2)`,
   where `S = ∑ i < 48, (1/3)^(2i+1)/(2i+1)`.  The enclosure
   width is `(9/4) * 3^(-97) ≈ 1.18e-46`.

2. `log_three_half_series_bounds`: with `x = 1/5` (ratio `3/2`)
   and `n = 33`, the analogous enclosure of `log (3/2)` of width
   `≈ 3.07e-47`.

3. The two exact rational key inequalities
   (`key_left`, `key_right`), checked by `norm_num` on the
   explicit partial sums (numerators/denominators of size
   `~10^46` and `~10^23`, cross-multiplied against the Farey
   certificate constants `~10^22`; no `decide` on huge terms):
   `(pL/qL - 1) * (upper bound for log 2) < lower bound for log (3/2)`
   and
   `upper bound for log (3/2)
      < (pR/qR - 1 - 19/10^44) * (lower bound for log 2)`,
   where `pL/qL = 12261796429850908150604 / 7736332199829210068325`
   and `pR/qR = 325919355854421968365 / 205632218873398596256`
   are the determinant-1 neighbours of the extra6 Farey
   certificate.  (Numerically, `δ - pL/qL ≈ 4.131e-45` — the
   tight side, much tighter than the `~6.24e-43` right gap —
   and `pR/qR - δ - 19/10^44 ≈ 4.345e-43`; the key inequalities
   above hold with margins `≈ 2.80e-45` and `≈ 3.01e-43` in
   natural-log units.  These decimal values are orientation only;
   the proof is the exact rational check.)

4. `delta_left` and `delta_right`: exactly the hypotheses `hL`
   and `hR` of `m91_final_of_cycle`, now theorems:
   `pL/qL < Real.logb 2 3` and
   `Real.logb 2 3 + 19/10^44 < pR/qR`,
   via `log 3 = log 2 + log (3/2)` and positivity of `log 2`.

5. `m91_final_of_cycle_of_plateau_upper`: an actual accelerated
   cycle with `m_loc = 91` is contradictory modulo exactly two
   remaining explicit hypotheses: the extra5 plateau
   `plateauK0 ≤ K` (itself modulo the cited Simons–de Weger
   opening `K > 7e11`, the `2^71` verification, Theorem 14 /
   Lemma 9, and the exclusion of `m_loc ≤ 90`) and the cited
   Simons–de Weger upper-bound formula
   `K < 14784/10000 * 91 * (log₂ 3)^91`.  The tight `δ`
   enclosure is no longer a hypothesis.  Hercher's Theorem 21
   is not used.  This is still not a formal `m_loc ≥ 92`
   end-to-end, and not a proof of the Collatz conjecture.

Imports: specific Mathlib modules only, never all of Mathlib.
-/

import CollatzLean.CycleBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. Series enclosures of `log 2` and `log (3/2)` -/

/-- Enclosure of `log 2` from the atanh series at `x = 1/3`,
`n = 48` terms, with Mathlib's rigorous remainder bound.
Width `(9/4) * 3^(-97) ≈ 1.18e-46`. -/
theorem log_two_series_bounds :
    2 * (∑ i ∈ range 48, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      ≤ Real.log 2
    ∧ Real.log 2
      ≤ 2 * (∑ i ∈ range 48, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
        + 2 * (1 / 3 : ℝ) ^ 97 / (1 - (1 / 3 : ℝ) ^ 2) := by
  have hratio : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  have h1 := Real.sum_range_le_log_div (x := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) 48
  have h2 := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) 48
  rw [hratio] at h1 h2
  simp only [show 2 * 48 + 1 = 97 from rfl] at h2
  constructor <;> linarith

/-- Enclosure of `log (3/2)` from the atanh series at `x = 1/5`,
`n = 33` terms, with Mathlib's rigorous remainder bound.
Width `≈ 3.07e-47`. -/
theorem log_three_half_series_bounds :
    2 * (∑ i ∈ range 33, (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
      ≤ Real.log (3 / 2)
    ∧ Real.log (3 / 2)
      ≤ 2 * (∑ i ∈ range 33, (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
        + 2 * (1 / 5 : ℝ) ^ 67 / (1 - (1 / 5 : ℝ) ^ 2) := by
  have hratio : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
  have h1 := Real.sum_range_le_log_div (x := (1 / 5 : ℝ))
    (by norm_num) (by norm_num) 33
  have h2 := Real.log_div_le_sum_range_add (x := (1 / 5 : ℝ))
    (by norm_num) (by norm_num) 33
  rw [hratio] at h1 h2
  simp only [show 2 * 33 + 1 = 67 from rfl] at h2
  constructor <;> linarith

/-! ## 2. The exact rational key inequalities

Both are pure rational inequalities in the explicit partial sums;
`norm_num` expands the sums and cross-multiplies exactly.
The left one is the tight side: `δ - pL/qL ≈ 4.131e-45`. -/

/-- Left key inequality: `(pL/qL - 1) * (log 2 upper bound)`
is below the `log (3/2)` lower bound.  Exact rational check;
margin `≈ 2.80e-45`. -/
theorem key_left :
    (12261796429850908150604 / 7736332199829210068325 - 1 : ℝ)
        * (2 * (∑ i ∈ range 48, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
          + 2 * (1 / 3 : ℝ) ^ 97 / (1 - (1 / 3 : ℝ) ^ 2))
      < 2 * (∑ i ∈ range 33, (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
  norm_num [Finset.sum_range_succ]

/-- Right key inequality: the `log (3/2)` upper bound is below
`(pR/qR - 1 - 19/10^44) * (log 2 lower bound)`.  Exact rational
check; margin `≈ 3.01e-43`. -/
theorem key_right :
    2 * (∑ i ∈ range 33, (1 / 5 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
        + 2 * (1 / 5 : ℝ) ^ 67 / (1 - (1 / 5 : ℝ) ^ 2)
      < (325919355854421968365 / 205632218873398596256
          - 1 - 19 / 10 ^ 44 : ℝ)
        * (2 * (∑ i ∈ range 48,
            (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1))) := by
  norm_num [Finset.sum_range_succ]

/-! ## 3. The tight `δ` enclosure -/

/-- `log 3 = log 2 + log (3/2)`. -/
theorem log_three_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
  have h := Real.log_div (show (3 : ℝ) ≠ 0 by norm_num)
    (show (2 : ℝ) ≠ 0 by norm_num)
  linarith

/-- Left enclosure: `pL/qL < log₂ 3`.  This is hypothesis `hL`
of `m91_final_of_cycle`, now proved. -/
theorem delta_left :
    (12261796429850908150604 : ℝ) / 7736332199829210068325
      < Real.logb 2 3 := by
  obtain ⟨hlo2, hhi2⟩ := log_two_series_bounds
  obtain ⟨hlo32, -⟩ := log_three_half_series_bounds
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : (0 : ℝ)
      ≤ 12261796429850908150604 / 7736332199829210068325 - 1 := by
    norm_num
  have hmul : (12261796429850908150604 / 7736332199829210068325 - 1 : ℝ)
        * Real.log 2
      ≤ (12261796429850908150604 / 7736332199829210068325 - 1 : ℝ)
        * (2 * (∑ i ∈ range 48, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1))
          + 2 * (1 / 3 : ℝ) ^ 97 / (1 - (1 / 3 : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hhi2 hcoeff
  have hlt : (12261796429850908150604 / 7736332199829210068325 - 1 : ℝ)
        * Real.log 2
      < Real.log (3 / 2) :=
    lt_of_le_of_lt hmul (lt_of_lt_of_le key_left hlo32)
  rw [Real.logb, lt_div_iff₀ hlog2pos]
  have hexpand : (12261796429850908150604 / 7736332199829210068325 : ℝ)
        * Real.log 2
      = (12261796429850908150604 / 7736332199829210068325 - 1 : ℝ)
          * Real.log 2 + Real.log 2 := by ring
  linarith [hlt, log_three_eq]

/-- Right enclosure: `log₂ 3 + 19/10^44 < pR/qR`.  This is
hypothesis `hR` of `m91_final_of_cycle`, now proved. -/
theorem delta_right :
    Real.logb 2 3 + 19 / 10 ^ 44
      < (325919355854421968365 : ℝ) / 205632218873398596256 := by
  obtain ⟨hlo2, -⟩ := log_two_series_bounds
  obtain ⟨-, hhi32⟩ := log_three_half_series_bounds
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : (0 : ℝ)
      ≤ 325919355854421968365 / 205632218873398596256
        - 1 - 19 / 10 ^ 44 := by
    norm_num
  have hmul : (325919355854421968365 / 205632218873398596256
        - 1 - 19 / 10 ^ 44 : ℝ)
        * (2 * (∑ i ∈ range 48, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1)))
      ≤ (325919355854421968365 / 205632218873398596256
        - 1 - 19 / 10 ^ 44 : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlo2 hcoeff
  have hlt : Real.log (3 / 2)
      < (325919355854421968365 / 205632218873398596256
        - 1 - 19 / 10 ^ 44 : ℝ) * Real.log 2 :=
    lt_of_le_of_lt hhi32 (lt_of_lt_of_le key_right hmul)
  suffices h : Real.logb 2 3
      < 325919355854421968365 / 205632218873398596256 - 19 / 10 ^ 44 by
    linarith
  rw [Real.logb, div_lt_iff₀ hlog2pos]
  have hexpand : (325919355854421968365 / 205632218873398596256
        - 19 / 10 ^ 44 : ℝ) * Real.log 2
      = (325919355854421968365 / 205632218873398596256
          - 1 - 19 / 10 ^ 44 : ℝ) * Real.log 2 + Real.log 2 := by ring
  linarith [hlt, log_three_eq]

/-- The tight enclosure as a pair, in the exact form consumed by
`m91_final_of_cycle`. -/
theorem delta_enclosure :
    (12261796429850908150604 : ℝ) / 7736332199829210068325
        < Real.logb 2 3
      ∧ Real.logb 2 3 + 19 / 10 ^ 44
        < (325919355854421968365 : ℝ) / 205632218873398596256 :=
  ⟨delta_left, delta_right⟩

/-! ## 4. Assembly with the enclosure discharged -/

/-- Final assembly, enclosure discharged: an actual accelerated
cycle (`x` odd positive, `x (i+1) = accel (x i)`, period `K ≥ 1`)
with exactly `91` terminating steps per period (`m_loc = 91`) is
contradictory modulo exactly the two remaining explicit
hypotheses: the extra5 plateau `plateauK0 ≤ K` and the cited
Simons–de Weger upper-bound formula at `m_loc = 91`.  The tight
`δ` enclosure is proved above (`delta_left`, `delta_right`) and
is no longer assumed. -/
theorem m91_final_of_cycle_of_plateau_upper {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm91 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 91)
    (hK0 : plateauK0 ≤ K)
    (hupper : (K : ℝ)
      < 14784 / 10000 * 91 * (Real.logb 2 3) ^ 91) :
    False :=
  m91_final_of_cycle hK x hxodd hxpos hstep hperiod hm91 hK0
    delta_left delta_right hupper

/-- Contrapositive form: under the same two remaining explicit
hypotheses (extra5 plateau for this `K`, cited Simons–de Weger
upper bound), an actual accelerated cycle does not have
`m_loc = 91`.  Note the plateau hypothesis was itself derived
in extra5 under the assumption `m_loc = 91` modulo cited inputs,
so this is not yet an unconditional `m_loc ≠ 91`. -/
theorem m_loc_ne_91_of_plateau_upper {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hK0 : plateauK0 ≤ K)
    (hupper : (K : ℝ)
      < 14784 / 10000 * 91 * (Real.logb 2 3) ^ 91) :
    (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card ≠ 91 :=
  fun hm91 => m91_final_of_cycle_of_plateau_upper hK x hxodd hxpos
    hstep hperiod hm91 hK0 hupper

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.log_two_series_bounds
#print axioms CollatzFormal.log_three_half_series_bounds
#print axioms CollatzFormal.key_left
#print axioms CollatzFormal.key_right
#print axioms CollatzFormal.delta_left
#print axioms CollatzFormal.delta_right
#print axioms CollatzFormal.delta_enclosure
#print axioms CollatzFormal.m91_final_of_cycle_of_plateau_upper
#print axioms CollatzFormal.m_loc_ne_91_of_plateau_upper
