/-
Track B, extra session 30 December 2026 (requested by מישאל):
shared certificate infrastructure for the 41 extra5 bootstrap
chains (`m_loc = 50..90`), plus the chains themselves as data
instances, closing `hexcl90` modulo the cited inputs.

Context: `MlocChain.lean` formalized the generic extra5 level step
(`bootstrap_level`) and the six levels at `m_loc = 91`, leaving the
exclusion of `m_loc ≤ 90` as the explicit hypothesis `hexcl90` of
`m_loc_ge_92_of_cited`.  On paper (extra5 Part II) that exclusion is
41 bootstrap chains `m_loc = 50..90` at `X0 = 2^71`, plus
opening-vs-upper-bound for `m_loc ≤ 49`.  Writing those as 41
ad-hoc proofs would repeat the same six numeric checks per level;
instead this file defines ONE certificate format and proves its
soundness once:

* `LevelCert` — one bootstrap level's data
  `(h, E0, pL, qL, r, s, pR, qR)`: remove `h` huge blocks, exponent
  bound `E0`, and the Farey neighbours `pL/qL < log₂ 3`,
  `log₂ 3 + Err < pR/qR` of the candidate `r/s`, where
  `Err = (((97*(m-h)+73)/54)/2^71 + 3/2^(E0-1)) / (3*Klo*69/100)`
  is exactly the error term of `bootstrap_level`.
* `LevelCert.check m Klo c : Bool` — every load-bearing numeric
  hypothesis of one level, cross-multiplied to natural-number
  inequalities (no rationals, no reals, no floating point):
  `1 ≤ h ≤ m`, `1 ≤ E0`, `0 < Klo < s`, `qL ≤ pL`,
  `(E0+1)*m*317^(h-1) ≤ 200^(h-1)*Klo` (the exponent bound),
  the two Farey determinants, `Nat.Coprime r s`,
  `(pL-qL)*L2HI < L32LO*qL` (i.e. `pL/qL < log₂ 3` via the
  `10⁻⁴⁶` enclosures of `MlocChain.lean`), and
  `ErrNum*(qR*L2LO) < ((pR-qR)*L2LO - L32HI*qR)*ErrDen`
  (i.e. `log₂ 3 + Err < pR/qR` via the same enclosures; the
  truncated subtraction makes the single inequality also force
  `(pR-qR)*L2LO > L32HI*qR`).
* `level_le_of_check` — soundness: a checked certificate, an actual
  accelerated cycle with `m` blocks, `Klo ≤ K`, and the segment
  bound's external inputs `hmin`/`hpred` at `2^71` give `s ≤ K`,
  by one application of `bootstrap_level`.
* `chainCheck`/`chainFinal`/`chainFinal_le_of_check` — a list of
  certificates chained by `Klo ↦ s`, sound by induction.
* `upperCheck m s` — the exact natural inequality
  `14784*m*P^m ≤ 10000*s*Q^m` for `P/Q = 1584962500721156182/10^18
  > log₂ 3` (proved once from the enclosures), i.e.
  `(14784/10000)*m*(log₂ 3)^m ≤ s`; soundness is
  `upper_le_of_check`.
* `false_of_chain` — one `m_loc` excluded from a checked chain
  plus the cited opening `700000000000 ≤ K`, `hmin`/`hpred`, and
  the cited Simons–de Weger upper-bound formula at that `m_loc`.
  Each concrete `m_loc` below is then a data list and a single
  `decide` (kernel reduction of the Bool checkers; no
  `native_decide`, so no extra axioms).
* `false_of_le_49` — `m_loc ≤ 49` from opening vs upper bound
  alone (monotonicity of `m*(log₂ 3)^m`, exact check at 49).
* `excl_le_90` — assembly: `m_loc ≤ 90` is contradictory modulo
  exactly the cited opening, the cited upper-bound formula at
  `m_loc`, and `hmin`/`hpred` at `2^71` (on paper: the cited
  `2^71` verification plus nontriviality, cf.
  `PredVerification.lean`).  This is the `hexcl90` content of
  `m_loc_ge_92_of_cited`, with its own cited inputs explicit.

Certificates were regenerated against the Lean level bound (which
is slightly cruder than extra5's: geometric negligible term
`3/2^(E0-1)`, segment term kept when `m = h`, `ln 2 ≥ 69/100`)
and every inequality above re-checked in exact rational arithmetic
by `~/workspace/collatz/trackB_extra5chains_2026-12-30.py`
(mpmath only guesses the Farey candidate, as in extra5; all
assertions are exact).  This is not a proof of the Collatz
conjecture, and `m_loc ≥ 92` remains conditional on the cited
inputs.  No novelty claim.

Imports: specific modules only, never all of Mathlib.
-/

import CollatzLean.MlocChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CollatzFormal

open Finset

namespace Extra5B

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. The certificate format and its Bool checker -/

/-- One extra5 bootstrap level's certificate data: remove `h` huge
blocks ending at a maximal-`k` block, exponent bound `E0`, and
Farey neighbours `pL/qL`, `pR/qR` of the candidate fraction `r/s`
around `log₂ 3` at the level's error scale.  The incoming lower
bound `Klo` and the block count `m` are parameters of the checker,
not fields, so certificates chain by `Klo ↦ s`. -/
structure LevelCert where
  h : ℕ
  E0 : ℕ
  pL : ℕ
  qL : ℕ
  r : ℕ
  s : ℕ
  pR : ℕ
  qR : ℕ

/-- The Bool checker for one level.  Every conjunct is a
natural-number inequality; the last two are the Farey-side
`δ` checks cross-multiplied against the `10⁻⁴⁶` enclosures
`L2LO ≤ 10^46 * ln 2 ≤ L2HI`,
`L32LO ≤ 10^46 * ln (3/2) ≤ L32HI` of `MlocChain.lean`
(`log_two_rat_bounds`, `log_three_half_rat_bounds`), with
`Err = ErrNum/ErrDen` the error term of `bootstrap_level`:
`ErrNum = 100*((97*(m-h)+73)*2^(E0-1) + 162*2^71)`,
`ErrDen = 207*Klo*54*2^71*2^(E0-1)`. -/
def LevelCert.check (m Klo : ℕ) (c : LevelCert) : Bool :=
  decide (1 ≤ c.h) && decide (c.h ≤ m) && decide (1 ≤ c.E0)
    && decide (0 < Klo) && decide (Klo < c.s)
    && decide (c.qL ≤ c.pL)
    && decide ((c.E0 + 1) * m * 317 ^ (c.h - 1)
        ≤ 200 ^ (c.h - 1) * Klo)
    && decide (c.r * c.qL = c.pL * c.s + 1)
    && decide (c.pR * c.s = c.r * c.qR + 1)
    && decide (Nat.Coprime c.r c.s)
    && decide ((c.pL - c.qL)
        * 6931471805599453094172321214581765680755001346
        < 4054651081081643819780131154643491365719904233 * c.qL)
    && decide ((100 * ((97 * (m - c.h) + 73) * 2 ^ (c.E0 - 1)
            + 162 * 2 ^ 71))
          * (c.qR
            * 6931471805599453094172321214581765680755001341)
        < ((c.pR - c.qR)
            * 6931471805599453094172321214581765680755001341
            - 4054651081081643819780131154643491365719904236 * c.qR)
          * (207 * Klo * 54 * 2 ^ 71 * 2 ^ (c.E0 - 1)))

/-- A chain of certificates: each level's `s` is the next level's
`Klo`. -/
def chainCheck (m Klo : ℕ) : List LevelCert → Bool
  | [] => true
  | c :: cs => c.check m Klo && chainCheck m c.s cs

/-- The final lower bound a chain reaches (`Klo` for the empty
chain). -/
def chainFinal (Klo : ℕ) : List LevelCert → ℕ
  | [] => Klo
  | c :: cs => chainFinal c.s cs

/-- Exact check that the cited upper bound at `m` is at most `s`:
`14784*m*P^m ≤ 10000*s*Q^m` for the rational
`P/Q = 1584962500721156182/10^18 > log₂ 3` (`delta_lt_PQ`). -/
def upperCheck (m s : ℕ) : Bool :=
  decide (14784 * m * 1584962500721156182 ^ m
    ≤ 10000 * s * (10 ^ 18) ^ m)

/-! ## 2. Soundness of one level -/

/-- Soundness of the level checker: a checked certificate turns a
lower bound `Klo ≤ K` for an actual accelerated cycle with `m`
blocks into `c.s ≤ K`, modulo exactly `hmin`/`hpred` at `2^71`
(the segment bound's external inputs).  One application of
`bootstrap_level`; the numeric hypotheses are recovered from the
Bool check by casting the natural inequalities to `ℝ`. -/
theorem level_le_of_check {K m Klo : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : m = (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card)
    (hKlo : Klo ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    {c : LevelCert} (hcheck : c.check m Klo = true) :
    c.s ≤ K := by
  simp only [LevelCert.check, Bool.and_eq_true, decide_eq_true_eq]
    at hcheck
  -- (`&&` associates left, so the conjunction is left-nested.)
  have hh1 := hcheck.1.1.1.1.1.1.1.1.1.1.1
  have hhm := hcheck.1.1.1.1.1.1.1.1.1.1.2
  have hE01 := hcheck.1.1.1.1.1.1.1.1.1.2
  have hKlo_pos := hcheck.1.1.1.1.1.1.1.1.2
  have hKlo_lt_s := hcheck.1.1.1.1.1.1.1.2
  have hqLpL := hcheck.1.1.1.1.1.1.2
  have hExpNat := hcheck.1.1.1.1.1.2
  have hdetL := hcheck.1.1.1.1.2
  have hdetR := hcheck.1.1.1.2
  have hcop := hcheck.1.1.2
  have hLNat := hcheck.1.2
  have hRNat := hcheck.2
  have hm_pos : 0 < m := by omega
  have hs_pos : 0 < c.s := by omega
  have hqL_pos : 0 < c.qL := by
    by_contra hcon
    push Not at hcon
    interval_cases h : c.qL
    simp at hdetL
  have hqR_pos : 0 < c.qR := by
    by_contra hcon
    push Not at hcon
    interval_cases h : c.qR
    simp at hdetR
    omega
  have hpRqR : c.qR ≤ c.pR := by
    by_contra hcon
    push Not at hcon
    have hsub : c.pR - c.qR = 0 := by omega
    rw [hsub] at hRNat
    simp at hRNat
  -- Exponent bound, cast to `ℝ`.
  have hE0bound : (c.E0 : ℝ) + 1
      ≤ (200 / 317 : ℝ) ^ (c.h - 1) * ((Klo : ℝ) / m) := by
    have hnatR : ((c.E0 : ℝ) + 1) * m * 317 ^ (c.h - 1)
        ≤ 200 ^ (c.h - 1) * Klo := by
      have hcast : (((c.E0 + 1) * m * 317 ^ (c.h - 1) : ℕ) : ℝ)
          ≤ ((200 ^ (c.h - 1) * Klo : ℕ) : ℝ) := by
        exact_mod_cast hExpNat
      push_cast at hcast
      linarith [hcast]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have h317 : (0 : ℝ) < (317 : ℝ) ^ (c.h - 1) := by positivity
    have hmRne : (m : ℝ) ≠ 0 := ne_of_gt hmR
    have h317ne : ((317 : ℝ) ^ (c.h - 1)) ≠ 0 := ne_of_gt h317
    have hgoal_eq : (200 / 317 : ℝ) ^ (c.h - 1) * ((Klo : ℝ) / m)
        = (200 ^ (c.h - 1) * Klo) / (317 ^ (c.h - 1) * m) := by
      rw [div_pow]
      field_simp
    rw [hgoal_eq, le_div_iff₀ (by positivity)]
    calc ((c.E0 : ℝ) + 1) * (317 ^ (c.h - 1) * m)
        = ((c.E0 : ℝ) + 1) * m * 317 ^ (c.h - 1) := by ring
      _ ≤ 200 ^ (c.h - 1) * Klo := hnatR
  -- Left Farey check: `pL/qL < log₂ 3`.
  have hL : (c.pL : ℝ) / c.qL < Real.logb 2 3 := by
    refine delta_gt_of_rat ?_ ?_
    · rw [one_le_div (by exact_mod_cast hqL_pos)]
      exact_mod_cast hqLpL
    · have hnatR : ((c.pL - c.qL : ℕ) : ℝ)
          * 6931471805599453094172321214581765680755001346
          < 4054651081081643819780131154643491365719904233 * c.qL := by
        exact_mod_cast hLNat
      rw [Nat.cast_sub hqLpL] at hnatR
      have hqLR : (0 : ℝ) < c.qL := by exact_mod_cast hqL_pos
      rw [show (c.pL : ℝ) / c.qL - 1 = (c.pL - c.qL) / c.qL by
        field_simp]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [hnatR, hqLR]
  -- Right Farey check: `log₂ 3 + Err < pR/qR`.
  have hR : Real.logb 2 3
        + (((97 * ((m - c.h : ℕ) : ℝ) + 73) / 54) / (2 : ℝ) ^ 71
            + 3 / (2 : ℝ) ^ (c.E0 - 1))
          / (3 * Klo * (69 / 100))
      < (c.pR : ℝ) / c.qR := by
    -- The error term as an explicit rational `ErrNum / ErrDen`.
    have hErr : (((97 * ((m - c.h : ℕ) : ℝ) + 73) / 54)
          / (2 : ℝ) ^ 71 + 3 / (2 : ℝ) ^ (c.E0 - 1))
        / (3 * Klo * (69 / 100))
        = (100 * ((97 * (m - c.h) + 73) * 2 ^ (c.E0 - 1)
              + 162 * 2 ^ 71) : ℕ)
          / (207 * Klo * 54 * 2 ^ 71 * 2 ^ (c.E0 - 1) : ℕ) := by
      have hKloR : (Klo : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp hKlo_pos)
      have hpow : ((2 : ℝ) ^ (c.E0 - 1)) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    -- Positivity of the truncated difference in the check.
    have hDpos : 0 < (c.pR - c.qR)
        * 6931471805599453094172321214581765680755001341
        - 4054651081081643819780131154643491365719904236 * c.qR := by
      rcases Nat.eq_zero_or_pos ((c.pR - c.qR)
          * 6931471805599453094172321214581765680755001341
          - 4054651081081643819780131154643491365719904236 * c.qR)
        with h0 | hpos
      · rw [h0] at hRNat
        simp at hRNat
      · exact hpos
    have hDlt : 4054651081081643819780131154643491365719904236 * c.qR
        < (c.pR - c.qR)
          * 6931471805599453094172321214581765680755001341 :=
      Nat.sub_pos_iff_lt.mp hDpos
    -- `Err < Dnum / (qR * L2LO)` from the natural check.
    have hErrlt : (100 * ((97 * (m - c.h) + 73) * 2 ^ (c.E0 - 1)
            + 162 * 2 ^ 71) : ℕ)
          / (207 * Klo * 54 * 2 ^ 71 * 2 ^ (c.E0 - 1) : ℕ)
        < (((c.pR - c.qR)
              * 6931471805599453094172321214581765680755001341
              - 4054651081081643819780131154643491365719904236
                * c.qR : ℕ) : ℝ)
          / (c.qR
            * 6931471805599453094172321214581765680755001341) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast hRNat
    -- Rewrite the right side as `(pR/qR - 1) - L32HI/L2LO`.
    have hD : ((((c.pR - c.qR)
              * 6931471805599453094172321214581765680755001341
              - 4054651081081643819780131154643491365719904236
                * c.qR : ℕ) : ℝ)
          / (c.qR
            * 6931471805599453094172321214581765680755001341))
        = (c.pR : ℝ) / c.qR - 1
          - 4054651081081643819780131154643491365719904236
            / 6931471805599453094172321214581765680755001341 := by
      have hqRR : (c.qR : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp hqR_pos)
      have hsubR : ((c.pR - c.qR : ℕ) : ℝ) = (c.pR : ℝ) - c.qR := by
        rw [Nat.cast_sub hpRqR]
      rw [Nat.cast_sub hDlt.le]
      push_cast
      rw [hsubR]
      field_simp
    rw [hD, ← hErr] at hErrlt
    -- Conclude via the enclosure lemma `delta_add_lt_of_rat`.
    refine delta_add_lt_of_rat (b := (c.pR : ℝ) / c.qR) ?_
    have hL2lo : (0 : ℝ)
        < 6931471805599453094172321214581765680755001341 / 10 ^ 46 := by
      positivity
    have hmul := mul_lt_mul_of_pos_right hErrlt hL2lo
    have heq1 : (4054651081081643819780131154643491365719904236
          / 6931471805599453094172321214581765680755001341)
        * (6931471805599453094172321214581765680755001341 / 10 ^ 46)
        = 4054651081081643819780131154643491365719904236
          / 10 ^ 46 := by
      norm_num
    have hexpand : ((c.pR : ℝ) / c.qR - 1
          - 4054651081081643819780131154643491365719904236
            / 6931471805599453094172321214581765680755001341)
        * (6931471805599453094172321214581765680755001341 / 10 ^ 46)
        = ((c.pR : ℝ) / c.qR - 1
            - (((97 * ((m - c.h : ℕ) : ℝ) + 73) / 54) / (2 : ℝ) ^ 71
                + 3 / (2 : ℝ) ^ (c.E0 - 1))
              / (3 * Klo * (69 / 100)))
          * (6931471805599453094172321214581765680755001341
            / 10 ^ 46)
          - ((4054651081081643819780131154643491365719904236
              / 6931471805599453094172321214581765680755001341)
            * (6931471805599453094172321214581765680755001341
              / 10 ^ 46))
          + (((97 * ((m - c.h : ℕ) : ℝ) + 73) / 54) / (2 : ℝ) ^ 71
                + 3 / (2 : ℝ) ^ (c.E0 - 1))
              / (3 * Klo * (69 / 100))
            * (6931471805599453094172321214581765680755001341
              / 10 ^ 46) := by
      ring
    rw [hexpand] at hmul
    have hErrpos : (0 : ℝ) ≤ (((97 * ((m - c.h : ℕ) : ℝ) + 73) / 54)
          / (2 : ℝ) ^ 71 + 3 / (2 : ℝ) ^ (c.E0 - 1))
        / (3 * Klo * (69 / 100)) := by
      have hKloR : (0 : ℝ) < Klo := by exact_mod_cast hKlo_pos
      positivity
    have hterm : (0 : ℝ) ≤ (((97 * ((m - c.h : ℕ) : ℝ) + 73) / 54)
          / (2 : ℝ) ^ 71 + 3 / (2 : ℝ) ^ (c.E0 - 1))
        / (3 * Klo * (69 / 100))
        * (6931471805599453094172321214581765680755001341
          / 10 ^ 46) :=
      mul_nonneg hErrpos hL2lo.le
    linarith [hmul, heq1, hterm]
  exact bootstrap_level hK x hxodd hxpos hstep hperiod hm hKlo
    hKlo_pos hh1 hhm hE01 hE0bound (by positivity) hmin hpred
    hdetL hdetR hcop hL hR

/-- Soundness of a whole chain, by induction on the certificate
list. -/
theorem chainFinal_le_of_check {K m : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : m = (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) :
    ∀ (cs : List LevelCert) (Klo : ℕ), Klo ≤ K →
      chainCheck m Klo cs = true → chainFinal Klo cs ≤ K := by
  intro cs
  induction cs with
  | nil =>
    intro Klo hKlo _
    exact hKlo
  | cons c cs ih =>
    intro Klo hKlo hcheck
    simp only [chainCheck, Bool.and_eq_true] at hcheck
    have hs : c.s ≤ K :=
      level_le_of_check hK x hxodd hxpos hstep hperiod hm hKlo
        hmin hpred hcheck.1
    exact ih c.s hs hcheck.2

/-! ## 3. The upper-bound check -/

/-- `log₂ 3 < 1584962500721156182/10^18`, from the `10⁻⁴⁶`
enclosures via `delta_add_lt_of_rat` at `E = 0` (exact rational
check by `norm_num`). -/
theorem delta_lt_PQ :
    Real.logb 2 3 < 1584962500721156182 / 10 ^ 18 := by
  have h := delta_add_lt_of_rat
    (b := (1584962500721156182 : ℝ) / 10 ^ 18) (E := 0) (by norm_num)
  simpa using h

/-- `1 ≤ log₂ 3`. -/
theorem one_le_delta : (1 : ℝ) ≤ Real.logb 2 3 := by
  have h : (2 : ℝ) ^ (1 : ℝ) ≤ 3 → (1 : ℝ) ≤ Real.logb 2 3 :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3)).mpr
  exact h (by norm_num)

/-- Soundness of `upperCheck`: the cited upper-bound expression at
`m` is at most `s`. -/
theorem upper_le_of_check {m s : ℕ} (hcheck : upperCheck m s = true) :
    14784 / 10000 * m * (Real.logb 2 3) ^ m ≤ s := by
  simp only [upperCheck, decide_eq_true_eq] at hcheck
  have hnatR : (14784 : ℝ) * m * 1584962500721156182 ^ m
      ≤ 10000 * s * (1000000000000000000 : ℝ) ^ m := by
    have hcast : ((14784 * m * 1584962500721156182 ^ m : ℕ) : ℝ)
        ≤ ((10000 * s * (10 ^ 18) ^ m : ℕ) : ℝ) := by
      exact_mod_cast hcheck
    push_cast at hcast
    linarith [hcast]
  have hpow : (Real.logb 2 3) ^ m
      ≤ (1584962500721156182 / 10 ^ 18 : ℝ) ^ m :=
    pow_le_pow_left₀ (by linarith [one_le_delta]) delta_lt_PQ.le m
  have hcoeff : (0 : ℝ) ≤ 14784 / 10000 * m := by positivity
  calc 14784 / 10000 * m * (Real.logb 2 3) ^ m
      ≤ 14784 / 10000 * m
          * (1584962500721156182 / 10 ^ 18 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hpow hcoeff
    _ = (14784 * m * 1584962500721156182 ^ m)
          / (10000 * (10 ^ 18 : ℝ) ^ m) := by
        rw [div_pow]
        field_simp
    _ ≤ s := by
        rw [div_le_iff₀ (by positivity)]
        calc (14784 : ℝ) * m * 1584962500721156182 ^ m
            ≤ 10000 * s * (1000000000000000000 : ℝ) ^ m := hnatR
          _ = s * (10000 * (10 ^ 18 : ℝ) ^ m) := by ring

/-! ## 4. Excluding one `m_loc`, and `m_loc ≤ 49` -/

/-- One `m_loc = m` excluded: a checked chain from the cited
opening `700000000000 ≤ K` whose final bound passes `upperCheck`,
plus `hmin`/`hpred` and the cited upper-bound formula at `m`,
contradict an actual accelerated cycle with `m` blocks. -/
theorem false_of_chain {K m : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * m * (Real.logb 2 3) ^ m)
    {cs : List LevelCert}
    (hchain : chainCheck m 700000000000 cs = true)
    (hupperCheck : upperCheck m (chainFinal 700000000000 cs)
      = true) :
    False := by
  have hfinal : chainFinal 700000000000 cs ≤ K :=
    chainFinal_le_of_check hK x hxodd hxpos hstep hperiod hm.symm
      hmin hpred cs 700000000000 hopening hchain
  have hup := upper_le_of_check hupperCheck
  have hfinalR : (chainFinal 700000000000 cs : ℝ) ≤ K := by
    exact_mod_cast hfinal
  linarith [hupper, hup, hfinalR]

/-- `m_loc ≤ 49` excluded by the cited opening against the cited
upper bound alone: `m*(log₂ 3)^m` is increasing, and at `m = 49`
the exact check `upperCheck 49 700000000000` passes. -/
theorem false_of_le_49 {K m : ℕ} (hm49 : m ≤ 49)
    (hopening : 700000000000 ≤ K)
    (hupper : (K : ℝ)
      < 14784 / 10000 * m * (Real.logb 2 3) ^ m) :
    False := by
  have h49 : 14784 / 10000 * 49 * (Real.logb 2 3) ^ 49
      ≤ 700000000000 := by
    have h := upper_le_of_check (m := 49) (s := 700000000000)
      (by decide)
    exact_mod_cast h
  have hmono : 14784 / 10000 * m * (Real.logb 2 3) ^ m
      ≤ 14784 / 10000 * 49 * (Real.logb 2 3) ^ 49 := by
    have hδ1 : (1 : ℝ) ≤ Real.logb 2 3 := one_le_delta
    have hpow : (Real.logb 2 3) ^ m ≤ (Real.logb 2 3) ^ 49 :=
      pow_le_pow_right₀ hδ1 hm49
    have hmR : (m : ℝ) ≤ 49 := by exact_mod_cast hm49
    have hmR0 : (0 : ℝ) ≤ m := by positivity
    have hpow0 : (0 : ℝ) ≤ (Real.logb 2 3) ^ m := by positivity
    have h1 : (m : ℝ) * (Real.logb 2 3) ^ m
        ≤ 49 * (Real.logb 2 3) ^ 49 :=
      mul_le_mul hmR hpow hpow0 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1
      (show (0 : ℝ) ≤ 14784 / 10000 by norm_num)
    calc 14784 / 10000 * m * (Real.logb 2 3) ^ m
        = 14784 / 10000 * (m * (Real.logb 2 3) ^ m) := by ring
      _ ≤ 14784 / 10000 * (49 * (Real.logb 2 3) ^ 49) := h2
      _ = 14784 / 10000 * 49 * (Real.logb 2 3) ^ 49 := by ring
  have hopenR : (700000000000 : ℝ) ≤ K := by exact_mod_cast hopening
  linarith [hupper, hmono, h49, hopenR]

/-! ## 5. The 41 chains `m_loc = 50..90` as certificate instances

Generated by `trackB_extra5chains_2026-12-30.py` (exact rational
arithmetic; see the file header).  Level counts: `m = 50..70` one
level, `71..79` two, `80..82` three, `83..86` four, `87..88`
five, `89..90` six — 86 levels in total.  Each exclusion theorem
is `false_of_chain` at the data list, with the chain check and the
upper-bound check closed by kernel `decide`. -/

def certs50 : List LevelCert :=
  [⟨42, 87, 9881527843552324, 6234549927241963, 48641127063866963, 30689134311843532, 38759599220314639, 24454584384601569⟩]

def certs51 : List LevelCert :=
  [⟨42, 85, 9881527843552324, 6234549927241963, 48641127063866963, 30689134311843532, 38759599220314639, 24454584384601569⟩]

def certs52 : List LevelCert :=
  [⟨42, 83, 9881527843552324, 6234549927241963, 38759599220314639, 24454584384601569, 28878071376762315, 18220034457359606⟩]

def certs53 : List LevelCert :=
  [⟨42, 82, 9881527843552324, 6234549927241963, 38759599220314639, 24454584384601569, 28878071376762315, 18220034457359606⟩]

def certs54 : List LevelCert :=
  [⟨42, 80, 9881527843552324, 6234549927241963, 38759599220314639, 24454584384601569, 28878071376762315, 18220034457359606⟩]

def certs55 : List LevelCert :=
  [⟨42, 79, 9881527843552324, 6234549927241963, 38759599220314639, 24454584384601569, 28878071376762315, 18220034457359606⟩]

def certs56 : List LevelCert :=
  [⟨42, 77, 9881527843552324, 6234549927241963, 28878071376762315, 18220034457359606, 18996543533209991, 11985484530117643⟩]

def certs57 : List LevelCert :=
  [⟨42, 76, 9881527843552324, 6234549927241963, 28878071376762315, 18220034457359606, 18996543533209991, 11985484530117643⟩]

def certs58 : List LevelCert :=
  [⟨42, 74, 9881527843552324, 6234549927241963, 28878071376762315, 18220034457359606, 18996543533209991, 11985484530117643⟩]

def certs59 : List LevelCert :=
  [⟨42, 73, 9881527843552324, 6234549927241963, 28878071376762315, 18220034457359606, 18996543533209991, 11985484530117643⟩]

def certs60 : List LevelCert :=
  [⟨41, 115, 9881527843552324, 6234549927241963, 28878071376762315, 18220034457359606, 18996543533209991, 11985484530117643⟩]

def certs61 : List LevelCert :=
  [⟨41, 113, 9881527843552324, 6234549927241963, 28878071376762315, 18220034457359606, 18996543533209991, 11985484530117643⟩]

def certs62 : List LevelCert :=
  [⟨41, 111, 9881527843552324, 6234549927241963, 28878071376762315, 18220034457359606, 18996543533209991, 11985484530117643⟩]

def certs63 : List LevelCert :=
  [⟨41, 109, 9881527843552324, 6234549927241963, 28878071376762315, 18220034457359606, 18996543533209991, 11985484530117643⟩]

def certs64 : List LevelCert :=
  [⟨41, 108, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩]

def certs65 : List LevelCert :=
  [⟨41, 106, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩]

def certs66 : List LevelCert :=
  [⟨41, 104, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩]

def certs67 : List LevelCert :=
  [⟨41, 103, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩]

def certs68 : List LevelCert :=
  [⟨41, 101, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩]

def certs69 : List LevelCert :=
  [⟨41, 100, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩]

def certs70 : List LevelCert :=
  [⟨41, 98, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩]

def certs71 : List LevelCert :=
  [⟨41, 97, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 105, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs72 : List LevelCert :=
  [⟨41, 95, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 103, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs73 : List LevelCert :=
  [⟨41, 94, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 102, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs74 : List LevelCert :=
  [⟨41, 93, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 100, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs75 : List LevelCert :=
  [⟨41, 92, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 99, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs76 : List LevelCert :=
  [⟨41, 90, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 98, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs77 : List LevelCert :=
  [⟨41, 89, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 96, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs78 : List LevelCert :=
  [⟨41, 88, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 95, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs79 : List LevelCert :=
  [⟨41, 87, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 94, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs80 : List LevelCert :=
  [⟨41, 86, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 93, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨70, 77, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs81 : List LevelCert :=
  [⟨41, 85, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 91, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨70, 76, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs82 : List LevelCert :=
  [⟨41, 84, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 90, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨70, 75, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩]

def certs83 : List LevelCert :=
  [⟨41, 83, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 89, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨70, 74, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩,
   ⟨75, 87, 36143248623210700400, 22803850947114245497, 43497921996957973433, 27444133206411171953, 7354673373747273033, 4640282259296926456⟩]

def certs84 : List LevelCert :=
  [⟨41, 82, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 88, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨70, 73, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩,
   ⟨75, 86, 36143248623210700400, 22803850947114245497, 43497921996957973433, 27444133206411171953, 7354673373747273033, 4640282259296926456⟩]

def certs85 : List LevelCert :=
  [⟨41, 81, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 87, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨69, 115, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩,
   ⟨75, 85, 36143248623210700400, 22803850947114245497, 43497921996957973433, 27444133206411171953, 7354673373747273033, 4640282259296926456⟩]

def certs86 : List LevelCert :=
  [⟨41, 80, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 86, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨69, 114, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩,
   ⟨75, 84, 36143248623210700400, 22803850947114245497, 43497921996957973433, 27444133206411171953, 7354673373747273033, 4640282259296926456⟩]

def certs87 : List LevelCert :=
  [⟨41, 79, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 85, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨69, 113, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩,
   ⟨75, 83, 36143248623210700400, 22803850947114245497, 43497921996957973433, 27444133206411171953, 7354673373747273033, 4640282259296926456⟩,
   ⟨79, 77, 79641170620168673833, 50247984153525417450, 123139092617126647266, 77692117359936589403, 43497921996957973433, 27444133206411171953⟩]

def certs88 : List LevelCert :=
  [⟨41, 78, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 84, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨69, 111, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩,
   ⟨75, 82, 36143248623210700400, 22803850947114245497, 43497921996957973433, 27444133206411171953, 7354673373747273033, 4640282259296926456⟩,
   ⟨79, 76, 79641170620168673833, 50247984153525417450, 123139092617126647266, 77692117359936589403, 43497921996957973433, 27444133206411171953⟩]

def certs89 : List LevelCert :=
  [⟨41, 77, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 83, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨69, 110, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩,
   ⟨75, 81, 36143248623210700400, 22803850947114245497, 43497921996957973433, 27444133206411171953, 7354673373747273033, 4640282259296926456⟩,
   ⟨79, 76, 79641170620168673833, 50247984153525417450, 123139092617126647266, 77692117359936589403, 43497921996957973433, 27444133206411171953⟩,
   ⟨81, 85, 202780263237295321099, 127940101513462006853, 325919355854421968365, 205632218873398596256, 123139092617126647266, 77692117359936589403⟩]

def certs90 : List LevelCert :=
  [⟨41, 76, 9881527843552324, 6234549927241963, 18996543533209991, 11985484530117643, 9115015689657667, 5750934602875680⟩,
   ⟨62, 82, 423372672964960618, 267118416222671843, 630118245525664765, 397560349370386783, 206745572560704147, 130441933147714940⟩,
   ⟨69, 109, 6724555128221608268, 4242721909926539673, 7354673373747273033, 4640282259296926456, 630118245525664765, 397560349370386783⟩,
   ⟨75, 80, 36143248623210700400, 22803850947114245497, 43497921996957973433, 27444133206411171953, 7354673373747273033, 4640282259296926456⟩,
   ⟨79, 75, 79641170620168673833, 50247984153525417450, 123139092617126647266, 77692117359936589403, 43497921996957973433, 27444133206411171953⟩,
   ⟨81, 84, 202780263237295321099, 127940101513462006853, 325919355854421968365, 205632218873398596256, 123139092617126647266, 77692117359936589403⟩]

/-- `m_loc = 50` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 50`. -/
theorem excl_50 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((50 : ℕ) : ℝ) * (Real.logb 2 3) ^ 50) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs50) (by decide) (by decide)

/-- `m_loc = 51` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 51`. -/
theorem excl_51 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((51 : ℕ) : ℝ) * (Real.logb 2 3) ^ 51) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs51) (by decide) (by decide)

/-- `m_loc = 52` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 52`. -/
theorem excl_52 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((52 : ℕ) : ℝ) * (Real.logb 2 3) ^ 52) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs52) (by decide) (by decide)

/-- `m_loc = 53` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 53`. -/
theorem excl_53 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((53 : ℕ) : ℝ) * (Real.logb 2 3) ^ 53) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs53) (by decide) (by decide)

/-- `m_loc = 54` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 54`. -/
theorem excl_54 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((54 : ℕ) : ℝ) * (Real.logb 2 3) ^ 54) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs54) (by decide) (by decide)

/-- `m_loc = 55` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 55`. -/
theorem excl_55 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((55 : ℕ) : ℝ) * (Real.logb 2 3) ^ 55) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs55) (by decide) (by decide)

/-- `m_loc = 56` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 56`. -/
theorem excl_56 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((56 : ℕ) : ℝ) * (Real.logb 2 3) ^ 56) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs56) (by decide) (by decide)

/-- `m_loc = 57` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 57`. -/
theorem excl_57 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((57 : ℕ) : ℝ) * (Real.logb 2 3) ^ 57) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs57) (by decide) (by decide)

/-- `m_loc = 58` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 58`. -/
theorem excl_58 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((58 : ℕ) : ℝ) * (Real.logb 2 3) ^ 58) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs58) (by decide) (by decide)

/-- `m_loc = 59` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 59`. -/
theorem excl_59 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((59 : ℕ) : ℝ) * (Real.logb 2 3) ^ 59) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs59) (by decide) (by decide)

/-- `m_loc = 60` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 60`. -/
theorem excl_60 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((60 : ℕ) : ℝ) * (Real.logb 2 3) ^ 60) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs60) (by decide) (by decide)

/-- `m_loc = 61` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 61`. -/
theorem excl_61 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((61 : ℕ) : ℝ) * (Real.logb 2 3) ^ 61) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs61) (by decide) (by decide)

/-- `m_loc = 62` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 62`. -/
theorem excl_62 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((62 : ℕ) : ℝ) * (Real.logb 2 3) ^ 62) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs62) (by decide) (by decide)

/-- `m_loc = 63` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 63`. -/
theorem excl_63 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((63 : ℕ) : ℝ) * (Real.logb 2 3) ^ 63) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs63) (by decide) (by decide)

/-- `m_loc = 64` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 64`. -/
theorem excl_64 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((64 : ℕ) : ℝ) * (Real.logb 2 3) ^ 64) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs64) (by decide) (by decide)

/-- `m_loc = 65` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 65`. -/
theorem excl_65 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((65 : ℕ) : ℝ) * (Real.logb 2 3) ^ 65) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs65) (by decide) (by decide)

/-- `m_loc = 66` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 66`. -/
theorem excl_66 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((66 : ℕ) : ℝ) * (Real.logb 2 3) ^ 66) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs66) (by decide) (by decide)

/-- `m_loc = 67` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 67`. -/
theorem excl_67 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((67 : ℕ) : ℝ) * (Real.logb 2 3) ^ 67) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs67) (by decide) (by decide)

/-- `m_loc = 68` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 68`. -/
theorem excl_68 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((68 : ℕ) : ℝ) * (Real.logb 2 3) ^ 68) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs68) (by decide) (by decide)

/-- `m_loc = 69` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 69`. -/
theorem excl_69 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((69 : ℕ) : ℝ) * (Real.logb 2 3) ^ 69) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs69) (by decide) (by decide)

/-- `m_loc = 70` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 70`. -/
theorem excl_70 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((70 : ℕ) : ℝ) * (Real.logb 2 3) ^ 70) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs70) (by decide) (by decide)

/-- `m_loc = 71` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 71`. -/
theorem excl_71 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((71 : ℕ) : ℝ) * (Real.logb 2 3) ^ 71) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs71) (by decide) (by decide)

/-- `m_loc = 72` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 72`. -/
theorem excl_72 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((72 : ℕ) : ℝ) * (Real.logb 2 3) ^ 72) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs72) (by decide) (by decide)

/-- `m_loc = 73` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 73`. -/
theorem excl_73 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((73 : ℕ) : ℝ) * (Real.logb 2 3) ^ 73) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs73) (by decide) (by decide)

/-- `m_loc = 74` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 74`. -/
theorem excl_74 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((74 : ℕ) : ℝ) * (Real.logb 2 3) ^ 74) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs74) (by decide) (by decide)

/-- `m_loc = 75` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 75`. -/
theorem excl_75 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((75 : ℕ) : ℝ) * (Real.logb 2 3) ^ 75) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs75) (by decide) (by decide)

/-- `m_loc = 76` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 76`. -/
theorem excl_76 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((76 : ℕ) : ℝ) * (Real.logb 2 3) ^ 76) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs76) (by decide) (by decide)

/-- `m_loc = 77` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 77`. -/
theorem excl_77 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((77 : ℕ) : ℝ) * (Real.logb 2 3) ^ 77) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs77) (by decide) (by decide)

/-- `m_loc = 78` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 78`. -/
theorem excl_78 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((78 : ℕ) : ℝ) * (Real.logb 2 3) ^ 78) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs78) (by decide) (by decide)

/-- `m_loc = 79` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 79`. -/
theorem excl_79 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((79 : ℕ) : ℝ) * (Real.logb 2 3) ^ 79) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs79) (by decide) (by decide)

/-- `m_loc = 80` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 80`. -/
theorem excl_80 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((80 : ℕ) : ℝ) * (Real.logb 2 3) ^ 80) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs80) (by decide) (by decide)

/-- `m_loc = 81` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 81`. -/
theorem excl_81 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((81 : ℕ) : ℝ) * (Real.logb 2 3) ^ 81) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs81) (by decide) (by decide)

/-- `m_loc = 82` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 82`. -/
theorem excl_82 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((82 : ℕ) : ℝ) * (Real.logb 2 3) ^ 82) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs82) (by decide) (by decide)

/-- `m_loc = 83` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 83`. -/
theorem excl_83 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((83 : ℕ) : ℝ) * (Real.logb 2 3) ^ 83) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs83) (by decide) (by decide)

/-- `m_loc = 84` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 84`. -/
theorem excl_84 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((84 : ℕ) : ℝ) * (Real.logb 2 3) ^ 84) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs84) (by decide) (by decide)

/-- `m_loc = 85` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 85`. -/
theorem excl_85 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((85 : ℕ) : ℝ) * (Real.logb 2 3) ^ 85) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs85) (by decide) (by decide)

/-- `m_loc = 86` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 86`. -/
theorem excl_86 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((86 : ℕ) : ℝ) * (Real.logb 2 3) ^ 86) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs86) (by decide) (by decide)

/-- `m_loc = 87` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 87`. -/
theorem excl_87 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((87 : ℕ) : ℝ) * (Real.logb 2 3) ^ 87) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs87) (by decide) (by decide)

/-- `m_loc = 88` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 88`. -/
theorem excl_88 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((88 : ℕ) : ℝ) * (Real.logb 2 3) ^ 88) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs88) (by decide) (by decide)

/-- `m_loc = 89` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 89`. -/
theorem excl_89 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((89 : ℕ) : ℝ) * (Real.logb 2 3) ^ 89) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs89) (by decide) (by decide)

/-- `m_loc = 90` excluded modulo the cited opening, `hmin`/`hpred`
at `2^71`, and the cited upper-bound formula at `m_loc = 90`. -/
theorem excl_90 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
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
      < 14784 / 10000 * ((90 : ℕ) : ℝ) * (Real.logb 2 3) ^ 90) :
    False :=
  false_of_chain hK x hxodd hxpos hstep hperiod hm hopening hmin
    hpred hupper (cs := certs90) (by decide) (by decide)

/-! ## 6. Assembly: `m_loc ≤ 90` excluded modulo cited inputs -/

/-- The `hexcl90` content of `m_loc_ge_92_of_cited`
(`MlocChain.lean`), with its cited inputs explicit: an actual
accelerated cycle with `m_loc ≤ 90` is contradictory modulo
(i) the cited Simons–de Weger opening `700000000000 ≤ K`,
(ii) `hmin`/`hpred` at `2^71` (on paper: the cited `2^71`
verification plus nontriviality), and (iii) the cited
Simons–de Weger upper-bound formula at `m_loc`.  Cases
`m_loc ≤ 49` are `false_of_le_49`; `50..90` are the certificate
chains above.  Nothing here assumes `m_loc ≥ 92` or uses the
upper bound inside the chains (only against their final bound). -/
theorem excl_le_90 {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hmle : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      ≤ 90)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ) < 14784 / 10000
      * (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      * (Real.logb 2 3)
        ^ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card) :
    False := by
  set m := (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
    with hmdef
  by_cases hm49 : m ≤ 49
  · exact false_of_le_49 hm49 hopening hupper
  · push Not at hm49
    interval_cases m <;> (first
      | exact excl_50 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_51 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_52 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_53 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_54 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_55 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_56 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_57 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_58 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_59 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_60 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_61 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_62 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_63 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_64 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_65 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_66 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_67 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_68 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_69 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_70 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_71 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_72 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_73 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_74 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_75 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_76 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_77 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_78 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_79 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_80 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_81 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_82 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_83 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_84 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_85 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_86 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_87 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_88 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_89 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper
      | exact excl_90 hK x hxodd hxpos hstep hperiod hmdef.symm hopening hmin hpred hupper)

/-! ## 7. Sanity check: the known first level at `m_loc = 91`

The first bootstrap level of `plateauK0_le_of_opening`
(`MlocChain.lean`) as a certificate instance: the checker accepts
it by kernel `decide`.  (Adversarial direction: the same data with
`s` replaced by `s + 1` breaks a determinant and is rejected.) -/

theorem check_example_m91_level1 :
    LevelCert.check 91 700000000000
      ⟨41, 75, 766512153894657, 483615324366283, 9115015689657667,
        5750934602875680, 8348503535763010, 5267319278509397⟩
      = true := by
  decide

theorem check_example_rejects_bad_s :
    LevelCert.check 91 700000000000
      ⟨41, 75, 766512153894657, 483615324366283, 9115015689657667,
        5750934602875681, 8348503535763010, 5267319278509397⟩
      = false := by
  decide

end Extra5B

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.Extra5B.level_le_of_check
#print axioms CollatzFormal.Extra5B.chainFinal_le_of_check
#print axioms CollatzFormal.Extra5B.delta_lt_PQ
#print axioms CollatzFormal.Extra5B.upper_le_of_check
#print axioms CollatzFormal.Extra5B.false_of_chain
#print axioms CollatzFormal.Extra5B.false_of_le_49
#print axioms CollatzFormal.Extra5B.excl_50
#print axioms CollatzFormal.Extra5B.excl_90
#print axioms CollatzFormal.Extra5B.excl_le_90
#print axioms CollatzFormal.Extra5B.check_example_m91_level1
