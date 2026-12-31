/-
Track C, 30 December 2026 (extra session requested by מישאל):
adversarial audit + assembly preparation for the 41 extra5 chains
(`m_loc = 50..90`) that discharge `hexcl90` in
`MlocChain.m_loc_ge_92_of_cited`.

This file deliberately does NOT import the parallel chain files
(`Extra5ChainsA.lean` / `Extra5ChainsB.lean`); it compiles against
`MlocChain.lean` + `PredVerification.lean` alone and fixes the exact
interface the 41 chains must meet, so assembly is a packaging step
(`interval_cases` over `m = 50..90`), not a new proof obligation:

* `assembly_hexcl90_of_chains`: from per-`m` chain theorems of the
  exact shape
  `card = m → 700000000000 ≤ K → hmin → hpred →
     K < 14784/10000 * m * (log₂ 3)^m → False`
  for `50 ≤ m ≤ 90`, plus the cited opening / upper-bound formula
  stated only for `1 ≤ m ≤ 90` at the actual `m_loc`, plus
  `hmin`/`hpred` at `2^71`, derive `hexcl90` verbatim:
  `card ≤ 90 → False`.  The `m_loc ≤ 49` case is proved here
  (`assembly_m_le_49_false_of_opening_upper`, opening vs upper bound
  alone, crude `log₂ 3 < 317/200` check at `m = 49`), and
  `m_loc ≥ 1` is derived from the dynamics
  (`m_loc_pos_of_cycle`, via `cycle_blocks_exist`), so no cited
  input is ever instantiated at `m_loc = 0` — a case the cited
  Simons–de Weger bounds are not stated for in the journal, and
  which is impossible for the `3n+1` accelerated map (contrast the
  `3n-1` trivial cycle, which has `m_loc = 0`).

CITATION CAVEAT (30.12.2026 night): the uniform Simons--de Weger
hypotheses below (`∀ m, 1 ≤ m ≤ 91`, opening + upper-bound
formula) are a composite, stronger than the source verbatim:
Theorem 3(d) of Simons--de Weger 2010 v1.44 gives the formula
for `91 ≤ m ≤ 515619`; the uniform form needs additionally the
`2^71` verification (excluding the `m = 76, 77` candidates) and
a range argument.  Legitimate as explicit hypotheses; not a
clean cited input.  See REFERENCES.md [6] and the header of
`Composition93.lean`.

* `assembly_m_loc_ge_92_of_chains_and_cited`: composing the above
  with `m_loc_ge_92_of_cited`, `92 ≤ m_loc` follows modulo exactly
  the 41 chains, the cited opening and upper-bound formula for
  `1 ≤ m_loc ≤ 91`, and `hmin`/`hpred` at `2^71`.

* `assembly_m_loc_ge_92_of_verification_and_chains`: `hmin`/`hpred`
  replaced by `CitedVerification (2^71)` + nontriviality
  (`min_gt_of_verification` / `pred_gt_of_verification`, with the
  `((2^71 : ℕ) : ℝ) = (2 : ℝ)^71` cast discharged here).  Remaining
  cited inputs are then exactly: (i) `CitedVerification (2^71)`
  (the cited `2^71` verification in accelerated form; for odd `y`,
  `y ≤ 2^71` iff `y < 2^71`, so the boundary is exact),
  (ii) the Simons–de Weger opening `700000000000 ≤ K` for
  `1 ≤ m_loc ≤ 91` (journal: `K > 7·10^11`, so `≤` is weaker),
  (iii) the Simons–de Weger upper-bound formula
  `K < 14784/10000 * m_loc * (log₂ 3)^m_loc` for `1 ≤ m_loc ≤ 91`,
  and (iv) the 41 chains themselves, supplied as `hchains`.

Audit notes (see `trackC_extra5audit_2026-12-30.py`): the 41 chains
cover `m_loc = 50..90` exactly (86 bootstrap levels in total in
both the original extra5 form and the cruder Lean
`bootstrap_level` form; every chain crosses even the crude upper
bound `14784/10000 * m * (317/200)^m`, tightest final margin
`m = 70` at ratio `≈ 1.153`); `m_loc ≤ 49` is opening-vs-upper
(`upper_crude(49) ≈ 4.586·10^11 < 7·10^11 < upper_crude(50)`, so
the 49/50 split is sharp); `m_loc = 91` is `MlocChain`; together
`[1,49] ∪ [50,90] ∪ {91}` leaves no gap and no overlap, and
`m_loc = 0` is excluded dynamically.  Nothing here assumes
`m_loc ≥ 92`, the upper bound before a chain's final step, or
`hexcl90` itself.  This is not a proof of the Collatz conjecture,
and `m_loc ≥ 92` remains conditional on the cited inputs above.

Imports: specific modules only, never all of Mathlib.
-/

import CollatzLean.MlocChain
import CollatzLean.PredVerification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. `m_loc ≥ 1` from the dynamics (no cited input at `m_loc = 0`) -/

/-- An actual accelerated cycle has at least one terminating step
per period: `0 < m_loc`.  (Otherwise every exponent is `1` and
`A / K ≤ 1`, contradicting `A / K > log₂ 3` from `(*)`; this is
`hm_pos` inside `cycle_blocks_exist`.)  Hence the cited opening /
upper-bound formula only ever need instantiating at `m_loc ≥ 1`. -/
theorem m_loc_pos_of_cycle {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i) :
    0 < (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card := by
  obtain ⟨m, -, -, -, hm_pos, hm_eq, -⟩ :=
    cycle_blocks_exist hK x hxodd hxpos hstep hperiod
  omega

/-! ## 2. `m_loc ≤ 49`: opening vs upper bound alone -/

/-- `m_loc ≤ 49` is contradictory modulo only the cited opening and
the cited upper-bound formula at that `m` (no segment bound, no
`hmin`/`hpred`): the formula is at most its crude `m = 49` value
`14784/10000 * 49 * (317/200)^49 < 700000000000` (exact `norm_num`
check; `log₂ 3 < 317/200` is `logb_two_three_bounds`). -/
theorem assembly_m_le_49_false_of_opening_upper {K m : ℕ} (hm : m ≤ 49)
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
    have h := mul_le_mul_of_nonneg_left hprod
      (show (0 : ℝ) ≤ 14784 / 10000 by norm_num)
    linarith [h]
  linarith

/-! ## 3. `hexcl90` from the 41 chains: the exact interface -/

/-- `hexcl90` verbatim — `m_loc ≤ 90 → False` — from exactly:
the 41 per-`m` extra5 chain theorems packaged as `hchains`
(each of the shape of `m91_false_of_opening_upper_min_pred` with
`91` replaced by `m`; packaging the 41 individual theorems into
this `∀ m` form is `interval_cases m` in the synthesis), the cited
opening and upper-bound formula stated only for `1 ≤ m ≤ 90` at
the actual `m_loc`, and `hmin`/`hpred` at `2^71`.  The
`m_loc ≤ 49` case is `assembly_m_le_49_false_of_opening_upper`;
`m_loc = 0` is excluded by `m_loc_pos_of_cycle`, so no cited
input is instantiated outside `1 ≤ m_loc ≤ 90`. -/
theorem assembly_hexcl90_of_chains {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hchains : ∀ m : ℕ, 50 ≤ m → m ≤ 90 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      700000000000 ≤ K →
      (∀ j, (2 : ℝ) ^ 71 < (x j : ℝ)) →
      (∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
        3 ≤ accelExp (accel^[k - 1] y) →
        (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) →
      (K : ℝ) < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m →
      False)
    (hopening : ∀ m : ℕ, 1 ≤ m → m ≤ 90 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      700000000000 ≤ K)
    (hupper : ∀ m : ℕ, 1 ≤ m → m ≤ 90 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      (K : ℝ) < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) :
    (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card ≤ 90 →
      False := by
  intro hle
  set m := (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card with hm
  have hmpos : 1 ≤ m := m_loc_pos_of_cycle hK x hxodd hxpos hstep hperiod
  by_cases h49 : m ≤ 49
  · exact assembly_m_le_49_false_of_opening_upper h49
      (hopening m hmpos hle rfl) (hupper m hmpos hle rfl)
  · exact hchains m (by omega) hle rfl
      (hopening m hmpos hle rfl) hmin hpred (hupper m hmpos hle rfl)

/-! ## 4. Full assembly: `92 ≤ m_loc` modulo cited inputs + 41 chains -/

/-- `92 ≤ m_loc` modulo exactly: the 41 chains (`hchains`, as in
`assembly_hexcl90_of_chains`), the cited Simons–de Weger opening
and upper-bound formula for `1 ≤ m_loc ≤ 91`, and `hmin`/`hpred`
at `2^71`.  Composition of `assembly_hexcl90_of_chains` with
`m_loc_ge_92_of_cited`; the `m_loc = 91` case inside the latter
is the six-level plateau chain of `MlocChain`, already formalized. -/
theorem assembly_m_loc_ge_92_of_chains_and_cited {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hchains : ∀ m : ℕ, 50 ≤ m → m ≤ 90 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      700000000000 ≤ K →
      (∀ j, (2 : ℝ) ^ 71 < (x j : ℝ)) →
      (∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
        3 ≤ accelExp (accel^[k - 1] y) →
        (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) →
      (K : ℝ) < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m →
      False)
    (hopening : ∀ m : ℕ, 1 ≤ m → m ≤ 91 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      700000000000 ≤ K)
    (hupper : ∀ m : ℕ, 1 ≤ m → m ≤ 91 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      (K : ℝ) < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) :
    92 ≤ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card :=
  m_loc_ge_92_of_cited hK x hxodd hxpos hstep hperiod
    (assembly_hexcl90_of_chains hK x hxodd hxpos hstep hperiod hchains
      (fun m hm1 hm90 => hopening m hm1 (by omega))
      (fun m hm1 hm90 => hupper m hm1 (by omega)) hmin hpred)
    (fun hm91 => hopening 91 (by norm_num) (by norm_num) hm91)
    hmin hpred
    (fun hm91 => by
      have h := hupper 91 (by norm_num) (by norm_num) hm91
      push_cast at h
      exact h)

/-- `92 ≤ m_loc` with `hmin`/`hpred` discharged from
`CitedVerification (2^71)` + nontriviality.  Remaining cited /
unformalized inputs are exactly `CitedVerification (2^71)`, the
cited opening and upper-bound formula for `1 ≤ m_loc ≤ 91`, and
the 41 chains (`hchains`).  The cast
`((2^71 : ℕ) : ℝ) = (2 : ℝ)^71` between `PredVerification` and
`MlocChain` forms is discharged here by `push_cast`. -/
theorem assembly_m_loc_ge_92_of_verification_and_chains {K : ℕ}
    (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hnontriv : ∃ j, x j ≠ 1)
    (hV : CitedVerification (2 ^ 71))
    (hchains : ∀ m : ℕ, 50 ≤ m → m ≤ 90 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      700000000000 ≤ K →
      (∀ j, (2 : ℝ) ^ 71 < (x j : ℝ)) →
      (∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
        3 ≤ accelExp (accel^[k - 1] y) →
        (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) →
      (K : ℝ) < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m →
      False)
    (hopening : ∀ m : ℕ, 1 ≤ m → m ≤ 91 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      700000000000 ≤ K)
    (hupper : ∀ m : ℕ, 1 ≤ m → m ≤ 91 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      (K : ℝ) < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m) :
    92 ≤ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card := by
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
  exact assembly_m_loc_ge_92_of_chains_and_cited hK x hxodd hxpos
    hstep hperiod hchains hopening hupper hmin hpred

/-! ## 5. Adversarial controls -/

/-- The trivial cycle fails nontriviality, so it cannot enter
`assembly_m_loc_ge_92_of_verification_and_chains` (it also fails
`hmin` and the opening: `trivial_cycle_fails_hmin`,
`trivial_cycle_fails_opening` in `MlocChain.lean`; its
`m_loc = 1 ≤ 49` case would need the opening it does not satisfy).
The `3n-1` cycles do not typecheck as `accel` cycles at all
(`hstep` is for the `3n+1` map), and their `m_loc` values
(`0` for `[1]`, `1` for `[5,7]`) show the `m_loc ≥ 1` step above
is genuinely sign-sensitive. -/
theorem trivial_cycle_fails_nontriviality :
    ¬ ∃ j : ℕ, (fun _ : ℕ => 1) j ≠ 1 := by
  simp

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.m_loc_pos_of_cycle
#print axioms CollatzFormal.assembly_m_le_49_false_of_opening_upper
#print axioms CollatzFormal.assembly_hexcl90_of_chains
#print axioms CollatzFormal.assembly_m_loc_ge_92_of_chains_and_cited
#print axioms CollatzFormal.assembly_m_loc_ge_92_of_verification_and_chains
#print axioms CollatzFormal.trivial_cycle_fails_nontriviality
