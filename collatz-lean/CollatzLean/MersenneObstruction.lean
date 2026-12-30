/-
Track C, 29 December 2026 (exploratory session): the Mersenne-run
obstruction to bounded-correction potentials.

Mishael's idea for this session: a mechanism that tries to break every
candidate function it finds and improves it as needed.  This file breaks
one natural family completely.  For `x = 2 ^ (t + 1) - 1` the first `t`
accelerated steps all have exponent `1` (the run characterization
`accel_run_iff_dvd`: a run of length `t` iff `2 ^ (t + 1) ∣ x + 1`), the
run is maximal, and it lands at `accel^[t] x = 2 * 3 ^ t - 1`
(`maximal_run_peak` with odd cofactor `u = 1`).  So `x` rises at every
one of those `t` steps, by a factor of about `(3 / 2) ^ t` overall.

Corollary (the journal's potential-function impossibility, formalized):
for any `f : Nat → ℝ` bounded by `B`, the potential
`φ n = Real.log n + f n` gains at least `t * log (3 / 2) - log 2 - 2 * B`
along the Mersenne run of length `t`, hence gains an arbitrarily large
amount along some Mersenne run.  In particular `φ` is not non-increasing
along accelerated steps at odd `n > 1`, let alone strictly decreasing,
and there is an odd `n > 1` at which `φ` strictly increases.

Scope, honestly: this rules out only potentials of the form
`log n + (bounded correction)`, with pointwise decrease at every step.
It says nothing about unbounded corrections that see global structure,
or about decrease in expectation (drift) rather than pointwise.

Imports: `CollatzLean.RunEnd` (hence `Runs`/`Connection`, giving
`accel`/`accelExp`, `accel_run_iff_dvd`, `maximal_run_peak`) and the
specific Mathlib module for `Real.log`, never all of Mathlib.
-/

import CollatzLean.RunEnd
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CollatzFormal

/-! ## The Mersenne run -/

/-- `2 ^ (t + 1) - 1` is odd and positive. -/
theorem mersenne_odd_pos (t : Nat) :
    (2 ^ (t + 1) - 1) % 2 = 1 ∧ 0 < 2 ^ (t + 1) - 1 := by
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by
    rw [Nat.pow_succ]; ring
  have hpos : 0 < 2 ^ t := Nat.pow_pos (by omega)
  omega

/-- `(2 ^ (t + 1) - 1) + 1 = 2 ^ (t + 1)`. -/
theorem mersenne_add_one (t : Nat) :
    (2 ^ (t + 1) - 1) + 1 = 2 ^ (t + 1) := by
  have hpos : 0 < 2 ^ (t + 1) := Nat.pow_pos (by omega)
  omega

/-- The Mersenne number `x = 2 ^ (t + 1) - 1` has a run of length `t`:
its first `t` accelerated steps all have exponent `1`.  This is the
run characterization `accel_run_iff_dvd` at `2 ^ (t + 1) ∣ x + 1`,
with equality. -/
theorem mersenne_run (t : Nat) :
    ∀ i < t, accelExp (accel^[i] (2 ^ (t + 1) - 1)) = 1 := by
  obtain ⟨hodd, hpos⟩ := mersenne_odd_pos t
  apply (accel_run_iff_dvd t _ hodd hpos).mpr
  rw [mersenne_add_one]

/-- The Mersenne run has length exactly `t`: the first `t` exponents are
`1` and the next exponent is at least `2`. -/
theorem mersenne_run_maximal (t : Nat) :
    (∀ i < t, accelExp (accel^[i] (2 ^ (t + 1) - 1)) = 1)
      ∧ 2 ≤ accelExp (accel^[t] (2 ^ (t + 1) - 1)) := by
  obtain ⟨hodd, hpos⟩ := mersenne_odd_pos t
  refine ⟨mersenne_run t, ?_⟩
  apply accelExp_after_maximal_run_ge_two (x := 2 ^ (t + 1) - 1) (t := t) (u := 1) hodd hpos (by decide)
  rw [mersenne_add_one, mul_one]

/-- Peak of the Mersenne run, in `+1` form:
`accel^[t] (2 ^ (t + 1) - 1) + 1 = 2 * 3 ^ t`.  This is
`maximal_run_peak` with odd cofactor `u = 1`. -/
theorem mersenne_iterate_add_one (t : Nat) :
    accel^[t] (2 ^ (t + 1) - 1) + 1 = 2 * 3 ^ t := by
  obtain ⟨hodd, hpos⟩ := mersenne_odd_pos t
  have h := maximal_run_peak (x := 2 ^ (t + 1) - 1) (t := t) (u := 1) hodd hpos (by decide) (by
    rw [mersenne_add_one, mul_one])
  simpa using h

/-- Peak of the Mersenne run: `accel^[t] (2 ^ (t + 1) - 1) = 2 * 3 ^ t - 1`. -/
theorem mersenne_iterate_eq (t : Nat) :
    accel^[t] (2 ^ (t + 1) - 1) = 2 * 3 ^ t - 1 := by
  have h := mersenne_iterate_add_one t
  have hpos : 0 < 3 ^ t := Nat.pow_pos (by omega)
  omega

/-- Every step of the Mersenne run strictly rises: for `i < t`,
`accel^[i] x < accel^[i + 1] x` where `x = 2 ^ (t + 1) - 1`
(an exponent-`1` step sends `z` to `(3 * z + 1) / 2 > z`). -/
theorem mersenne_step_lt {t i : Nat} (hi : i < t) :
    accel^[i] (2 ^ (t + 1) - 1) < accel^[i + 1] (2 ^ (t + 1) - 1) := by
  obtain ⟨hodd, hpos⟩ := mersenne_odd_pos t
  have hoddpos := accel_iterate_odd_pos hodd hpos i
  have hstep := two_mul_accel_of_accelExp_eq_one hoddpos.1 hoddpos.2
    (mersenne_run t i hi)
  rw [Function.iterate_succ_apply']
  omega

/-- Along the Mersenne run the value never drops below the start:
`2 ^ (t + 1) - 1 ≤ accel^[i] (2 ^ (t + 1) - 1)` for `i ≤ t`. -/
theorem mersenne_le_iterate {t i : Nat} (hi : i ≤ t) :
    2 ^ (t + 1) - 1 ≤ accel^[i] (2 ^ (t + 1) - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hle := ih (by omega)
    have hlt := mersenne_step_lt (t := t) (i := i) (by omega)
    omega

/-! ## Telescoping a step inequality along an orbit -/

/-- If `φ` does not increase at any accelerated step from an odd
`n > 1`, then `φ` does not increase along any orbit segment whose
starting points (except possibly the endpoint) are all `> 1`. -/
theorem phi_iterate_le_of_step_le {φ : Nat → ℝ}
    (hstep : ∀ n : Nat, n % 2 = 1 → 1 < n → φ (accel n) ≤ φ n)
    {x : Nat} (hxodd : x % 2 = 1) (hxpos : 0 < x) :
    ∀ t : Nat, (∀ i < t, 1 < accel^[i] x) → φ (accel^[t] x) ≤ φ x := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro hgt
    have hoddpos := accel_iterate_odd_pos hxodd hxpos t
    have h1 := hstep _ hoddpos.1 (hgt t (by omega))
    have h2 := ih (fun i hi => hgt i (by omega))
    rw [Function.iterate_succ_apply']
    linarith

/-! ## The obstruction: `log n + bounded correction` cannot decrease -/

/-- Quantitative gain of `φ n = Real.log n + f n`, with `|f| ≤ B`, along
the Mersenne run of length `t`:
`φ (accel^[t] x) - φ x ≥ t * log (3 / 2) - log 2 - 2 * B`
for `x = 2 ^ (t + 1) - 1`.  The `log` part gains because the run lands
at `2 * 3 ^ t - 1 ≥ 3 ^ t` starting below `2 ^ (t + 1)`; the bounded
correction can offset at most `2 * B`, however long the run. -/
theorem log_add_bounded_mersenne_gain {f : Nat → ℝ} {B : ℝ}
    (hf : ∀ n : Nat, |f n| ≤ B) (t : Nat) :
    (t : ℝ) * Real.log (3 / 2) - Real.log 2 - 2 * B
      ≤ (Real.log (accel^[t] (2 ^ (t + 1) - 1)) + f (accel^[t] (2 ^ (t + 1) - 1)))
        - (Real.log ((2 ^ (t + 1) - 1 : Nat) : ℝ) + f (2 ^ (t + 1) - 1)) := by
  set x := 2 ^ (t + 1) - 1 with hxdef
  set y := accel^[t] x with hydef
  obtain ⟨hxodd, hxpos⟩ := mersenne_odd_pos t
  have hypos : 0 < y := (accel_iterate_odd_pos hxodd hxpos t).2
  have hxadd : x + 1 = 2 ^ (t + 1) := mersenne_add_one t
  have hyadd : y + 1 = 2 * 3 ^ t := mersenne_iterate_add_one t
  -- Real bounds: `3 ^ t ≤ y` and `x < 2 ^ (t + 1)`.
  have h3t_one : (1 : ℝ) ≤ 3 ^ t := one_le_pow₀ (by norm_num)
  have hy_ge : (3 : ℝ) ^ t ≤ (y : ℝ) := by
    have hcast : (y : ℝ) + 1 = 2 * (3 : ℝ) ^ t := by exact_mod_cast hyadd
    linarith
  have hx_lt : (x : ℝ) < (2 : ℝ) ^ (t + 1) := by
    have hcast : (x : ℝ) + 1 = (2 : ℝ) ^ (t + 1) := by exact_mod_cast hxadd
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (t + 1) := by positivity
    linarith
  have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
  -- Hence the `log` part gains more than `t * log (3 / 2) - log 2`.
  have hlogy : (t : ℝ) * Real.log 3 ≤ Real.log (y : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ t) hy_ge
    rwa [Real.log_pow] at h
  have hlogx : Real.log (x : ℝ) < ((t : ℝ) + 1) * Real.log 2 := by
    have h := Real.log_lt_log hx_posR hx_lt
    rw [Real.log_pow] at h
    have htcast : ((t + 1 : Nat) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rwa [htcast] at h
  have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  -- The bounded correction offsets at most `2 * B`.
  have hfy : -B ≤ f y := (abs_le.mp (hf y)).1
  have hfx : f x ≤ B := (abs_le.mp (hf x)).2
  rw [hlog32]
  linarith

/-- The gain is unbounded: for every `C` there is a Mersenne run along
which `φ n = Real.log n + f n` (with `|f| ≤ B`) gains more than `C`.
No bounded correction can keep up with arbitrarily long runs. -/
theorem log_add_bounded_mersenne_gain_unbounded {f : Nat → ℝ} {B : ℝ}
    (hf : ∀ n : Nat, |f n| ≤ B) (C : ℝ) :
    ∃ t : Nat, C
      < (Real.log (accel^[t] (2 ^ (t + 1) - 1)) + f (accel^[t] (2 ^ (t + 1) - 1)))
        - (Real.log ((2 ^ (t + 1) - 1 : Nat) : ℝ) + f (2 ^ (t + 1) - 1)) := by
  have hL : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨t, ht⟩ := exists_nat_gt ((C + Real.log 2 + 2 * B) / Real.log (3 / 2))
  have ht' : C + Real.log 2 + 2 * B < (t : ℝ) * Real.log (3 / 2) :=
    (div_lt_iff₀ hL).mp ht
  have hgain := log_add_bounded_mersenne_gain hf t
  exact ⟨t, by linarith⟩

/-- Main obstruction: no `φ n = Real.log n + f n` with `f` bounded is
non-increasing along accelerated steps at odd `n > 1`.  (A fortiori it
is not strictly decreasing; see the next corollary.  The exclusion of
`n = 1` is necessary for the strict form, since `accel 1 = 1`, but the
non-increasing form fails already at some `n > 1`.) -/
theorem not_log_add_bounded_nonincreasing {f : Nat → ℝ} {B : ℝ}
    (hf : ∀ n : Nat, |f n| ≤ B) :
    ¬ ∀ n : Nat, n % 2 = 1 → 1 < n →
      Real.log (accel n) + f (accel n) ≤ Real.log n + f n := by
  intro hstep
  obtain ⟨t, ht⟩ := log_add_bounded_mersenne_gain_unbounded hf 0
  obtain ⟨hxodd, hxpos⟩ := mersenne_odd_pos t
  have hle := phi_iterate_le_of_step_le
    (φ := fun n : Nat => Real.log n + f n) hstep hxodd hxpos t (by
      intro i hi
      -- Every starting point of the run is at least the start, which is
      -- at least `3` since `i < t` forces `t ≥ 1`.
      have hxge : 3 ≤ 2 ^ (t + 1) - 1 := by
        have h4 : 4 ≤ 2 ^ (t + 1) := by
          calc (4 : Nat) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (t + 1) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hlei := mersenne_le_iterate (t := t) (i := i) (by omega)
      omega)
  linarith

/-- Corollary in the form originally intended: no `φ n = Real.log n + f n`
with `f` bounded is strictly decreasing along accelerated steps at odd
`n > 1`. -/
theorem not_log_add_bounded_strictly_decreasing {f : Nat → ℝ} {B : ℝ}
    (hf : ∀ n : Nat, |f n| ≤ B) :
    ¬ ∀ n : Nat, n % 2 = 1 → 1 < n →
      Real.log (accel n) + f (accel n) < Real.log n + f n :=
  fun h => not_log_add_bounded_nonincreasing hf
    (fun n hodd h1 => le_of_lt (h n hodd h1))

/-- The breaking step exists: for `φ n = Real.log n + f n` with `f`
bounded, there is an odd `n > 1` at which `φ` strictly increases along
the accelerated step.  (Nonconstructive as stated; the proof locates
such a step on a sufficiently long Mersenne run.) -/
theorem exists_step_log_add_bounded_increasing {f : Nat → ℝ} {B : ℝ}
    (hf : ∀ n : Nat, |f n| ≤ B) :
    ∃ n : Nat, n % 2 = 1 ∧ 1 < n
      ∧ Real.log n + f n < Real.log (accel n) + f (accel n) := by
  have h := not_log_add_bounded_nonincreasing hf
  push Not at h
  obtain ⟨n, hodd, h1, hlt⟩ := h
  exact ⟨n, hodd, h1, hlt⟩

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.mersenne_run
#print axioms CollatzFormal.mersenne_run_maximal
#print axioms CollatzFormal.mersenne_iterate_eq
#print axioms CollatzFormal.mersenne_step_lt
#print axioms CollatzFormal.phi_iterate_le_of_step_le
#print axioms CollatzFormal.log_add_bounded_mersenne_gain
#print axioms CollatzFormal.log_add_bounded_mersenne_gain_unbounded
#print axioms CollatzFormal.not_log_add_bounded_nonincreasing
#print axioms CollatzFormal.not_log_add_bounded_strictly_decreasing
#print axioms CollatzFormal.exists_step_log_add_bounded_increasing
