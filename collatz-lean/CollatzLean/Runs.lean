/-
Track C, 29 December 2026 (extra session 3): sanity check of the trivial
cycle against `accel_cycle_bound` / `accel_cycle_length_ge_43`, and run
constraints in terms of `accelExp` / `accel` from `Connection.lean`.

A "run of length `t`" from odd positive `x` is
`∀ i < t, accelExp (accel^[i] x) = 1`, i.e. the first `t` accelerated
steps all have exponent `1` (equivalently, by `accelExp_eq_one_iff`,
each `accel^[i] x ≡ 3 (mod 4)`).  Results:

* `accel_run_closed_form`: `2 ^ t * (accel^[t] x + 1) = 3 ^ t * (x + 1)`,
  the journal's `x_t + 1 = (3/2)^t * (x + 1)` in division-free form,
  derived from `run_closed_form` in `CycleBound.lean`.
* `accel_run_iff_dvd`: a run of length `t` occurs iff
  `2 ^ (t + 1) ∣ x + 1` (track B's characterization `v2 (x + 1) ≥ t + 1`,
  stated without defining `v2`).
* Corollaries: `2 ^ (t + 1) ≤ x + 1` for a run of length `t`, and a
  maximal run is followed by a step with exponent at least `2`.

Imports: only `CollatzLean.Connection` (which imports specific Mathlib
modules, never all of Mathlib).
-/

import CollatzLean.Connection

namespace CollatzFormal

/-! ## Sanity check: the trivial cycle `1 → 1` -/

/-- The trivial cycle has exponent `2`: `2 ^ 2 * 1 = 3 * 1 + 1`. -/
theorem accelExp_one : accelExp 1 = 2 :=
  (accel_unique (x := 1) (a := 2) (y := 1)
    (by decide) (by decide) (by decide) (by decide)).1.symm

/-- The trivial cycle is a fixed point of the accelerated map. -/
theorem accel_one : accel 1 = 1 :=
  (accel_unique (x := 1) (a := 2) (y := 1)
    (by decide) (by decide) (by decide) (by decide)).2.symm

/-- The constant orbit `x i = 1` with period `m = 1` satisfies the
hypotheses of `accel_cycle_bound`, and its conclusion is the expected
`9 * 1 ≤ 4 * 1 * 3 ^ 1`.  So the bound is consistent with (not vacuous
on, and not contradicted by) the one cycle that certainly exists. -/
theorem trivial_cycle_bound :
    ∃ i < 1, 9 * 1 ≤ 4 * 1 * 3 ^ 1 :=
  accel_cycle_bound 1 (le_refl 1) (fun _ => 1)
    (fun _ => by decide) (fun _ => by decide)
    (fun _ => accel_one.symm) (fun _ => rfl)

/-- The bound at the trivial cycle holds with slack: `9 < 12`. -/
theorem trivial_cycle_bound_strict : 9 * 1 < 4 * 1 * 3 ^ 1 := by decide

/-- The trivial cycle does not satisfy the `2 ^ 71` hypothesis of
`accel_cycle_length_ge_43`, so that corollary (correctly) does not
apply to it and does not force the false `43 ≤ 1`. -/
theorem trivial_cycle_not_ge_pow71 :
    ¬ ∀ i, 2 ^ 71 ≤ (fun _ : Nat => 1) i := by
  intro h
  have h0 : 2 ^ 71 ≤ 1 := h 0
  have hlt : (1 : Nat) < 2 ^ 71 := by decide
  omega

/-! ## Iterates of the accelerated map -/

/-- One accelerated step from an odd positive input lands on an odd
positive output. -/
theorem accel_odd_pos {x : Nat} (hxodd : x % 2 = 1) (hxpos : 0 < x) :
    (accel x) % 2 = 1 ∧ 0 < accel x :=
  ⟨(accel_spec hxodd hxpos).2.1, (accel_spec hxodd hxpos).2.2.1⟩

/-- Every iterate of the accelerated map from an odd positive input is
odd positive, so `accel_spec` / `accelExp_eq_one_iff` apply at each step. -/
theorem accel_iterate_odd_pos {x : Nat} (hxodd : x % 2 = 1) (hxpos : 0 < x) :
    ∀ t : Nat, (accel^[t] x) % 2 = 1 ∧ 0 < accel^[t] x := by
  intro t
  induction t with
  | zero => simpa using ⟨hxodd, hxpos⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact accel_odd_pos ih.1 ih.2

/-- An exponent-`1` step in the form used by the run lemmas of
`CycleBound.lean`: `2 * accel x = 3 * x + 1`. -/
theorem two_mul_accel_of_accelExp_eq_one {x : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x) (ha : accelExp x = 1) :
    2 * accel x = 3 * x + 1 := by
  have h := (accel_spec hxodd hxpos).2.2.2
  rw [ha] at h
  simpa using h

/-! ## Runs: closed form and divisibility characterization -/

/-- Closed form of a run, in `accel` terms: if the first `t` accelerated
steps from odd positive `x` all have exponent `1`, then
`2 ^ t * (accel^[t] x + 1) = 3 ^ t * (x + 1)`. -/
theorem accel_run_closed_form {x : Nat} (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (t : Nat) (hrun : ∀ i < t, accelExp (accel^[i] x) = 1) :
    2 ^ t * (accel^[t] x + 1) = 3 ^ t * (x + 1) := by
  have h := run_closed_form (fun i => accel^[i] x) t (by
    intro i hi
    show 2 * accel^[i + 1] x = 3 * accel^[i] x + 1
    rw [Function.iterate_succ_apply']
    have hoddpos := accel_iterate_odd_pos hxodd hxpos i
    exact two_mul_accel_of_accelExp_eq_one hoddpos.1 hoddpos.2 (hrun i hi))
  simpa using h

/-- Elementary Euclid step for powers of two against a factor `3`:
if `3 * X = 2 ^ s * k` then `2 ^ s ∣ X`.  (Parity induction; avoids
importing coprimality machinery.) -/
theorem pow_two_dvd_of_three_mul_eq {s X k : Nat}
    (h : 3 * X = 2 ^ s * k) : 2 ^ s ∣ X := by
  induction s generalizing X k with
  | zero => simp
  | succ s ih =>
    have he : 2 ^ (s + 1) * k = 2 * (2 ^ s * k) := by
      rw [Nat.pow_succ]; ring
    have hXeven : ∃ X', X = 2 * X' := ⟨X / 2, by omega⟩
    obtain ⟨X', rfl⟩ := hXeven
    have h' : 3 * X' = 2 ^ s * k := by omega
    obtain ⟨m, hm⟩ := ih h'
    exact ⟨m, by rw [hm, Nat.pow_succ]; ring⟩

/-- Run characterization (track B): for odd positive `x`, the first `t`
accelerated steps all have exponent `1` iff `2 ^ (t + 1) ∣ x + 1`.
This is `v2 (x + 1) ≥ t + 1` without defining `v2`; in particular the
maximal run length from `x` is `v2 (x + 1) - 1`. -/
theorem accel_run_iff_dvd : ∀ (t x : Nat), x % 2 = 1 → 0 < x →
    ((∀ i < t, accelExp (accel^[i] x) = 1) ↔ 2 ^ (t + 1) ∣ x + 1) := by
  intro t
  induction t with
  | zero =>
    intro x hxodd _hxpos
    constructor
    · intro _
      exact ⟨(x + 1) / 2, by show x + 1 = 2 * ((x + 1) / 2); omega⟩
    · intro _ i hi
      omega
  | succ t ih =>
    intro x hxodd hxpos
    have hacc := accel_odd_pos hxodd hxpos
    constructor
    · -- Run of length `t + 1` from `x` = exponent-`1` step, then a run
      -- of length `t` from `accel x`.
      intro hrun
      have ha0 : accelExp x = 1 := by
        have h := hrun 0 (Nat.succ_pos t)
        simpa using h
      have hrun' : ∀ i < t, accelExp (accel^[i] (accel x)) = 1 := by
        intro i hi
        have h := hrun (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at h
      have hdvd : 2 ^ (t + 1) ∣ accel x + 1 :=
        (ih (accel x) hacc.1 hacc.2).mp hrun'
      obtain ⟨k, hk⟩ := hdvd
      have hstep : 2 * accel x = 3 * x + 1 :=
        two_mul_accel_of_accelExp_eq_one hxodd hxpos ha0
      have he : 2 ^ (t + 1 + 1) * k = 2 * (2 ^ (t + 1) * k) := by
        rw [Nat.pow_succ]; ring
      have h3 : 3 * (x + 1) = 2 ^ (t + 1 + 1) * k := by omega
      exact pow_two_dvd_of_three_mul_eq h3
    · -- Conversely, `2 ^ (t + 2) ∣ x + 1` forces `x ≡ 3 (mod 4)`
      -- (exponent `1`) and `2 ^ (t + 1) ∣ accel x + 1`.
      intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      have he4 : 2 ^ (t + 1 + 1) * k = 4 * (2 ^ t * k) := by
        rw [show t + 1 + 1 = t + 2 from rfl, Nat.pow_add]
        ring
      have hx4 : x % 4 = 3 := by omega
      have ha0 : accelExp x = 1 :=
        (accelExp_eq_one_iff hxodd hxpos).mpr hx4
      have hstep : 2 * accel x = 3 * x + 1 :=
        two_mul_accel_of_accelExp_eq_one hxodd hxpos ha0
      have hdvd' : 2 ^ (t + 1) ∣ accel x + 1 := by
        refine ⟨3 * k, ?_⟩
        have h2 : 2 * (accel x + 1) = 2 * (2 ^ (t + 1) * (3 * k)) := by
          calc 2 * (accel x + 1) = 3 * (x + 1) := succ_step_one hstep
            _ = 3 * (2 ^ (t + 1 + 1) * k) := by rw [hk]
            _ = 2 * (2 ^ (t + 1) * (3 * k)) := by
                  rw [Nat.pow_succ]; ring
        omega
      have hrun' : ∀ i < t, accelExp (accel^[i] (accel x)) = 1 :=
        (ih (accel x) hacc.1 hacc.2).mpr hdvd'
      intro i hi
      cases i with
      | zero => simpa using ha0
      | succ i =>
        have h := hrun' i (by omega)
        rwa [Function.iterate_succ_apply]

/-- A run of length `t` from `x` forces `2 ^ (t + 1) ≤ x + 1`
(i.e. `t ≤ log2 (x + 1) - 1`): long runs need large starting values. -/
theorem accel_run_pow_le {x t : Nat} (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (hrun : ∀ i < t, accelExp (accel^[i] x) = 1) :
    2 ^ (t + 1) ≤ x + 1 :=
  Nat.le_of_dvd (by omega) ((accel_run_iff_dvd t x hxodd hxpos).mp hrun)

/-- The step ending a maximal run has exponent at least `2`: if the
first `t` steps have exponent `1` but `2 ^ (t + 2) ∤ x + 1`, then
`2 ≤ accelExp (accel^[t] x)`. -/
theorem accelExp_after_run_ge_two {x t : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (hrun : ∀ i < t, accelExp (accel^[i] x) = 1)
    (hmax : ¬ 2 ^ (t + 2) ∣ x + 1) :
    2 ≤ accelExp (accel^[t] x) := by
  have hoddpos := accel_iterate_odd_pos hxodd hxpos t
  have hge : 1 ≤ accelExp (accel^[t] x) := (accel_spec hoddpos.1 hoddpos.2).1
  by_contra hlt
  have heq : accelExp (accel^[t] x) = 1 := by omega
  have hrun1 : ∀ i < t + 1, accelExp (accel^[i] x) = 1 := by
    intro i hi
    by_cases hit : i < t
    · exact hrun i hit
    · have hit' : i = t := by omega
      subst hit'
      exact heq
  have hdvd := (accel_run_iff_dvd (t + 1) x hxodd hxpos).mp hrun1
  exact hmax hdvd

/-! ## Concrete sanity example: the maximal run from `7`

`7 → 11 → 17 → 13`: exponents `1, 1, 2`, so the run from `7` has
maximal length `2`, matching `2 ^ 3 ∣ 7 + 1` but `2 ^ 4 ∤ 7 + 1`.
Values are proved via `accel_unique`, since `accel` / `accelExp` are
noncomputable (classical choice). -/

theorem accelExp_seven : accelExp 7 = 1 :=
  (accel_unique (x := 7) (a := 1) (y := 11)
    (by decide) (by decide) (by decide) (by decide)).1.symm

theorem accel_seven : accel 7 = 11 :=
  (accel_unique (x := 7) (a := 1) (y := 11)
    (by decide) (by decide) (by decide) (by decide)).2.symm

theorem accelExp_eleven : accelExp 11 = 1 :=
  (accel_unique (x := 11) (a := 1) (y := 17)
    (by decide) (by decide) (by decide) (by decide)).1.symm

theorem accel_eleven : accel 11 = 17 :=
  (accel_unique (x := 11) (a := 1) (y := 17)
    (by decide) (by decide) (by decide) (by decide)).2.symm

theorem accelExp_seventeen : accelExp 17 = 2 :=
  (accel_unique (x := 17) (a := 2) (y := 13)
    (by decide) (by decide) (by decide) (by decide)).1.symm

theorem accel_seventeen : accel 17 = 13 :=
  (accel_unique (x := 17) (a := 2) (y := 13)
    (by decide) (by decide) (by decide) (by decide)).2.symm

/-- The run from `7` has length `2`, lands on `17`, satisfies the closed
form `2 ^ 2 * (17 + 1) = 3 ^ 2 * (7 + 1)`, and is maximal:
`2 ^ 3 ∣ 7 + 1`, `2 ^ 4 ∤ 7 + 1`, next exponent `2`. -/
theorem seven_run_two :
    (∀ i < 2, accelExp (accel^[i] 7) = 1)
      ∧ accel^[2] 7 = 17
      ∧ 2 ^ 2 * (accel^[2] 7 + 1) = 3 ^ 2 * (7 + 1)
      ∧ 2 ^ (2 + 1) ∣ 7 + 1
      ∧ ¬ 2 ^ (2 + 2) ∣ 7 + 1
      ∧ 2 ≤ accelExp (accel^[2] 7) := by
  have hrun : ∀ i < 2, accelExp (accel^[i] 7) = 1 := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · simpa using accelExp_seven
    · rw [Function.iterate_one, accel_seven]
      exact accelExp_eleven
  have hland : accel^[2] 7 = 17 := by
    rw [Function.iterate_succ_apply, Function.iterate_one,
      accel_seven, accel_eleven]
  refine ⟨hrun, hland, ?_, ?_, by decide, ?_⟩
  · exact accel_run_closed_form (by decide) (by decide) 2 hrun
  · exact (accel_run_iff_dvd 2 7 (by decide) (by decide)).mp hrun
  · exact accelExp_after_run_ge_two (by decide) (by decide) hrun (by decide)

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.accelExp_one
#print axioms CollatzFormal.accel_one
#print axioms CollatzFormal.trivial_cycle_bound
#print axioms CollatzFormal.trivial_cycle_not_ge_pow71
#print axioms CollatzFormal.accel_iterate_odd_pos
#print axioms CollatzFormal.accel_run_closed_form
#print axioms CollatzFormal.accel_run_iff_dvd
#print axioms CollatzFormal.accel_run_pow_le
#print axioms CollatzFormal.accelExp_after_run_ge_two
#print axioms CollatzFormal.seven_run_two
