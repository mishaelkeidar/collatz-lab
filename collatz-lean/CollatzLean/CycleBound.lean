/-
Track C, 29 December 2026: formalization queue.

Imports are specific Mathlib modules only, never all of Mathlib (a full
import took 76 minutes on 29 Dec 2026).  The seven modules below are what
the proof of `cycle_bound` needs: Finset minima/products, ordered product
inequalities, Bernoulli (`one_add_mul_le_pow`), `pow_le_one₀`, and the
`linarith`/`field_simp`/`ring` tactics.

Status (29 Dec 2026, extra session):
* `cycle_bound` is PROVED below, in exactly the form specified in
  `trackC_cycle_bound_formalization.md` §5 (periodic sequences
  `x a : Nat → Nat`, conclusion `∃ i < m, 9 * x i ≤ 4 * m * 3 ^ m`,
  i.e. the bound for `x_min`, the minimum over one period), following the
  elementary proof there (Bernoulli + `(1 - u ^ 2) ^ m ≤ 1` + case split,
  no `exp`/`log`).  No `sorry`; `#print axioms` at the end of the file
  shows only the standard axioms.
* `cycle_prod_equation` is the intermediate product equation
  `2 ^ A * ∏ x = ∏ (3 * x + 1)` over one period, also proved.
* `cycle_length_ge_43` is derived from `cycle_bound` plus the exact
  numerical threshold; it is therefore proved too, modulo its explicit
  hypothesis `2 ^ 71 ≤ x i` (the literature computation, not Lean).
* The run lemmas at the end are proved with no `sorry`.
-/

import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CollatzFormal

open Finset

/-- Product equation: `2 ^ A * ∏ x = ∏ (3 * x + 1)` over one period. -/
theorem cycle_prod_equation
    (m : Nat) (x a : Nat → Nat)
    (hperiod : ∀ i, x (i + m) = x i)
    (hstep : ∀ i, 2 ^ (a i) * x (i + 1) = 3 * x i + 1) :
    2 ^ (∑ i ∈ range m, a i) * (∏ i ∈ range m, x i)
      = ∏ i ∈ range m, (3 * x i + 1) := by
  have hshift : (∏ i ∈ range m, x (i + 1)) = ∏ i ∈ range m, x i := by
    cases m with
    | zero => simp
    | succ n =>
      have hper : x (n + 1) = x 0 := by
        have h := hperiod 0
        simpa using h
      rw [prod_range_succ (fun i => x (i + 1)) n, prod_range_succ' x n, hper]
  calc 2 ^ (∑ i ∈ range m, a i) * (∏ i ∈ range m, x i)
      = (∏ i ∈ range m, 2 ^ (a i)) * (∏ i ∈ range m, x (i + 1)) := by
        rw [prod_pow_eq_pow_sum, hshift]
    _ = ∏ i ∈ range m, (2 ^ (a i) * x (i + 1)) := by
        rw [prod_mul_distrib]
    _ = ∏ i ∈ range m, (3 * x i + 1) :=
        prod_congr rfl (fun i _ => hstep i)

/-- Cycle bound.  If `x` is a positive `m`-periodic sequence and each step
satisfies `2 ^ (a i) * x (i + 1) = 3 * x i + 1`, then some term in one period
(the minimum `x_min`, in particular) satisfies `9 * x i ≤ 4 * m * 3 ^ m`.

No oddness of `x i` and no `1 ≤ a i` are assumed: the mathematical proof
in `trackC_cycle_bound_formalization.md` §1 does not need them.  The proof
follows that file: product equation, `2 ^ A ≥ 3 ^ m + 1`, the scaled
product inequality `X ^ m * (3 ^ m + 1) ≤ (3 * X + 1) ^ m` for the minimum
`X`, then Bernoulli plus `(1 - u ^ 2) ^ m ≤ 1` in `ℚ` (no `exp`/`log`). -/
theorem cycle_bound
    (m : Nat) (hm : 1 ≤ m)
    (x a : Nat → Nat)
    (hx : ∀ i, 0 < x i)
    (hperiod : ∀ i, x (i + m) = x i)
    (hstep : ∀ i, 2 ^ (a i) * x (i + 1) = 3 * x i + 1) :
    ∃ i < m, 9 * x i ≤ 4 * m * 3 ^ m := by
  -- Minimizer in one period.
  obtain ⟨i₀, hi₀mem, hmin⟩ :=
    Finset.exists_min_image (range m) x ⟨0, mem_range.mpr hm⟩
  have hi₀ : i₀ < m := mem_range.mp hi₀mem
  refine ⟨i₀, hi₀, ?_⟩
  set X := x i₀ with hXdef
  have hXpos : 0 < X := hx i₀
  have hXle : ∀ i ∈ range m, X ≤ x i := fun i hi => hmin i hi
  have h3m : 3 ≤ 3 ^ m := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  -- Case 1: `3 * X ≤ m`, then the bound is crude.
  by_cases hcase : 3 * X ≤ m
  · have h1 : 9 * X ≤ 3 * m := by omega
    have h2 : 3 * m ≤ 4 * m * 3 ^ m := by
      have : m * 3 ≤ m * 3 ^ m := Nat.mul_le_mul_left m h3m
      nlinarith [this]
    omega
  -- Case 2: `m < 3 * X`.
  replace hcase : m < 3 * X := by omega
  -- Product equation and positivity of `P = ∏ x`.
  set P := ∏ i ∈ range m, x i with hPdef
  have hPpos : 0 < P :=
    Finset.prod_pos (fun i _ => hx i)
  have hprod := cycle_prod_equation m x a hperiod hstep
  -- Strict lower bound: `3 ^ m * P < ∏ (3 * x i + 1)`.
  have hlower : 3 ^ m * P < ∏ i ∈ range m, (3 * x i + 1) := by
    have hlt : (∏ i ∈ range m, (3 * x i)) < ∏ i ∈ range m, (3 * x i + 1) := by
      apply Finset.prod_lt_prod₀
      · intro i _
        have := hx i
        omega
      · intro i _
        omega
      · exact ⟨0, mem_range.mpr hm, by have := hx 0; omega⟩
    have heq : (∏ i ∈ range m, (3 * x i)) = 3 ^ m * P := by
      rw [prod_mul_distrib, prod_const, card_range]
    omega
  -- Hence `3 ^ m < 2 ^ A`, so `3 ^ m + 1 ≤ 2 ^ A`.
  have hA : 3 ^ m + 1 ≤ 2 ^ (∑ i ∈ range m, a i) := by
    have hlt : 3 ^ m * P < 2 ^ (∑ i ∈ range m, a i) * P := by
      rw [hprod]; exact hlower
    have : 3 ^ m < 2 ^ (∑ i ∈ range m, a i) :=
      Nat.lt_of_mul_lt_mul_right hlt
    omega
  -- Upper bound scaled by `X ^ m`: each `X * (3 * x i + 1) ≤ x i * (3 * X + 1)`.
  have hupper : X ^ m * (∏ i ∈ range m, (3 * x i + 1)) ≤ P * (3 * X + 1) ^ m := by
    have hle : (∏ i ∈ range m, (X * (3 * x i + 1)))
        ≤ ∏ i ∈ range m, (x i * (3 * X + 1)) := by
      apply Finset.prod_le_prod₀
      · intro i _; exact Nat.zero_le _
      · intro i hi
        have hXi : X ≤ x i := hXle i hi
        nlinarith [hXi]
    have heq1 : (∏ i ∈ range m, (X * (3 * x i + 1)))
        = X ^ m * (∏ i ∈ range m, (3 * x i + 1)) := by
      rw [prod_mul_distrib, prod_const, card_range]
    have heq2 : (∏ i ∈ range m, (x i * (3 * X + 1)))
        = P * (3 * X + 1) ^ m := by
      rw [prod_mul_distrib, prod_const, card_range]
    omega
  -- Combine: `X ^ m * (3 ^ m + 1) ≤ (3 * X + 1) ^ m` (cancel `P`).
  have hkeyNat : X ^ m * (3 ^ m + 1) ≤ (3 * X + 1) ^ m := by
    have step1 : X ^ m * ((3 ^ m + 1) * P) ≤ P * (3 * X + 1) ^ m := by
      have h1 : (3 ^ m + 1) * P ≤ ∏ i ∈ range m, (3 * x i + 1) := by
        rw [← hprod]
        exact Nat.mul_le_mul_right P hA
      calc X ^ m * ((3 ^ m + 1) * P)
          ≤ X ^ m * (∏ i ∈ range m, (3 * x i + 1)) :=
            Nat.mul_le_mul_left _ h1
        _ ≤ P * (3 * X + 1) ^ m := hupper
    have step2 : P * (X ^ m * (3 ^ m + 1)) ≤ P * (3 * X + 1) ^ m := by
      have : P * (X ^ m * (3 ^ m + 1)) = X ^ m * ((3 ^ m + 1) * P) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left step2 hPpos
  -- Pass to ℚ.  Set `u = 1 / (3 * X)`, `T = 3 ^ m`.
  have hXq : (0 : ℚ) < X := by exact_mod_cast hXpos
  set u : ℚ := 1 / (3 * X) with hudef
  have hupos : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hudef]
    rw [div_le_one₀ (by positivity : (0 : ℚ) < 3 * X)]
    have : (1 : ℚ) ≤ X := by exact_mod_cast hXpos
    linarith
  -- Key inequality in ℚ: `3 ^ m + 1 ≤ 3 ^ m * (1 + u) ^ m`.
  have hkey : (3 : ℚ) ^ m + 1 ≤ (3 : ℚ) ^ m * (1 + u) ^ m := by
    have hcast : (X : ℚ) ^ m * ((3 : ℚ) ^ m + 1) ≤ ((3 * X + 1 : Nat) : ℚ) ^ m := by
      have h := hkeyNat
      have h2 : ((X ^ m * (3 ^ m + 1) : Nat) : ℚ)
          ≤ (((3 * X + 1) ^ m : Nat) : ℚ) := by exact_mod_cast h
      push_cast at h2
      have hRHS : ((3 * X + 1 : Nat) : ℚ) = 3 * (X : ℚ) + 1 := by
        push_cast
        ring
      rw [hRHS]
      exact h2
    have hfactor : ((3 * X + 1 : Nat) : ℚ) ^ m
        = (X : ℚ) ^ m * ((3 : ℚ) ^ m * (1 + u) ^ m) := by
      have hbase : ((3 * X + 1 : Nat) : ℚ) = (3 * X : ℚ) * (1 + u) := by
        rw [hudef]
        push_cast
        field_simp
      rw [hbase, mul_pow, mul_pow]
      ring
    rw [hfactor] at hcast
    have hXm : (0 : ℚ) < (X : ℚ) ^ m := pow_pos hXq m
    exact le_of_mul_le_mul_left hcast hXm
  -- Bernoulli: `1 - m * u ≤ (1 - u) ^ m`, and `1 - m * u ≥ 0`.
  have hmu : (0 : ℚ) ≤ 1 - m * u := by
    rw [hudef]
    have hmX : (m : ℚ) < 3 * X := by exact_mod_cast hcase
    have h3X : (0 : ℚ) < 3 * X := by positivity
    rw [sub_nonneg, mul_one_div, div_le_one₀ h3X]
    exact hmX.le
  have hbern : 1 - m * u ≤ (1 - u) ^ m := by
    have h := one_add_mul_le_pow (a := (-u : ℚ)) (by linarith [hu1]) m
    -- h : 1 + ↑m * -u ≤ (1 + -u) ^ m
    have e1 : (1 : ℚ) + m * (-u) = 1 - m * u := by ring
    have e2 : (1 : ℚ) + (-u) = 1 - u := by ring
    rw [e1, e2] at h
    exact h
  -- `(1 - m * u) * (1 + u) ^ m ≤ (1 - u ^ 2) ^ m ≤ 1`.
  have hprod_le : (1 - m * u) * (1 + u) ^ m ≤ 1 := by
    calc (1 - m * u) * (1 + u) ^ m
        ≤ (1 - u) ^ m * (1 + u) ^ m :=
          mul_le_mul_of_nonneg_right hbern (pow_nonneg (by linarith [hupos.le]) m)
      _ = (1 - u ^ 2) ^ m := by
          rw [← mul_pow]
          congr 1
          ring
      _ ≤ 1 := by
          apply pow_le_one₀
          · nlinarith [hu1, hupos.le, sq_nonneg u]
          · nlinarith [sq_nonneg u]
  -- Combine: `(1 - m * u) * (3 ^ m + 1) ≤ 3 ^ m`.
  have hTpos : (0 : ℚ) < (3 : ℚ) ^ m := by positivity
  have hcomb : (1 - m * u) * ((3 : ℚ) ^ m + 1) ≤ (3 : ℚ) ^ m := by
    have step1 : (1 - m * u) * ((3 : ℚ) ^ m + 1)
        ≤ (1 - m * u) * ((3 : ℚ) ^ m * (1 + u) ^ m) :=
      mul_le_mul_of_nonneg_left hkey hmu
    have step2 : (1 - m * u) * ((3 : ℚ) ^ m * (1 + u) ^ m)
        = (3 : ℚ) ^ m * ((1 - m * u) * (1 + u) ^ m) := by ring
    have step3 : (3 : ℚ) ^ m * ((1 - m * u) * (1 + u) ^ m) ≤ (3 : ℚ) ^ m * 1 :=
      mul_le_mul_of_nonneg_left hprod_le hTpos.le
    linarith [step1, step2 ▸ step3]
  -- Hence `1 ≤ m * u * (3 ^ m + 1)`, i.e. `3 * X ≤ m * (3 ^ m + 1)` in ℚ.
  have hfinalQ : 3 * (X : ℚ) ≤ m * ((3 : ℚ) ^ m + 1) := by
    have hexpand : (1 - m * u) * ((3 : ℚ) ^ m + 1)
        = ((3 : ℚ) ^ m + 1) - m * u * ((3 : ℚ) ^ m + 1) := by ring
    rw [hexpand] at hcomb
    have h1 : (1 : ℚ) ≤ m * u * ((3 : ℚ) ^ m + 1) := by linarith
    have heq : m * u * ((3 : ℚ) ^ m + 1)
        = (m * ((3 : ℚ) ^ m + 1)) / (3 * X) := by
      rw [hudef]
      field_simp
    rw [heq] at h1
    have h3X : (0 : ℚ) < 3 * X := by positivity
    have := (le_div_iff₀ h3X).mp h1
    linarith [this]
  -- Back to Nat and close.
  have hfinalNat : 3 * X ≤ m * (3 ^ m + 1) := by
    have h := hfinalQ
    have h2 : ((3 * X : Nat) : ℚ) ≤ ((m * (3 ^ m + 1) : Nat) : ℚ) := by
      push_cast
      exact h
    exact_mod_cast h2
  have hmul : m * 3 ≤ m * 3 ^ m := Nat.mul_le_mul_left m h3m
  have e1 : 3 * (m * (3 ^ m + 1)) = 3 * (m * 3 ^ m) + 3 * m := by ring
  have e2 : 4 * m * 3 ^ m = 4 * (m * 3 ^ m) := by ring
  have h9 : 9 * X ≤ 3 * (m * (3 ^ m + 1)) := by
    have := Nat.mul_le_mul_left 3 hfinalNat
    omega
  omega

/-- Exact numerical threshold behind the conditional corollary `m ≥ 43`:
`4 * 42 * 3 ^ 42 < 9 * 2 ^ 71 ≤ 4 * 43 * 3 ^ 43`.
Proved by `decide` on `Nat` literals (no Mathlib `norm_num` needed). -/
theorem threshold_42_43 :
    4 * 42 * 3 ^ 42 < 9 * 2 ^ 71 ∧ 9 * 2 ^ 71 ≤ 4 * 43 * 3 ^ 43 := by
  decide

/-- Monotonicity of `m ↦ 4 * m * 3 ^ m` up to the threshold, in the form
needed below: if `m ≤ 42` then `4 * m * 3 ^ m ≤ 4 * 42 * 3 ^ 42`. -/
theorem bound_mono_le_42 {m : Nat} (hm : m ≤ 42) :
    4 * m * 3 ^ m ≤ 4 * 42 * 3 ^ 42 := by
  have hpow : 3 ^ m ≤ 3 ^ 42 := Nat.pow_le_pow_right (by omega) hm
  have h1 : 4 * m * 3 ^ m ≤ 4 * 42 * 3 ^ m :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 4 * 42 * 3 ^ m ≤ 4 * 42 * 3 ^ 42 :=
    Nat.mul_le_mul_left _ hpow
  exact Nat.le_trans h1 h2

/-- Conditional corollary: under the extra hypothesis `2 ^ 71 ≤ x i`
for all `i < m` (this is where the literature computation below `2 ^ 71`
would enter; Lean does not prove it), any such cycle has `43 ≤ m`.

This derivation is complete and `cycle_bound` is proved above, so this
theorem is fully proved modulo the stated hypothesis `hmin`. -/
theorem cycle_length_ge_43
    (m : Nat) (hm : 1 ≤ m) (x a : Nat → Nat)
    (hx : ∀ i, 0 < x i)
    (hperiod : ∀ i, x (i + m) = x i)
    (hstep : ∀ i, 2 ^ (a i) * x (i + 1) = 3 * x i + 1)
    (hmin : ∀ i < m, 2 ^ 71 ≤ x i) :
    43 ≤ m := by
  obtain ⟨i, hi, hbound⟩ := cycle_bound m hm x a hx hperiod hstep
  cases Nat.lt_or_ge m 43 with
  | inl hlt =>
    have hm42 : m ≤ 42 := by omega
    have h9 : 9 * 2 ^ 71 ≤ 9 * x i := Nat.mul_le_mul_left 9 (hmin i hi)
    have hmono := bound_mono_le_42 hm42
    have hthresh := threshold_42_43.1
    omega
  | inr hge => exact hge

/-! ## Small run lemmas (proved, no `sorry`)

Journal track B: a step of the accelerated map has `a i = 1`, i.e.
`v2 (3 * x + 1) = 1`, iff `x ≡ 3 (mod 4)`, and then
`x' + 1 = 3 * (x + 1) / 2`.  Without defining `v2`, "`v2 (3 * x + 1) = 1`
and `x' = (3 * x + 1) / 2`" is exactly: `2 * x' = 3 * x + 1` with `x'`
odd.  The lemmas below use that formulation, so they need no `v2`. -/

/-- If `a = 1` step: `2 * y = 3 * x + 1` with `y` odd, then `x ≡ 3 (mod 4)`.
(`x` odd is not needed as a hypothesis; it follows.) -/
theorem mod4_eq_three_of_step_one {x y : Nat}
    (hstep : 2 * y = 3 * x + 1) (hy : y % 2 = 1) :
    x % 4 = 3 := by
  omega

/-- Converse: if `x ≡ 3 (mod 4)`, the `a = 1` step lands on an odd `y`
with `2 * y = 3 * x + 1`. -/
theorem step_one_of_mod4_eq_three {x : Nat} (hx : x % 4 = 3) :
    ∃ y, y % 2 = 1 ∧ 2 * y = 3 * x + 1 := by
  refine ⟨(3 * x + 1) / 2, by omega, by omega⟩

/-- Combined characterization of an `a = 1` (rising) step. -/
theorem step_one_iff_mod4_eq_three {x : Nat} :
    (∃ y, y % 2 = 1 ∧ 2 * y = 3 * x + 1) ↔ x % 4 = 3 := by
  constructor
  · rintro ⟨y, hy, hstep⟩
    exact mod4_eq_three_of_step_one hstep hy
  · exact step_one_of_mod4_eq_three

/-- The journal's identity `x' + 1 = 3 * (x + 1) / 2` for an `a = 1` step,
in division-free form: `2 * (y + 1) = 3 * (x + 1)`.  This is the identity
behind `v2 (x' + 1) = v2 (x + 1) - 1` in the run characterization. -/
theorem succ_step_one {x y : Nat} (hstep : 2 * y = 3 * x + 1) :
    2 * (y + 1) = 3 * (x + 1) := by
  omega

/-- Iterated form: `t` consecutive `a = 1` steps, given as a sequence
`x : Nat → Nat` with `2 * x (i + 1) = 3 * x i + 1` for `i < t`, satisfy
`2 ^ t * (x t + 1) = 3 ^ t * (x 0 + 1)`, i.e. `x t + 1 = (3/2)^t * (x 0 + 1)`
in division-free form.  This is the closed form of a run from track B. -/
theorem run_closed_form (x : Nat → Nat) :
    ∀ t : Nat, (∀ i < t, 2 * x (i + 1) = 3 * x i + 1) →
      2 ^ t * (x t + 1) = 3 ^ t * (x 0 + 1) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro hsteps
    have hprev := ih (fun i hi => hsteps i (Nat.lt_succ_of_lt hi))
    have hlast := hsteps t (Nat.lt_succ_self t)
    have hsucc : 2 * (x (t + 1) + 1) = 3 * (x t + 1) := succ_step_one hlast
    calc 2 ^ (t + 1) * (x (t + 1) + 1)
        = 2 ^ t * (2 * (x (t + 1) + 1)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ = 2 ^ t * (3 * (x t + 1)) := by rw [hsucc]
      _ = 3 * (2 ^ t * (x t + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ t) 3, Nat.mul_assoc]
      _ = 3 * (3 ^ t * (x 0 + 1)) := by rw [hprev]
      _ = 3 ^ (t + 1) * (x 0 + 1) := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ t)]

end CollatzFormal

-- Axiom audit: everything should depend only on the standard axioms
-- (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx`.
#print axioms CollatzFormal.threshold_42_43
#print axioms CollatzFormal.mod4_eq_three_of_step_one
#print axioms CollatzFormal.step_one_iff_mod4_eq_three
#print axioms CollatzFormal.succ_step_one
#print axioms CollatzFormal.run_closed_form
#print axioms CollatzFormal.cycle_prod_equation
#print axioms CollatzFormal.cycle_bound
#print axioms CollatzFormal.cycle_length_ge_43
