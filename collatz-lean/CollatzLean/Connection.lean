/-
Track C, 29 December 2026 (extra session 2): connection between the
actual accelerated Collatz map and `cycle_bound` / `cycle_length_ge_43`
in `CycleBound.lean`.

For odd positive `x`, `3 * x + 1` is even and positive, so it factors
uniquely as `2 ^ a * y` with `a ≥ 1` and `y` odd positive.  The
accelerated map is `accel x = y` (and `accelExp x = a`), defined by
classical choice from the existence lemma; uniqueness makes the choice
immaterial.  A periodic orbit of `accel` then satisfies the hypotheses
of `cycle_bound`, giving the bound on its minimum and, under the
`2 ^ 71` hypothesis, period at least 43.

Imports: only `CollatzLean.CycleBound` (which imports specific Mathlib
modules, never all of Mathlib).  The 2-adic decomposition is proved
elementarily by strong induction, so no extra Mathlib module is needed.
-/

import CollatzLean.CycleBound

namespace CollatzFormal

/-- Every positive natural factors as `2 ^ a * y` with `y` odd.
Elementary strong induction: halve while even. -/
theorem exists_pow_two_mul_odd : ∀ n : Nat, 0 < n →
    ∃ a y : Nat, y % 2 = 1 ∧ 0 < y ∧ 2 ^ a * y = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, hodd, hn, by simp⟩
    · have hdiv : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨a, y, hyodd, hypos, hfact⟩ := ih (n / 2) hlt hdiv
      refine ⟨a + 1, y, hyodd, hypos, ?_⟩
      have h2 : 2 * (n / 2) = n := by omega
      calc 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by
            rw [Nat.pow_succ]; ring
        _ = 2 * (n / 2) := by rw [hfact]
        _ = n := h2

/-- Task 1: for every odd positive `x` there exist `a ≥ 1` and odd
positive `y` with `2 ^ a * y = 3 * x + 1`. -/
theorem exists_accel_step {x : Nat} (hxodd : x % 2 = 1) (_hxpos : 0 < x) :
    ∃ a y : Nat, 1 ≤ a ∧ y % 2 = 1 ∧ 0 < y ∧ 2 ^ a * y = 3 * x + 1 := by
  obtain ⟨a, y, hyodd, hypos, hfact⟩ :=
    exists_pow_two_mul_odd (3 * x + 1) (by omega)
  refine ⟨a, y, ?_, hyodd, hypos, hfact⟩
  -- `a = 0` would make `3 * x + 1 = y` odd, but `x` odd makes it even.
  by_contra ha
  have ha0 : a = 0 := by omega
  subst ha0
  simp at hfact
  omega

/-- Uniqueness of the 2-adic decomposition: if `2 ^ a * y = 2 ^ b * z`
with `y, z` odd, then `a = b` and `y = z`. -/
theorem pow_two_mul_odd_unique {a b y z : Nat}
    (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h : 2 ^ a * y = 2 ^ b * z) : a = b ∧ y = z := by
  -- Key step: if `a ≤ b` then `a = b` (else `y` would be even).
  have key : ∀ {a b y z : Nat}, y % 2 = 1 → 2 ^ a * y = 2 ^ b * z →
      a ≤ b → a = b := by
    intro a b y z hy h hab
    by_contra hne
    have hlt : a < b := Nat.lt_of_le_of_ne hab hne
    obtain ⟨k, hk⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    subst hk
    rw [Nat.pow_add, Nat.pow_succ] at h
    -- h : 2 ^ a * y = 2 ^ a * 2 ^ k * 2 * z, cancel `2 ^ a`.
    have hpos : 0 < 2 ^ a := Nat.pow_pos (by omega)
    have hcancel : y = 2 ^ k * 2 * z := by
      apply Nat.mul_left_cancel hpos
      calc 2 ^ a * y = 2 ^ a * (2 ^ k * 2) * z := h
        _ = 2 ^ a * (2 ^ k * 2 * z) := by ring
    have heven : ∃ t, y = 2 * t := ⟨2 ^ k * z, by rw [hcancel]; ring⟩
    omega
  have hab : a = b := by
    rcases Nat.le_total a b with hle | hle
    · exact key hy h hle
    · exact (key hz h.symm hle).symm
  subst hab
  exact ⟨rfl, Nat.mul_left_cancel (Nat.pow_pos (by omega)) h⟩

/-- Choice form of `exists_accel_step`, total in `x` (trivial pair off
the odd positive inputs), used to define the accelerated map. -/
theorem exists_accel_pair (x : Nat) :
    ∃ a y : Nat, x % 2 = 1 → 0 < x →
      1 ≤ a ∧ y % 2 = 1 ∧ 0 < y ∧ 2 ^ a * y = 3 * x + 1 := by
  by_cases hx : x % 2 = 1 ∧ 0 < x
  · obtain ⟨a, y, ha, hyodd, hypos, hfact⟩ := exists_accel_step hx.1 hx.2
    exact ⟨a, y, fun _ _ => ⟨ha, hyodd, hypos, hfact⟩⟩
  · exact ⟨0, 1, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩

/-- The exponent `a = v₂(3x + 1)` of the accelerated step at `x`
(meaningful for odd positive `x`; see `accel_spec`). -/
noncomputable def accelExp (x : Nat) : Nat :=
  Classical.choose (exists_accel_pair x)

/-- The accelerated Collatz map `T(x) = (3x + 1) / 2 ^ v₂(3x + 1)`
(meaningful for odd positive `x`; see `accel_spec`). -/
noncomputable def accel (x : Nat) : Nat :=
  Classical.choose (Classical.choose_spec (exists_accel_pair x))

/-- Defining property of `accelExp` and `accel` on odd positive inputs. -/
theorem accel_spec {x : Nat} (hxodd : x % 2 = 1) (hxpos : 0 < x) :
    1 ≤ accelExp x ∧ (accel x) % 2 = 1 ∧ 0 < accel x ∧
      2 ^ (accelExp x) * accel x = 3 * x + 1 :=
  Classical.choose_spec (Classical.choose_spec (exists_accel_pair x)) hxodd hxpos

/-- The accelerated step is the unique odd decomposition: any
`2 ^ a * y = 3 * x + 1` with `y` odd has `a = accelExp x`, `y = accel x`. -/
theorem accel_unique {x a y : Nat} (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (hy : y % 2 = 1) (h : 2 ^ a * y = 3 * x + 1) :
    a = accelExp x ∧ y = accel x := by
  obtain ⟨-, hTodd, -, hT⟩ := accel_spec hxodd hxpos
  exact pow_two_mul_odd_unique hy hTodd (by rw [h, hT])

/-- Task 2: the accelerated exponent is `1` iff `x ≡ 3 (mod 4)`,
connecting to `step_one_iff_mod4_eq_three`. -/
theorem accelExp_eq_one_iff {x : Nat} (hxodd : x % 2 = 1) (hxpos : 0 < x) :
    accelExp x = 1 ↔ x % 4 = 3 := by
  obtain ⟨-, hTodd, -, hT⟩ := accel_spec hxodd hxpos
  constructor
  · intro ha
    rw [ha] at hT
    simp at hT
    exact mod4_eq_three_of_step_one hT hTodd
  · intro hx4
    obtain ⟨y, hyodd, hstep⟩ := step_one_of_mod4_eq_three hx4
    have h : 2 ^ 1 * y = 3 * x + 1 := by simpa using hstep
    exact (accel_unique hxodd hxpos hyodd h).1.symm

/-- Task 3, payoff: a periodic orbit of the accelerated map `accel`
(all terms odd positive, `x (i + 1) = accel (x i)`, period `m ≥ 1`)
has a term in one period — its minimum, in particular — satisfying
`9 * x i ≤ 4 * m * 3 ^ m`.  This is `cycle_bound` applied with
`a i = accelExp (x i)`. -/
theorem accel_cycle_bound
    (m : Nat) (hm : 1 ≤ m) (x : Nat → Nat)
    (hxodd : ∀ i, (x i) % 2 = 1)
    (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + m) = x i) :
    ∃ i < m, 9 * x i ≤ 4 * m * 3 ^ m := by
  apply cycle_bound m hm x (fun i => accelExp (x i)) hxpos hperiod
  intro i
  obtain ⟨-, -, -, hT⟩ := accel_spec (hxodd i) (hxpos i)
  rw [hstep i]
  exact hT

/-- Task 3, conditional corollary: if additionally every term of the
orbit is at least `2 ^ 71` (the literature computation hypothesis,
not proved in Lean), the period satisfies `43 ≤ m`. -/
theorem accel_cycle_length_ge_43
    (m : Nat) (hm : 1 ≤ m) (x : Nat → Nat)
    (hxodd : ∀ i, (x i) % 2 = 1)
    (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + m) = x i)
    (hmin : ∀ i, 2 ^ 71 ≤ x i) :
    43 ≤ m := by
  apply cycle_length_ge_43 m hm x (fun i => accelExp (x i)) hxpos hperiod
  · intro i
    obtain ⟨-, -, -, hT⟩ := accel_spec (hxodd i) (hxpos i)
    rw [hstep i]
    exact hT
  · intro i _
    exact hmin i

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.exists_pow_two_mul_odd
#print axioms CollatzFormal.exists_accel_step
#print axioms CollatzFormal.pow_two_mul_odd_unique
#print axioms CollatzFormal.accel_spec
#print axioms CollatzFormal.accel_unique
#print axioms CollatzFormal.accelExp_eq_one_iff
#print axioms CollatzFormal.accel_cycle_bound
#print axioms CollatzFormal.accel_cycle_length_ge_43
