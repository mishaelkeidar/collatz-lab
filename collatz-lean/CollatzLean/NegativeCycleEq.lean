/-
Track C, 29 December 2026 (14:00 session): the negative cycle equation
and the analogue of the cycle bound, formalized.

Journal background (extra session 10, track B): for a cycle of the
accelerated map on odd integers `x_0, ..., x_{m-1}` with exponents
`a_i` (i.e. `2 ^ a_i * x_{i+1} = 3 * x_i + 1` cyclically) and
`A = a_0 + ... + a_{m-1}`, composing the affine steps gives

    x_0 * (2 ^ A - 3 ^ m) = C > 0,

where `C` depends only on the exponents.  Hence
`sign x_0 = sign (2 ^ A - 3 ^ m)`: positive cycles need `2 ^ A > 3 ^ m`
and negative cycles need `2 ^ A < 3 ^ m`.  Moreover, for a negative
cycle, `min |x_i| ≤ m * 3 ^ (m - 1)`.

Formalization choices, mirroring `CycleBound.lean`: periodic sequences
`x : Nat → Int`, `a : Nat → Nat` instead of `Fin m` indexing.  Oddness
of the `x i` and `1 ≤ a i` are *not* assumed: the equation, the sign
conclusion, and the bound do not need them (only negativity enters the
bound).  `C` is defined by the recursion coming from composing the
steps, and its closed form
`C = ∑ j ∈ range m, 3 ^ (m - 1 - j) * 2 ^ (a_0 + ... + a_{j-1})`
is proved as `cycleC_eq_sum`.

Imports: specific Mathlib modules only, never all of Mathlib.
-/

import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace CollatzFormal

open Finset

/-- Prefix sum of exponents: `accelPrefix a k = a 0 + ... + a (k-1)`.
For a cycle of length `m`, `accelPrefix a m` is the `A` of the journal. -/
def accelPrefix (a : Nat → Nat) (k : Nat) : Nat :=
  ∑ i ∈ range k, a i

/-- The constant term from composing `k` accelerated steps:
`2 ^ (accelPrefix a k) * x k = 3 ^ k * x 0 + cycleC a k`.
Recursion: one more step replaces `C` by `3 * C + 2 ^ (accelPrefix a k)`. -/
def cycleC (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 3 * cycleC a k + 2 ^ accelPrefix a k

/-- `C` is positive as soon as at least one step is composed. -/
theorem cycleC_pos {a : Nat → Nat} {k : Nat} (hk : 0 < k) :
    0 < cycleC a k := by
  cases k with
  | zero => omega
  | succ k =>
    have h : 0 < 2 ^ accelPrefix a k := pow_pos (by omega) _
    simp only [cycleC]
    omega

/-- Closed form of `C`, as in the journal:
`cycleC a m = ∑ j ∈ range m, 3 ^ (m - 1 - j) * 2 ^ (a_0 + ... + a_{j-1})`. -/
theorem cycleC_eq_sum (a : Nat → Nat) (m : Nat) :
    cycleC a m
      = ∑ j ∈ range m, 3 ^ (m - 1 - j) * 2 ^ accelPrefix a j := by
  induction m with
  | zero => simp [cycleC]
  | succ m ih =>
    have hsum : (∑ j ∈ range m, 3 ^ (m + 1 - 1 - j) * 2 ^ accelPrefix a j)
        = 3 * ∑ j ∈ range m, 3 ^ (m - 1 - j) * 2 ^ accelPrefix a j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < m := mem_range.mp hj
      have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [sum_range_succ, hsum, ← ih]
    simp only [cycleC]
    have hlast : 3 ^ (m + 1 - 1 - m) * 2 ^ accelPrefix a m
        = 2 ^ accelPrefix a m := by
      have : m + 1 - 1 - m = 0 := by omega
      rw [this]
      simp
    rw [hlast]

/-- Affine composition of `k` accelerated steps, division-free:
`2 ^ (accelPrefix a k) * x k = 3 ^ k * x 0 + cycleC a k`. -/
theorem accel_affine (x : Nat → Int) (a : Nat → Nat) :
    ∀ k : Nat, (∀ i < k, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) →
      (2 : Int) ^ accelPrefix a k * x k
        = (3 : Int) ^ k * x 0 + (cycleC a k : Int) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [accelPrefix, cycleC]
  | succ k ih =>
    intro hsteps
    have hprev := ih (fun i hi => hsteps i (Nat.lt_succ_of_lt hi))
    have hlast := hsteps k (Nat.lt_succ_self k)
    have hprefix : accelPrefix a (k + 1) = accelPrefix a k + a k := by
      simp [accelPrefix, sum_range_succ]
    rw [hprefix, pow_add]
    have hC : (cycleC a (k + 1) : Int)
        = 3 * (cycleC a k : Int) + (2 : Int) ^ accelPrefix a k := by
      simp only [cycleC]
      push_cast
      ring
    rw [hC, pow_succ]
    -- Goal is a linear combination of `hprev` (times 3) and `hlast`
    -- (times `2 ^ accelPrefix a k`).
    linear_combination 3 * hprev + (2 : Int) ^ accelPrefix a k * hlast

/-- The cycle equation: for a cycle of length `m ≥ 1` (only `x m = x 0`
and the steps `i < m` are needed), `x 0 * (2 ^ A - 3 ^ m) = C` with
`C = cycleC a m > 0`, where `A = accelPrefix a m`. -/
theorem cycle_equation (m : Nat) (hm : 1 ≤ m)
    (x : Nat → Int) (a : Nat → Nat)
    (hper : x m = x 0)
    (hstep : ∀ i < m, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) :
    x 0 * ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m)
      = (cycleC a m : Int) ∧ 0 < cycleC a m := by
  have h := accel_affine x a m hstep
  rw [hper] at h
  refine ⟨?_, cycleC_pos hm⟩
  linear_combination h

/-- Sign of a cycle point equals sign of `2 ^ A - 3 ^ m`, in both
directions and for both signs.  In particular a negative cycle point
forces `2 ^ A < 3 ^ m`, the exact reverse of the positive case. -/
theorem cycle_sign (m : Nat) (hm : 1 ≤ m)
    (x : Nat → Int) (a : Nat → Nat)
    (hper : x m = x 0)
    (hstep : ∀ i < m, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) :
    (0 < x 0 ↔ (3 : Int) ^ m < (2 : Int) ^ accelPrefix a m) ∧
    (x 0 < 0 ↔ (2 : Int) ^ accelPrefix a m < (3 : Int) ^ m) := by
  obtain ⟨heq, hC⟩ := cycle_equation m hm x a hper hstep
  have hpos : 0 < x 0 * ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m) := by
    rw [heq]
    exact_mod_cast hC
  rw [mul_pos_iff] at hpos
  constructor <;> constructor <;> intro h <;> omega

/-- Negative cycle points force `2 ^ A < 3 ^ m` (the form used below). -/
theorem pow_two_lt_pow_three_of_neg_cycle (m : Nat) (hm : 1 ≤ m)
    (x : Nat → Int) (a : Nat → Nat)
    (hx0 : x 0 < 0)
    (hper : x m = x 0)
    (hstep : ∀ i < m, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) :
    (2 : Int) ^ accelPrefix a m < (3 : Int) ^ m :=
  (cycle_sign m hm x a hper hstep).2.mp hx0

/-- Bound on `C` from prefix bounds `2 ^ (accelPrefix a j) ≤ 3 ^ j`
for `j < k`: then `cycleC a k ≤ k * 3 ^ (k - 1)`, since each term of
the closed form is at most `3 ^ (k - 1)`.  Proved by the recursion. -/
theorem cycleC_le_of_prefix_le (a : Nat → Nat) :
    ∀ k : Nat, (∀ j < k, 2 ^ accelPrefix a j ≤ 3 ^ j) →
      cycleC a k ≤ k * 3 ^ (k - 1) := by
  intro k
  induction k with
  | zero => intro _; simp [cycleC]
  | succ k ih =>
    intro hpre
    have hih := ih (fun j hj => hpre j (Nat.lt_succ_of_lt hj))
    have hk := hpre k (Nat.lt_succ_self k)
    simp only [cycleC]
    cases k with
    | zero =>
      simp [accelPrefix, cycleC] at hk ⊢
    | succ k =>
      have hpow : 3 * (3 ^ (k + 1 - 1)) = 3 ^ (k + 1) := by
        rw [show k + 1 - 1 = k from rfl, ← pow_succ']
      have h1 : 3 * cycleC a (k + 1) ≤ (k + 1) * 3 ^ (k + 1) := by
        calc 3 * cycleC a (k + 1)
            ≤ 3 * ((k + 1) * 3 ^ (k + 1 - 1)) := Nat.mul_le_mul_left 3 hih
          _ = (k + 1) * 3 ^ (k + 1) := by
              rw [← hpow]; ring
      have hgoal : (k + 1 + 1) * 3 ^ (k + 1 + 1 - 1)
          = (k + 1) * 3 ^ (k + 1) + 3 ^ (k + 1) := by
        rw [show k + 1 + 1 - 1 = k + 1 from rfl]; ring
      omega

/-- The bound at a starting point closest to zero: if every `x i` is
negative, `x 0` is maximal (so `|x 0| = min |x i|`), and `x` cycles
with period `m ≥ 1`, then `|x 0| ≤ m * 3 ^ (m - 1)`.

Proof: the cycle equation gives `|x 0| * (3 ^ m - 2 ^ A) = C` with
`3 ^ m - 2 ^ A ≥ 1`, so `|x 0| ≤ C`.  And `C ≤ m * 3 ^ (m - 1)` by
`cycleC_le_of_prefix_le`, whose prefix bounds
`2 ^ (accelPrefix a j) ≤ 3 ^ j` (`j < m`) come from the affine
formula at step `j`: `2 ^ (accelPrefix a j) * |x j|
= 3 ^ j * |x 0| - cycleC a j ≤ 3 ^ j * |x j|`, using `|x 0| ≤ |x j|`. -/
theorem neg_cycle_bound_at_max (m : Nat) (hm : 1 ≤ m)
    (x : Nat → Int) (a : Nat → Nat)
    (hxneg : ∀ i, x i < 0)
    (hmax : ∀ i, x i ≤ x 0)
    (hper : x m = x 0)
    (hstep : ∀ i < m, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) :
    (x 0).natAbs ≤ m * 3 ^ (m - 1) := by
  -- Prefix bounds.
  have hprefix : ∀ j < m, 2 ^ accelPrefix a j ≤ 3 ^ j := by
    intro j hj
    have haff := accel_affine x a j
      (fun i hi => hstep i (Nat.lt_trans hi hj))
    have hCnn : (0 : Int) ≤ (cycleC a j : Int) := by exact_mod_cast Nat.zero_le _
    have h2nn : (0 : Int) ≤ (2 : Int) ^ accelPrefix a j := by positivity
    have h3nn : (0 : Int) ≤ (3 : Int) ^ j := by positivity
    -- `2 ^ prefix * (-x j) ≤ 3 ^ j * (-x j)`, then cancel `-x j > 0`.
    have hmul : (2 : Int) ^ accelPrefix a j * (-x j)
        ≤ (3 : Int) ^ j * (-x j) := by
      have hle : (3 : Int) ^ j * (-x 0) ≤ (3 : Int) ^ j * (-x j) :=
        mul_le_mul_of_nonneg_left (by have := hmax j; omega) h3nn
      nlinarith [haff, hCnn, hle]
    have hcancel : (2 : Int) ^ accelPrefix a j ≤ (3 : Int) ^ j :=
      le_of_mul_le_mul_right hmul (by have := hxneg j; omega)
    exact_mod_cast hcancel
  have hCle : cycleC a m ≤ m * 3 ^ (m - 1) :=
    cycleC_le_of_prefix_le a m hprefix
  -- From the cycle equation, `|x 0| ≤ C`.
  obtain ⟨heq, hC⟩ := cycle_equation m hm x a hper hstep
  have hlt : (2 : Int) ^ accelPrefix a m < (3 : Int) ^ m :=
    pow_two_lt_pow_three_of_neg_cycle m hm x a (hxneg 0) hper hstep
  have hD : (1 : Int) ≤ (3 : Int) ^ m - (2 : Int) ^ accelPrefix a m := by omega
  have hx0abs : ((x 0).natAbs : Int) = -x 0 := by
    rw [Int.natCast_natAbs, abs_of_neg (hxneg 0)]
  have hleC : ((x 0).natAbs : Int) ≤ (cycleC a m : Int) := by
    have hprod : (-x 0) * ((3 : Int) ^ m - (2 : Int) ^ accelPrefix a m)
        = (cycleC a m : Int) := by
      linear_combination heq
    have hge : -x 0 ≤ (-x 0) * ((3 : Int) ^ m - (2 : Int) ^ accelPrefix a m) := by
      have hx0pos : (0 : Int) < -x 0 := by have := hxneg 0; omega
      nlinarith [hD, hx0pos]
    omega
  have hCle' : (cycleC a m : Int) ≤ ((m * 3 ^ (m - 1) : Nat) : Int) := by
    exact_mod_cast hCle
  have : ((x 0).natAbs : Int) ≤ ((m * 3 ^ (m - 1) : Nat) : Int) :=
    le_trans hleC hCle'
  exact_mod_cast this

/-- Periodicity reduces every index into one period:
`x i = x (i % m)` when `x (i + m) = x i` for all `i` and `m > 0`. -/
theorem periodic_mod_eq (m : Nat) (_hm : 0 < m) (x : Nat → Int)
    (hperiod : ∀ i, x (i + m) = x i) (i : Nat) :
    x i = x (i % m) := by
  have hshift : ∀ k j : Nat, x (j + m * k) = x j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      have heq : j + m * (k + 1) = (j + m * k) + m := by ring
      rw [heq, hperiod, ih]
  conv_lhs => rw [← Nat.mod_add_div i m]
  exact hshift (i / m) (i % m)

/-- Main bound: a negative cycle of the accelerated map with `m ≥ 1`
odd terms has some term with `|x i| ≤ m * 3 ^ (m - 1)`, i.e.
`min |x_i| ≤ m * 3 ^ (m - 1)`.  Hypotheses are the periodic-sequence
form: all terms negative, `x` `m`-periodic, and every step satisfies
`2 ^ (a i) * x (i + 1) = 3 * x i + 1`.  Oddness and `1 ≤ a i` are not
needed.  This is the exact analogue of `cycle_bound` on the negative
side, with a better constant; unlike the positive side it does not
force `m` large, since the known negative cycles have
`min |x_i| = 1, 5, 17`. -/
theorem neg_cycle_natAbs_le (m : Nat) (hm : 1 ≤ m)
    (x : Nat → Int) (a : Nat → Nat)
    (hxneg : ∀ i, x i < 0)
    (hperiod : ∀ i, x (i + m) = x i)
    (hstep : ∀ i, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) :
    ∃ i < m, (x i).natAbs ≤ m * 3 ^ (m - 1) := by
  -- Term closest to zero in one period.
  obtain ⟨i₀, hi₀mem, hmax⟩ :=
    Finset.exists_max_image (range m) x ⟨0, mem_range.mpr hm⟩
  have hi₀ : i₀ < m := mem_range.mp hi₀mem
  refine ⟨i₀, hi₀, ?_⟩
  -- Maximality over all indices, via periodicity.
  have hmax_all : ∀ i, x i ≤ x i₀ := by
    intro i
    rw [periodic_mod_eq m hm x hperiod i]
    exact hmax (i % m) (mem_range.mpr (Nat.mod_lt i hm))
  -- Apply the bound at the maximal starting point to the shifted cycle.
  have hbound := neg_cycle_bound_at_max m hm
    (fun i => x (i₀ + i)) (fun i => a (i₀ + i))
    (fun i => hxneg _)
    (fun i => by simpa using hmax_all (i₀ + i))
    (by simpa using hperiod i₀)
    (fun i _ => by
      have h := hstep (i₀ + i)
      have heq : i₀ + (i + 1) = (i₀ + i) + 1 := by omega
      rw [heq]
      exact h)
  simpa using hbound

/-- Sanity check against the `-5` cycle: exponents `[1, 2]` give
`C = 5`, and indeed `(-5) * (2 ^ 3 - 3 ^ 2) = 5`. -/
theorem negCycle2_C :
    cycleC (fun i => if i = 0 then 1 else 2) 2 = 5 := by decide

/-- Sanity check against the `-17` cycle: exponents `[1, 1, 1, 2, 1, 1, 4]`
give `C = 2363 = 17 * (3 ^ 7 - 2 ^ 11)`. -/
theorem negCycle3_C :
    cycleC (fun i => [1, 1, 1, 2, 1, 1, 4].getD i 0) 7 = 2363 := by decide

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.cycleC_pos
#print axioms CollatzFormal.cycleC_eq_sum
#print axioms CollatzFormal.accel_affine
#print axioms CollatzFormal.cycle_equation
#print axioms CollatzFormal.cycle_sign
#print axioms CollatzFormal.pow_two_lt_pow_three_of_neg_cycle
#print axioms CollatzFormal.cycleC_le_of_prefix_le
#print axioms CollatzFormal.neg_cycle_bound_at_max
#print axioms CollatzFormal.periodic_mod_eq
#print axioms CollatzFormal.neg_cycle_natAbs_le
#print axioms CollatzFormal.negCycle2_C
#print axioms CollatzFormal.negCycle3_C
