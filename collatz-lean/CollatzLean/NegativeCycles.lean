/-
Track B, 29 December 2026 (extra session 10): the Collatz map on the
integers and its three known negative cycles.

The map is defined computably on `Int`: `n % 2` is `Int.emod`, which for
negative `n` still returns `0` or `1` (e.g. `(-1) % 2 = 1`,
`(-2) % 2 = 0`), and `n / 2` is `Int.ediv`, exact when `n` is even.
So no sign case-split is needed and every concrete cycle below is
verified by `decide` / `rfl`, i.e. by kernel computation.

The three known negative cycles (conjectured, not proved, to be the
only ones):
* period 2:  -1 -> -2 -> -1
* period 5:  -5 -> -14 -> -7 -> -20 -> -10 -> -5
* period 18: -17 -> -50 -> -25 -> -74 -> -37 -> -110 -> -55 -> -164
             -> -82 -> -41 -> -122 -> -61 -> -182 -> -91 -> -272
             -> -136 -> -68 -> -34 -> -17

For each cycle we prove: the list of its elements is mapped by
`collatzInt` to its own rotation (so it is a cycle), the list has no
duplicates, iteration by the period returns to the start, and no
smaller positive number of iterations does (so the period is minimal).

Imports: three specific Mathlib modules only (`Even`/`Odd` and the
`f^[k]` iterate notation); everything else is core Lean (`omega`,
`decide`).  The full-Mathlib import (76 minutes) is avoided.
-/

import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Logic.Function.Iterate

namespace CollatzFormal

/-- The Collatz map on all integers: halve if even, `3n + 1` if odd.
Computable; parity is tested with `Int.emod`, so negative odd numbers
satisfy `n % 2 = 1` and negative even numbers satisfy `n % 2 = 0`. -/
def collatzInt (n : Int) : Int :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Even case, in `emod` form. -/
theorem collatzInt_of_emod_eq_zero {n : Int} (h : n % 2 = 0) :
    collatzInt n = n / 2 := by
  unfold collatzInt
  split <;> omega

/-- Odd case, in `emod` form. -/
theorem collatzInt_of_emod_eq_one {n : Int} (h : n % 2 = 1) :
    collatzInt n = 3 * n + 1 := by
  unfold collatzInt
  split <;> omega

/-- Even case, in `Even` form: `collatzInt n = n / 2`. -/
theorem collatzInt_of_even {n : Int} (h : Even n) :
    collatzInt n = n / 2 := by
  apply collatzInt_of_emod_eq_zero
  obtain ⟨k, hk⟩ := h
  omega

/-- Odd case, in `Odd` form: `collatzInt n = 3 * n + 1`. -/
theorem collatzInt_of_odd {n : Int} (h : Odd n) :
    collatzInt n = 3 * n + 1 := by
  apply collatzInt_of_emod_eq_one
  obtain ⟨k, hk⟩ := h
  omega

/-- Negativity is preserved: a negative orbit never reaches `0` or a
positive integer.  (Even case: `n / 2 < 0`; odd case: `3n + 1 ≤ -2`.) -/
theorem collatzInt_neg_of_neg {n : Int} (hn : n < 0) :
    collatzInt n < 0 := by
  unfold collatzInt
  split <;> omega

/-- Iterating preserves negativity. -/
theorem collatzInt_iterate_neg_of_neg {n : Int} (hn : n < 0) :
    ∀ k : Nat, collatzInt^[k] n < 0 := by
  intro k
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact collatzInt_neg_of_neg ih

/-- `0` is a fixed point (the remaining, trivial, integer cycle). -/
theorem collatzInt_zero : collatzInt 0 = 0 := rfl

/-! ## The three known negative cycles -/

/-- First negative cycle, period 2. -/
def negCycle1 : List Int := [-1, -2]

/-- Second negative cycle, period 5. -/
def negCycle2 : List Int := [-5, -14, -7, -20, -10]

/-- Third negative cycle, period 18. -/
def negCycle3 : List Int :=
  [-17, -50, -25, -74, -37, -110, -55, -164, -82, -41, -122, -61,
   -182, -91, -272, -136, -68, -34]

/-- `collatzInt` maps the first cycle onto its rotation. -/
theorem negCycle1_map :
    negCycle1.map collatzInt = [-2, -1] := by decide

/-- `collatzInt` maps the second cycle onto its rotation. -/
theorem negCycle2_map :
    negCycle2.map collatzInt = [-14, -7, -20, -10, -5] := by decide

/-- `collatzInt` maps the third cycle onto its rotation. -/
theorem negCycle3_map :
    negCycle3.map collatzInt =
      [-50, -25, -74, -37, -110, -55, -164, -82, -41, -122, -61,
       -182, -91, -272, -136, -68, -34, -17] := by decide

/-- The first cycle has distinct elements. -/
theorem negCycle1_nodup : negCycle1.Nodup := by decide

/-- The second cycle has distinct elements. -/
theorem negCycle2_nodup : negCycle2.Nodup := by decide

/-- The third cycle has distinct elements. -/
theorem negCycle3_nodup : negCycle3.Nodup := by decide

/-- Two steps return `-1` to itself. -/
theorem negCycle1_period : collatzInt^[2] (-1) = -1 := by decide

/-- Five steps return `-5` to itself. -/
theorem negCycle2_period : collatzInt^[5] (-5) = -5 := by decide

/-- Eighteen steps return `-17` to itself. -/
theorem negCycle3_period : collatzInt^[18] (-17) = -17 := by decide

/-- The period of `-1` is exactly 2: no smaller positive iterate
returns to `-1`. -/
theorem negCycle1_minimal_period :
    ∀ k : Nat, 0 < k → k < 2 → collatzInt^[k] (-1) ≠ -1 := by
  intro k hpos hlt
  have hk : k = 1 := by omega
  subst hk
  decide

/-- The period of `-5` is exactly 5. -/
theorem negCycle2_minimal_period :
    ∀ k : Nat, 0 < k → k < 5 → collatzInt^[k] (-5) ≠ -5 := by
  intro k hpos hlt
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> decide

/-- The period of `-17` is exactly 18. -/
theorem negCycle3_minimal_period :
    ∀ k : Nat, 0 < k → k < 18 → collatzInt^[k] (-17) ≠ -17 := by
  intro k hpos hlt
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
      k = 15 ∨ k = 16 ∨ k = 17 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Accelerated (odd-to-odd) data for the three cycles

For a negative odd `x`, `3x + 1` is even and negative, and dividing out
all factors of `2` gives the next odd term `y` with `2 ^ a * y = 3x + 1`,
`a ≥ 1`.  The odd terms and exponents are:

* `-1`: exponents `[1]`, so `m = 1`, `A = 1`, and `2 ^ A = 2 < 3 = 3 ^ m`.
* `-5, -7`: exponents `[1, 2]`, so `m = 2`, `A = 3`,
  and `2 ^ A = 8 < 9 = 3 ^ m`.
* `-17, -25, -37, -55, -41, -61, -91`: exponents `[1, 1, 1, 2, 1, 1, 4]`,
  so `m = 7`, `A = 11`, and `2 ^ A = 2048 < 2187 = 3 ^ m`.

Note the reversed inequality `2 ^ A < 3 ^ m` compared with positive
cycles, where `2 ^ A > 3 ^ m` is forced.  These are the concrete
instances behind the analysis in the track report. -/

/-- Accelerated step data for the `-1` cycle: `2 ^ 1 * (-1) = 3 * (-1) + 1`. -/
theorem negCycle1_accel : (2 : Int) ^ 1 * (-1) = 3 * (-1) + 1 := by decide

/-- Accelerated step data for the `-5` cycle. -/
theorem negCycle2_accel :
    (2 : Int) ^ 1 * (-7) = 3 * (-5) + 1 ∧
    (2 : Int) ^ 2 * (-5) = 3 * (-7) + 1 := by decide

/-- Accelerated step data for the `-17` cycle. -/
theorem negCycle3_accel :
    (2 : Int) ^ 1 * (-25) = 3 * (-17) + 1 ∧
    (2 : Int) ^ 1 * (-37) = 3 * (-25) + 1 ∧
    (2 : Int) ^ 1 * (-55) = 3 * (-37) + 1 ∧
    (2 : Int) ^ 2 * (-41) = 3 * (-55) + 1 ∧
    (2 : Int) ^ 1 * (-61) = 3 * (-41) + 1 ∧
    (2 : Int) ^ 1 * (-91) = 3 * (-61) + 1 ∧
    (2 : Int) ^ 4 * (-17) = 3 * (-91) + 1 := by decide

/-- The reversed cycle inequality `2 ^ A < 3 ^ m` in the three cases:
`(m, A) = (1, 1), (2, 3), (7, 11)`. -/
theorem negCycles_pow_lt :
    (2 : Int) ^ 1 < 3 ^ 1 ∧ (2 : Int) ^ 3 < 3 ^ 2 ∧
    (2 : Int) ^ 11 < 3 ^ 7 := by decide

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.collatzInt_of_even
#print axioms CollatzFormal.collatzInt_of_odd
#print axioms CollatzFormal.collatzInt_neg_of_neg
#print axioms CollatzFormal.negCycle1_map
#print axioms CollatzFormal.negCycle2_map
#print axioms CollatzFormal.negCycle3_map
#print axioms CollatzFormal.negCycle1_period
#print axioms CollatzFormal.negCycle2_period
#print axioms CollatzFormal.negCycle3_period
#print axioms CollatzFormal.negCycle1_minimal_period
#print axioms CollatzFormal.negCycle2_minimal_period
#print axioms CollatzFormal.negCycle3_minimal_period
#print axioms CollatzFormal.negCycle3_accel
#print axioms CollatzFormal.negCycles_pow_lt
