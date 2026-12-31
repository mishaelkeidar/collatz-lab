import CollatzLean.Connection
import CollatzLean.MinimalCounterexample

-- Compile-time CI smoke tests against real project declarations.
example : ¬ CollatzFormal.IsMinimalCounterexample 1 :=
  CollatzFormal.not_isMinimalCounterexample_one

example : ∃ a y : Nat, y % 2 = 1 ∧ 0 < y ∧ 2 ^ a * y = 6 :=
  CollatzFormal.exists_pow_two_mul_odd 6 (by decide)

example : ∃ a y : Nat, 1 ≤ a ∧ y % 2 = 1 ∧ 0 < y ∧ 2 ^ a * y = 10 :=
  CollatzFormal.exists_accel_step (x := 3) (by decide) (by decide)
