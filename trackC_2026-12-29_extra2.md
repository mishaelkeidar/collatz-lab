# Track C — 29 December 2026, extra session 2: connection to the accelerated map

## What was done

New file `collatz-lean/CollatzLean/Connection.lean`, imported from
`CollatzLean.lean` (so `lake build` builds it). It imports only
`CollatzLean.CycleBound` — no new Mathlib modules, never all of Mathlib.
The 2-adic decomposition is proved elementarily by strong induction
(halve while even), so no `padicValNat`/`multiplicity` API was needed.
`proof_notes.md` was not edited. `cycle_bound`'s statement was not touched.

All three parts of the task are proved, no `sorry` anywhere in the file
(the only occurrence of the word is `sorryAx` in the axiom-audit comment).

## Theorems proved (namespace `CollatzFormal`)

1. `exists_pow_two_mul_odd : ∀ n, 0 < n → ∃ a y, y % 2 = 1 ∧ 0 < y ∧ 2 ^ a * y = n`
2. `exists_accel_step {x} (hxodd : x % 2 = 1) (_hxpos : 0 < x) :
   ∃ a y, 1 ≤ a ∧ y % 2 = 1 ∧ 0 < y ∧ 2 ^ a * y = 3 * x + 1`
   (`a ≥ 1` because `3x + 1` is even for odd `x`.)
3. `pow_two_mul_odd_unique {a b y z} (hy : y % 2 = 1) (hz : z % 2 = 1)
   (h : 2 ^ a * y = 2 ^ b * z) : a = b ∧ y = z`
4. Definitions (noncomputable, by classical choice from existence;
   uniqueness makes the choice immaterial):
   - `accelExp x` — the exponent `v₂(3x + 1)`,
   - `accel x` — the accelerated map `T(x) = (3x + 1) / 2 ^ v₂(3x + 1)`.
   Both are total functions `Nat → Nat`; their defining property holds on
   odd positive inputs:
   `accel_spec {x} (hxodd : x % 2 = 1) (hxpos : 0 < x) :
    1 ≤ accelExp x ∧ (accel x) % 2 = 1 ∧ 0 < accel x ∧
    2 ^ (accelExp x) * accel x = 3 * x + 1`
5. `accel_unique`: any `2 ^ a * y = 3 * x + 1` with `y` odd (x odd positive)
   has `a = accelExp x ∧ y = accel x`.
6. `accelExp_eq_one_iff {x} (hxodd) (hxpos) : accelExp x = 1 ↔ x % 4 = 3`,
   via the existing `mod4_eq_three_of_step_one` / `step_one_of_mod4_eq_three`.
7. Payoff — `accel_cycle_bound (m) (hm : 1 ≤ m) (x : Nat → Nat)
   (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
   (hstep : ∀ i, x (i + 1) = accel (x i)) (hperiod : ∀ i, x (i + m) = x i) :
   ∃ i < m, 9 * x i ≤ 4 * m * 3 ^ m`
   — i.e. the bound holds for the minimum over one period, matching
   `cycle_bound`'s exact conclusion form. Proof: apply `cycle_bound`
   with `a i := accelExp (x i)`.
8. `accel_cycle_length_ge_43`: same hypotheses plus
   `(hmin : ∀ i, 2 ^ 71 ≤ x i)` gives `43 ≤ m`, via `cycle_length_ge_43`.
   The `2 ^ 71` hypothesis remains explicit (literature computation,
   not proved in Lean).

## Verification

- `lake build` from `collatz-lean/` (with `~/.elan/bin` on PATH):
  **Build completed successfully (1949 jobs)**, exit 0. Only pre-existing
  module-system warnings about `CycleBound.lean`'s Mathlib imports.
- `#print axioms` at the end of `Connection.lean` for all eight new
  results (`exists_pow_two_mul_odd`, `exists_accel_step`,
  `pow_two_mul_odd_unique`, `accel_spec`, `accel_unique`,
  `accelExp_eq_one_iff`, `accel_cycle_bound`,
  `accel_cycle_length_ge_43`): each depends only on
  `[propext, Classical.choice, Quot.sound]`. No `sorryAx`.

## What failed / notes

Nothing ultimately failed. Three small first-draft errors, fixed:
`interval_cases` is not imported by the current module set (replaced by
`omega` + `subst`); `Nat.pow_pos` takes the exponent implicitly;
`omega` cannot see `2 ^ k * 2 * z` is even without an explicit witness.

Note `accel`/`accelExp` are noncomputable (classical choice) and only
specified on odd positive inputs; on other inputs they return a trivial
pair. That is enough for cycle arguments, where every term is odd
positive, but they cannot be `#eval`uated. A computable version via
`Nat.factorization` or well-founded recursion would be needed for that.

## Next step

The connection gap is closed: any hypothetical nontrivial cycle of the
accelerated map now formally satisfies `9 * x_min ≤ 4 * m * 3 ^ m`, and
period `≥ 43` modulo the `2 ^ 71` verification hypothesis. Natural next
formalization targets: (a) the trivial cycle `1 → 1` satisfies the bound
with equality-ish slack (sanity check / sharpness); (b) formalize the
run-length constraints from track B in terms of `accelExp` (a run of
`accelExp = 1` steps has length `v₂(x + 1) - 1`); (c) a computable
`accel` if evaluation is ever needed.
