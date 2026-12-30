# Track C, 29 Dec 2026 (extra session 4): the step ending a maximal run

New file `collatz-lean/CollatzLean/RunEnd.lean` (431 lines, imports only
`CollatzLean.Runs`), added to the library root `CollatzLean.lean`.
`lake build` passes (1953 jobs); no `sorry` in code (only the word
`sorryAx` in the axiom-audit comment, as in the other files);
`#print axioms` on all 15 audited theorems shows only
`propext`, `Classical.choice`, `Quot.sound`.

Setting throughout: odd positive `x`, maximal run length `t` packaged as
`x + 1 = 2^(t+1) * u` with `u` odd; peak `p = accel^[t] x`, ending
exponent `a = accelExp p`, landing `q = accel^[t+1] x`. All three
requested items closed; nothing failed.

## What was formalized

Maximality packaging (bridge between the two forms):
- `not_dvd_pow_succ_of_odd_cofactor`: `x + 1 = 2^(t+1) * u`, `u` odd
  ⇒ `¬ 2^(t+2) ∣ x + 1`.
- `exists_odd_cofactor_of_maximal`: `2^(t+1) ∣ x + 1`,
  `¬ 2^(t+2) ∣ x + 1` ⇒ `∃ u` odd, `x + 1 = 2^(t+1) * u`
  (via `exists_pow_two_mul_odd` plus both bounds on the exponent).

1. Peak form:
- `maximal_run_peak`: `accel^[t] x + 1 = 2 * 3^t * u`
  (run from `accel_run_iff_dvd`, closed form, cancel `2^t`).
- `maximal_run_peak_eq`: `accel^[t] x = 2 * 3^t * u - 1`.

2. Ending step (`a = 1 + v2(3^(t+1)u - 1)` without defining `v2`):
- `accelExp_after_maximal_run_ge_two`: `2 ≤ a`.
- `run_end_step_add_one_eq`: `2^(a-1) * q + 1 = 3^(t+1) * u`
  (division-free form of `q = (3^(t+1)u - 1)/2^(a-1)`).
- `run_end_exists`: `∃ s ≥ 1, y` odd positive,
  `2^s * y = 3^(t+1) * u - 1 ∧ a = s + 1 ∧ q = y`.
- `run_end_unique`: any `s ≥ 1`, odd `y` with
  `2^s * y = 3^(t+1) * u - 1` satisfies `a = s + 1 ∧ q = y`
  (via `accel_unique` at the peak). Together these pin
  `s = v2(3^(t+1)u - 1)` exactly.

3. Descent criterion and corollaries (Nat-safe form of the journal's
`(2^(t+a) - 3^(t+1))·u > 2^(a-1) - 1`):
- `run_end_lt_iff`: `q < x ↔ 3^(t+1) * u + (2^(a-1) - 1) < 2^(t+a) * u`.
- `run_end_eq_iff`: `q = x ↔ 3^(t+1) * u + (2^(a-1) - 1) = 2^(t+a) * u`
  (the cycle case: `t` rises and one drop returning to start).
- `run_end_gt_of_pow_le`: `2^(t+a) ≤ 3^(t+1)` ⇒ `x < q` (strict, no descent).
- `run_end_le_of_pow_gt`: `3^(t+1) < 2^(t+a)` ⇒ `q ≤ x`. Non-strict as
  in the journal; the proof needs the parity gap (odd `x < q` forces
  `x + 2 ≤ q`) — the coefficient comparison alone does not suffice,
  since `2^(a-1) - 1` can exceed `u`.

Sanity examples, proved through the new theorems (not by unfolding
`accel`): `seven_run_end` (`x=7, t=2, u=1`: peak 17, `a=2`, lands
13 > 7 via `run_end_gt_of_pow_le`), `one_run_end` (`x=1, t=0, u=1`:
equality/cycle case, `a=2`, lands back on 1), `fifteen_run_end`
(`x=15, t=3, u=1`: peak 53, `a=5`, lands 5 < 15 via `run_end_lt_iff`,
criterion `81 + 15 = 96 < 256`).

## Notes / honest scope

- One build error en route, fixed: rewriting `a = (a-1)+1` also rewrote
  the `a` inside `a-1`; `nth_rewrite 1` fixed it. No statement had to be
  weakened or dropped.
- The descent criterion is stated with `a = accelExp (accel^[t] x)`
  spelled out (no local notation), matching house style.
- This is infrastructure about one run and its ending step. It does not
  touch divergent orbits or the `2^71` hypothesis, and it is not a proof
  of Collatz. In particular nothing here shows descent must eventually
  happen: `run_end_gt_of_pow_le` is exactly the obstruction case.

## Suggested next step

The natural continuation is the next run's length: with `s = a - 1` and
`q` as above, `q + 1 = (3^(t+1)u + 2^s - 1)/2^s`, so the maximal run
length from `q` is governed by the 2-adic valuation of
`3^(t+1)u + 2^s - 1` minus `s + 1` (journal's `L_next` formula). In
Lean terms: characterize `2^(r+1) ∣ q + 1` in terms of
`2^(r+1+s) ∣ 3^(t+1)u + 2^s - 1`, which composes with
`accel_run_iff_dvd` to describe consecutive runs. Alternatively,
formalize that the ending step strictly drops from the peak unless
`p = 1` (`q ≤ p`, equality only at the trivial cycle) — a short
corollary of `run_end_step_add_one_eq`.
