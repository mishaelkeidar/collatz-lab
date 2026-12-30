# Track C (Lean formalization) — 29 December 2026, extra session 3

## What was checked first

- Read `SYSTEM.md`, `proof_notes.md` (not edited), `CycleBound.lean`,
  `Connection.lean`, and the library root `CollatzLean.lean`.
- `accelExp_eq_one_iff` (accelExp x = 1 ↔ x ≡ 3 mod 4, odd positive x)
  already existed in `Connection.lean`, so task 2 went beyond it, as
  instructed.
- Baseline `lake build` passed before any change (25 s wall, mostly
  startup; pre-existing module-system warnings about Mathlib imports).

## What was proved

New file `collatz-lean/CollatzLean/Runs.lean` (288 lines, 20 theorems,
namespace `CollatzFormal`, imports only `CollatzLean.Connection`),
imported from the library root `CollatzLean.lean` so `lake build`
checks it. No existing statement was changed.

### 1. Trivial-cycle sanity check

Values are proved via `accel_unique`, since `accel` / `accelExp` are
noncomputable (classical choice):

- `accelExp_one : accelExp 1 = 2`
- `accel_one : accel 1 = 1`
- `trivial_cycle_bound : ∃ i < 1, 9 * 1 ≤ 4 * 1 * 3 ^ 1` — proved by
  applying `accel_cycle_bound` itself to m = 1 and the constant orbit
  `fun _ => 1`, so the hypotheses are satisfiable and the conclusion is
  exactly the expected `9 ≤ 12`: the bound is consistent / non-vacuous
  on the one cycle that certainly exists.
- `trivial_cycle_bound_strict : 9 * 1 < 4 * 1 * 3 ^ 1` (slack at m = 1).
- `trivial_cycle_not_ge_pow71 : ¬ ∀ i, 2 ^ 71 ≤ (fun _ : Nat => 1) i` —
  the `2^71` hypothesis of `accel_cycle_length_ge_43` fails for the
  trivial cycle, so the corollary correctly does not apply to it (no
  false `43 ≤ 1`).

### 2. Run constraints in accelExp terms

A run of length t from x is `∀ i < t, accelExp (accel^[i] x) = 1`
(Function.iterate notation). Supporting lemmas: `accel_odd_pos`,
`accel_iterate_odd_pos` (all iterates odd positive, so `accel_spec`
applies at each step), `two_mul_accel_of_accelExp_eq_one`
(`accelExp x = 1 → 2 * accel x = 3 * x + 1`), and the elementary
Euclid step `pow_two_dvd_of_three_mul_eq` (`3 * X = 2 ^ s * k → 2 ^ s ∣ X`,
parity induction; no coprimality import needed).

- `accel_run_closed_form`: odd positive x, run of length t ⟹
  `2 ^ t * (accel^[t] x + 1) = 3 ^ t * (x + 1)`
  (derived from `run_closed_form` in `CycleBound.lean`).
- `accel_run_iff_dvd`: for odd positive x,
  `(∀ i < t, accelExp (accel^[i] x) = 1) ↔ 2 ^ (t + 1) ∣ x + 1`.
  This is track B's `v2 (x + 1) ≥ t + 1` characterization, stated and
  proved without defining v2. Both directions by induction on t
  (generalizing x); forward uses `pow_two_dvd_of_three_mul_eq`,
  backward uses `accelExp_eq_one_iff` via `x % 4 = 3`.
- `accel_run_pow_le`: run of length t ⟹ `2 ^ (t + 1) ≤ x + 1`
  (t ≤ log2(x+1) − 1: long runs need large starts).
- `accelExp_after_run_ge_two`: if the first t steps have exponent 1
  but `¬ 2 ^ (t + 2) ∣ x + 1`, then `2 ≤ accelExp (accel^[t] x)`
  (the step ending a maximal run).
- Concrete example `seven_run_two` (with `accelExp_seven`,
  `accel_seven`, `accelExp_eleven`, `accel_eleven`,
  `accelExp_seventeen`, `accel_seventeen`): the run 7 → 11 → 17 has
  length 2, satisfies `2^2 * (17 + 1) = 3^2 * (7 + 1)`, is maximal
  (`2^3 ∣ 8`, `2^4 ∤ 8`), and the next exponent is 2 (17 → 13).

### 3. Verification

- `lake build` passes (1951 jobs; `CollatzLean.Runs` built in 2.0 s).
- `grep -rn sorry` over the library: only comments mentioning
  "no sorry / no sorryAx" (pre-existing style); no sorry in code.
- `#print axioms` on all 10 main new theorems (accelExp_one, accel_one,
  trivial_cycle_bound, trivial_cycle_not_ge_pow71,
  accel_iterate_odd_pos, accel_run_closed_form, accel_run_iff_dvd,
  accel_run_pow_le, accelExp_after_run_ge_two, seven_run_two):
  each depends only on `[propext, Classical.choice, Quot.sound]`;
  no `sorryAx` anywhere in the build output.

## What failed / friction (all resolved, nothing left open)

- First compile had three fixable errors: `→` binds looser than `↔`
  (parentheses needed around the iff in `accel_run_iff_dvd`);
  `Function.iterate_succ_apply` is `f^[n+1] x = f^[n] (f x)` and the
  primed version is `f (f^[n] x)` (opposite of my first guess);
  `omega` needed the constant-orbit hypothesis beta-reduced via a type
  ascription. No mathematical step failed; both directions of the
  run characterization closed elementarily.

## Honest scope

This is sanity + infrastructure, not progress toward the conjecture:
the trivial cycle is consistent with the bound, and track B's run
characterization / closed form are now formal in accel terms. Nothing
here touches divergent trajectories or the `2^71` literature
hypothesis.

## Suggested next step

Formalize the run-terminating step from track B in accel terms: for a
maximal run of length t from x with `x + 1 = 2 ^ (t + 1) * u`, u odd,
prove `accel^[t] x = 2 * 3 ^ t * u - 1` (division-free:
`accel^[t] x + 1 = 2 * 3 ^ t * u`, immediate from
`accel_run_closed_form` + cancellation) and the descent criterion
comparing `accel^[t+1] x` with x. Alternatively, the single-residue-class
lemma (block parameters determined mod 2^k) from track B extra2.
