# Track C — Lean: length of the next run (29 Dec 2026, extra session 5)

## What was checked

- Read the track C entries of `proof_notes.md` (extra sessions 3–4),
  `CollatzLean/Runs.lean` (`accel_run_iff_dvd`: run of length `t` from
  odd positive `x` iff `2^(t+1) ∣ x+1`) and `CollatzLean/RunEnd.lean`
  (maximal run: `x+1 = 2^(t+1)·u`, `u` odd; ending exponent `a = s+1`
  with `2^s·q + 1 = 3^(t+1)·u`, `q = accel^[t+1] x`, via
  `run_end_exists`/`run_end_unique`).
- The proposed identity is correct: from `2^s·q + 1 = 3^(t+1)·u`,
  `2^s·(q+1) = 3^(t+1)·u + 2^s − 1`. Formalized as
  `next_run_key_identity`, together with the subtraction-free
  companion `2^s·(q+1) + 1 = 3^(t+1)·u + 2^s`.
- Concrete candidates for "not determined by `(t,s)`" were searched
  numerically first (e.g. `t=2, s=1`: `u=1` gives next length 0,
  `u=29` gives next length 2); both were then proved in Lean.

## What was proved

New file `collatz-lean/CollatzLean/NextRun.lean` (453 lines, imports
only `CollatzLean.RunEnd`, added to the library root
`CollatzLean.lean`). `lake build` passes (1955 jobs). No `sorry` in
code (grep hits only the axiom-audit comment). `#print axioms` on all
14 new theorems: only `propext`, `Classical.choice`, `Quot.sound`.

Main results, for a maximal run of length `t` (`x+1 = 2^(t+1)·u`,
`u` odd) ending with exponent `s+1`, `q = accel^[t+1] x`:

1. `next_run_iff_dvd`: next run length at least `r`
   (`∀ i < r, accelExp (accel^[i] q) = 1`) iff
   `2^(r+1+s) ∣ 3^(t+1)·u + 2^s − 1`.
   Proof: `accel_run_iff_dvd` at `q`, the key identity, and the shift
   lemma `pow_two_dvd_shift` (`2^k ∣ N ↔ 2^(k+s) ∣ 2^s·N`).
2. `next_run_exact_iff`: next run length exactly `r` iff the
   divisibility for `r` holds and the one for `r+1` fails.
3. `exists_ending_s_next_run_iff`: packaged form obtaining `s ≥ 1`
   with ending exponent `s+1` from `run_end_exists`, with the iff for
   all `r`.
4. `next_run_u_unique_mod` (residue uniqueness): for fixed `t, s, r`,
   any two `u₁, u₂` satisfying the divisibility are congruent modulo
   `2^(r+1+s)`. Uses `pow_two_dvd_of_three_pow_mul`
   (`2^n ∣ 3^t·X → 2^n ∣ X`, iterating `pow_two_dvd_of_three_mul_eq`)
   and an abstract subtraction lemma `dvd_mul_sub_of_dvd_add`.
5. `exists_next_run_exact` (existence, by elementary 2-adic lifting):
   for **every** `t`, every `s ≥ 1` and every `r`, there exist odd
   `u` and odd positive `x` with `x+1 = 2^(t+1)·u`, ending exponent
   `s+1`, and next run length exactly `r`. The lifting lemmas are
   `exists_odd_dvd_odd_mul_add` (odd `A, d`: some odd `u` with
   `2^(N+1) ∣ A·u + d`; shift `u` by `2^(N+1)` to flip the quotient's
   parity) and `exists_odd_exact_dvd` (additionally
   `2^(N+2) ∤ A·u + d`). Applied with `A = 3^(t+1)`, `d = 2^s − 1`,
   `N = s + r`; the landing point is `y = 2^(r+1)·k − 1` where
   `3^(t+1)·u + 2^s − 1 = 2^(s+r+1)·k`, and `run_end_unique` pins the
   ending exponent to `s+1`.
6. `next_run_length_not_determined`: corollary — for every `t` and
   `s ≥ 1`, two maximal runs of length `t` with ending exponent
   `s+1`, one with next run length exactly 0, one exactly 2 (indeed
   every `r` occurs, by 5). So `(t, s)` alone determine nothing
   about the next run length.
7. `next_run_not_determined_concrete`: `t = 2, s = 1` for both
   `x = 7` (`u = 1`, lands on 13, next length 0) and `x = 231`
   (`u = 29`, lands on 391, next length 2; `391+1 = 392 = 8·49`).

Together, 4 + 5 say: for fixed `(t, s)`, "next run length ≥ r" is
exactly one residue class of `u` modulo `2^(r+1+s)`, refining the
single class modulo `2^(s+1)` that fixes `s`; informally this is
conditional density `2^(−r)` among odd `u` with given `(t, s)`.

## What failed / was not done

- Nothing in the assigned scope failed to close; the main iff, the
  exact-length iff, the not-determined statement (in the stronger
  "every `r` occurs" form), and residue uniqueness all formalized.
- Density itself is **not** formalized — only the residue-class
  existence + uniqueness from which the density `2^(−r)` follows
  informally. A finite counting formalization (residues mod
  `2^(r+1+s)`) was not attempted.
- Uniqueness is stated for the "≥ r" class modulo `2^(r+1+s)`; the
  analogous uniqueness of the "exactly r" class modulo `2^(s+r+2)`
  was not separately formalized (it would follow from the same
  subtraction argument applied to the exact congruence).
- This is infrastructure about two consecutive runs. It does not
  touch divergent orbits or the `2^71` hypothesis, and is not a
  proof of Collatz. `proof_notes.md` was not edited.

## Next step

Natural continuations: (a) iterate the block picture — formalize the
joint residue class for a full block transition `(t, s, r)` (and
hence finite sequences of run lengths / ending exponents as a single
residue class of `u` modulo a power of two), which is the Lean form
of the track B run-length statistics; (b) finite density counting
over residues mod `2^N` to make the `2^(−r)` statement formal; or
(c) the previously suggested descent-from-peak lemma (ending step
drops below the peak unless `p = 1`).
