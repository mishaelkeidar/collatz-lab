# Track C — Lean: joint residue class for a full block transition (29 Dec 2026, extra session 6)

## What was checked

- Read `SYSTEM.md`, the track C entries of `proof_notes.md` (extra
  sessions 2–5), and `collatz-lean/CollatzLean/{CycleBound,Connection,
  Runs,RunEnd,NextRun}.lean` plus the library root. Conventions:
  `accel`/`accelExp`, maximal run `x + 1 = 2^(t+1)·u` with `u` odd,
  run-end step with `s ≥ 1` (ending exponent `s+1`,
  `2^s·q + 1 = 3^(t+1)·u`), next run length `≥ r` iff
  `2^(r+1+s) ∣ 3^(t+1)·u + 2^s − 1`, uniqueness of `u` modulo
  `2^(r+1+s)`, existence of exact next-run length
  (`exists_next_run_exact`).
- Checked the key algebraic point before formalizing: the single
  divisibility `2^(r+1+s) ∣ 3^(t+1)·u + 2^s − 1` already forces the
  ending exponent to be exactly `s+1`, not just the next run length.
  With quotient `k` it gives
  `3^(t+1)·u − 1 = 2^s·(2^(r+1)·k − 1)` with `2^(r+1)·k − 1` odd, so
  `run_end_unique` applies. Hence the joint constraint on `(t, s, r)`
  is one divisibility on the odd cofactor `u`, and lifting
  `u mod 2^(r+1+s)` through `x + 1 = 2^(t+1)·u` gives a single class
  for `x` modulo `2^(t+1)·2^(r+1+s) = 2^(t+s+r+2)`.
- For exact next run length `r`: `v2(E) = m` iff `2^(m+1) ∣ E + 2^m`
  (here `m = r+1+s`, `E = 3^(t+1)·u + 2^s − 1`), so the exact
  condition is also one (shifted) divisibility, giving a single class
  modulo one higher power, `2^(t+s+r+3)`. This closes the exact-case
  uniqueness left open at the end of extra session 5.

## What was proved

New file `collatz-lean/CollatzLean/JointClass.lean` (601 lines,
imports only `CollatzLean.NextRun`, added to the library root
`CollatzLean.lean`). `lake build` passes in full (1957 jobs). No
`sorry` anywhere in the file (grep clean, including comments).
`#print axioms` on all 21 new theorems: only `propext`,
`Classical.choice`, `Quot.sound`.

Definitions: `BlockAtLeast t s r x` (odd positive `x`, odd cofactor
`u` with `x + 1 = 2^(t+1)·u`, `accelExp (accel^[t] x) = s + 1`, next
run length `≥ r`) and `BlockExact t s r x` (additionally not `≥ r+1`).
`blockAtLeast_maximal_run` ties the cofactor form to an actual maximal
run of length `t` (first `t` exponents `1`, not the first `t+1`).

Main results:

1. `blockAtLeast_iff_exists_dvd` (`s ≥ 1`): `BlockAtLeast t s r x`
   iff there is an odd `u` with `x + 1 = 2^(t+1)·u` and
   `2^(r+1+s) ∣ 3^(t+1)·u + 2^s − 1`. The reverse direction
   (`blockAtLeast_of_dvd`) is the point above: the one divisibility
   encodes ending exponent `s+1` and next run `≥ r` jointly.
2. `exact_dvd_iff_shifted` and `blockExact_iff_exists_shifted_dvd`
   (`s ≥ 1`): `BlockExact t s r x` iff there is an odd `u` with
   `x + 1 = 2^(t+1)·u` and
   `2^(r+1+s+1) ∣ 3^(t+1)·u + (2^s + 2^(r+1+s) − 1)`.
3. **`blockAtLeast_residue_class`**: for every `t`, `s ≥ 1`, `r`,
   there exists an odd `c < 2^(t+s+r+2)` such that for all `x`,
   `BlockAtLeast t s r x ↔ x % 2^(t+s+r+2) = c`. Uniqueness and
   realizability of every member of the class are both in the iff
   (representative from `exists_next_run_exact`; every member
   realized via congruence transfer `x ↔ u`:
   `x_mod_eq_of_u_mod_eq`, `u_mod_eq_of_x_mod_eq`,
   `exists_cofactor_of_mod_eq`, `dvd_add_of_mod_eq`).
4. **`blockExact_residue_class`**: same with `BlockExact` and a
   single odd class `c` modulo `2^(t+s+r+3)`. Exact-case uniqueness
   of `u` modulo `2^(r+1+s+1)` is `u_unique_mod_of_dvd` (the
   `next_run_u_unique_mod` argument abstracted to a general affine
   divisibility `2^N ∣ 3^(t+1)·u + d`).
5. Direct corollaries: `blockAtLeast_x_unique_mod`,
   `blockExact_x_unique_mod` (any two starts with parameters
   `(t, s, r)` are congruent modulo `2^(t+s+r+2)`, resp.
   `2^(t+s+r+3)`), and `exists_blockExact` / `exists_blockAtLeast`
   (every `(t, s, r)`, `s ≥ 1`, is jointly realizable).
6. Concrete sanity (`block_class_concrete`): for `t = 2, s = 1,
   r = 2` the at-least class is `103` modulo `128` and the exact
   class is `231` modulo `256` (representative `x = 231` from
   `next_run_not_determined_concrete`; `231 % 128 = 103`). This
   validates the exponent arithmetic `t+s+r+2 = 7`,
   `t+s+r+3 = 8` against a known orbit.

## What failed / was not done

- Nothing in the assigned scope failed to close: joint class for
  `(t, s, r)` in both at-least and exact forms, uniqueness, and
  existence (every class member realizes the parameters) are all
  proved as stated, with no weakening.
- The residue `c` is existential, obtained from a representative
  produced by the 2-adic lifting in `exists_next_run_exact`; no
  closed form for `c` (e.g. via the inverse of `3^(t+1)` modulo the
  relevant power of two) was formalized.
- Density is **not** formalized, and no finite counting statement
  (e.g. counting residues modulo `2^N` with given block parameters)
  was proved. The residue-class iff is the finite statement from
  which a density `2^(−(t+s+r+1))`-type claim among odd starts would
  follow informally; that step is not in Lean.
- Only one block transition. A finite sequence of consecutive blocks
  (parameters `(t₁,s₁), …, (tₖ,sₖ)` plus a final next-run condition)
  as a single class modulo an explicit power of two was not
  attempted.
- Infrastructure only: no contact with divergent orbits or the
  `2^71` hypothesis; not progress toward proving Collatz itself.

## Next step

Either (a) finite counting on residues modulo `2^N` from the class
iff (count of odd residues `≤ 2^N` with given `(t, s, r)`, the honest
finite form of the density statement), or (b) iterate the joint class
to a finite sequence of consecutive block transitions — a single
residue class modulo `2^(Σ(tᵢ+sᵢ) + r + const)` — which is the form
needed to talk about long finite orbit patterns / stopping-time
classes in Lean.
