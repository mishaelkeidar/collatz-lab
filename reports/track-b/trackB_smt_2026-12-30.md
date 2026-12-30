# Track B — SMT/SAT unsatisfiability for hypothetical cycles (30 Dec 2026, after midnight)

Script: `experiments/track-b/trackB_smt_2026-12-30.py` (same directory; full run ≈6 min, exit 0).
No proof of Collatz, no novelty claim. `proof_notes.md` not edited.

## Verdict in one paragraph

SMT works as an independent finite-m cycle exclusion, and the
bit-vector version (with a proved element bound feeding the width)
reaches further than our composition enumeration at far less compute:
**unsat for every m ≤ 21 and for m = 23, 24, 25** in the scripted run
(m = 22, 26: `unknown` at 45 s in that run; m = 22 was `unsat` in
several isolated runs — the frontier is erratic, see below), versus
enumeration's m ≤ 20. But the SMT result is *opaque*: no independently
checkable certificate was obtained (unsat core = all assertions; z3
proof object is z3-internal and unchecked here; cvc5 cross-check only
succeeded at small m). Enumeration is slower-growing but transparent
exact arithmetic. Logically, with the lemmas below included, both prove
exactly the same finite statement per m; neither says anything about
large m or divergent trajectories, and both are moot for cycle
exclusion *conditional* on the quoted 2^71 verification
(m ≥ 72,057,431,991, journal). Their value is as unconditional finite
checks by independent methods.

## Environment

- No `z3`/`cvc5`/`minisat`/`kissat`/`cadical` binaries on PATH; no
  `z3`/`pysat` Python packages preinstalled.
- `pip3 install --user --break-system-packages z3-solver` → **z3 5.5.0**
  (40.3 MB wheel), quick. `ENABLE_USER_SITE` is False, so the script
  adds `~/.local/lib/python3.12/site-packages` to `sys.path`
  (equivalently `PYTHONPATH=...`).
- `pip3 install --user --break-system-packages cvc5` → **cvc5 1.5.0**
  (14.5 MB), used only to cross-check z3-emitted SMT-LIB.

## Encodings

Cycle: odd `x_0..x_{m-1}`, indices mod m, exponents `a_i ≥ 1`,

```
2^{a_i} · x_{i+1} = 3·x_i + 1.        (*)
```

`x_{i+1}` odd ⟺ `a_i = v2(3x_i+1)` exactly, so (*) + oddness *is* the
exact-exponent condition. (Adversarial note: oddness is in fact
redundant in the cyclic encoding — (*) with `a_i ≥ 1` forces `3x_i+1`
even, i.e. `x_i` odd, for every i. Dropping oddness at m=2 stayed
unsat, confirming this. It would matter for the last element of an
open chain.)

**(1) INT (unbounded integers, QF_LIA + disjunctions).**
`x_i ≥ 1`, odd, `Or(x_i > 1)`, per step
`Or_{a=1..amax} (2^a·x_{i+1} = 3x_i+1)`. **No bound on `x_i` at all.**
The only finiteness input is `amax`, justified by:

> **Lemma L1.** `amax = m+1` suffices. For a positive cycle,
> `2^A = ∏(3 + 1/x_i) ≤ 4^m` (telescoping (*) divided by `x_i`), so
> `A ≤ 2m` and `a_i ≤ A-(m-1) ≤ m+1`.

Variants tried: `x_0 = max` rotation symmetry-breaking (some rotation
of any cycle has `x_0` maximal) + `x_i ≥ 3` (nontrivial cycle cannot
contain 1, since T(1)=1 would force all elements 1); selector-Boolean
encoding of `a_i` with a sum-A constraint (slower at the frontier).

**(2) BV (bit-vectors, widened so nothing wraps).**
`x_i` is W-bit unsigned, zero-extended to `W2 = W + amax + 2` bits;
step `Or_a ((x_{i+1} << a) = 3x_i + 1)` in W2 bits. LHS `< 2^{W+amax}`,
RHS `< 3·2^W+1 < 2^{W+2}`, so the BV equation is the *exact* integer
equation for `x_i < 2^W`.

> **The width bound is an assumption: BV-unsat alone excludes only
> cycles with all `x_i < 2^W`.** It becomes unconditional for the
> given m only via Lemma L2, taking `W = bit_length(B(m))`.

> **Lemma L2.** Nontrivial ⇒ `x_i ≥ 3`, so `3^m < 2^A ≤ (10/3)^m`
> (A-range computed in exact integer arithmetic, no floats), hence
> `a_i ≤ Ahi-m+1`. With `x_r = C_r/(2^A-3^m)`,
> `C_r = Σ_{j=0}^{m-1} 3^{m-1-j} 2^{p_j}`, `p_j` = sum of first j
> exponents from r, and `p_j ≤ A-(m-j)` (remaining m-j exponents ≥ 1):
> `C_r ≤ 2^{A-m}·Σ_j 3^{m-1-j}2^j = 2^{A-m}(3^m-2^m)`, so
> `x_r ≤ B(m) := max_{A in range} ⌊2^{A-m}(3^m-2^m)/(2^A-3^m)⌋`.
> B(m) is small for small m — B(15)=3018, B(20)=17666, B(25)=110072,
> W ≤ 17 for m ≤ 26 — because `2^A-3^m` is not yet tiny relative to
> the numerator bound. The C-formula and the C-bound were verified in
> exact rationals on all 4424 compositions with m ≤ 9 (script).
> m ∈ {1,2,4}: A-range empty — inequalities alone already exclude a
> nontrivial cycle (known, journal trackA_notes §1).

## Results (scripted run, seed 42; timings are solver-erratic, see below)

INT base (no x-bound, amax=m+1): **unsat m=1..9** (m=9: 25.9 s),
m=10 `unknown` at 30 s.
INT + max-rotation + x≥3: unsat m=8 (0.13 s), 9 (0.26 s), 10 (28.8 s),
11 (18.5 s); m=12 `unknown` at 30 s. (In an earlier unseeded run the
pattern was m=10,11 unknown, m=12 unsat in 7.9 s — frontier behaviour
is not monotone in m and not stable across seeds/runs.)
INT selector encoding: unsat m=8,9; m=10 unknown at 20 s. Worse.

BV (W from L2, widened, x≥3, x₀=max): **unsat for all m ≤ 21**
(m=1,2,4 by empty A-range) **and m=23 (4.1 s), 24 (4.3 s), 25 (14.1 s)**;
m=22 and m=26 `unknown` at 45 s. Isolated m=22 runs gave unsat in
4.7 s / 8.4 s / 9.9 s / 23.9 s (seeds 42/–/1/3) and unknown for seed 2;
isolated m=26..39 all `unknown` at 30 s. So the honest frontier claim
is: BV+L2 excludes m ≤ 21, 23, 24, 25 reproducibly in the scripted run,
m=22 in isolated runs only, and stalls at m=26 at these timeouts.
`unknown` is not evidence for a cycle; it is no result.

BV ablation at m=10 (width assumption made explicit): W=10 unsat
0.14 s, W=16 2.2 s, W=24 15.1 s, W=32 44.8 s. Each of those *by itself*
excludes only `x_i < 2^W`; only W=10 (=bit_length(B(10)), B(10)=572)
plus L2 is the unconditional statement, and it is also the fastest —
the proved bound is doing real work, not just licensing the width.
Dropping max-rotation at m=12: still unsat, 0.12 s (rotation breaking
matters more for INT than BV here).

## Sanity checks (all SAT, models re-verified in plain Python)

- Trivial cycle m=1: `x=[1]`, exponents `[2]`. m=3 all-ones also SAT —
  "length m" means m labelled slots, repetitions allowed;
  nontriviality (`x_i ≥ 3` / some `x_i > 1`) is what excludes it.
  Primitivity is *not* encoded and not needed for exclusion.
- Negative 3x+1 (`x_i ≤ -1`, some `x_i < -1`): m=1 `[-1]` exp `[1]`;
  m=2 `[-7,-5]` exp `[2,1]`; m=7 the −17 cycle
  `[-25,-37,-55,-41,-61,-91,-17]` exp `[1,1,2,1,1,4,1]`.
  Positivity is load-bearing, as it must be.
- 3x−1 positive nontrivial: m=2 `[5,7]` exp `[1,2]`; m=7 the 17 cycle
  `[61,91,17,25,37,55,41]` exp `[1,4,1,1,1,2,1]`; m=1 `[1]` exp `[1]`.

## Adversarial breaks

- Drop cycle closure (open chain, 3 steps): SAT, e.g.
  `[179,269,101,19]` — closure is the whole content.
- `amax` too small: m=1, amax=1 ⇒ trivial cycle becomes unsat;
  negative m=7, amax=3 ⇒ unsat (−17 needs a=4). The exponent bound
  must be *proved* (L1/L2), never chosen for convenience — an
  unjustified amax manufactures unsat.
- Naive BV without widening, m=1, W=8, x≥3 odd: **SAT, x=255**
  (wrap-around: `3·255+1=766`, exact T(255)=383≠255). Unwidened BV
  "cycles" are artefacts mod 2^W.
- Drop oddness: still unsat (redundant cyclically, above).
- Seed sensitivity at the BV frontier (m=22): 4.7 s to unknown-at-30 s
  depending on seed; full-script runs twice gave unknown at 45 s while
  isolated runs gave unsat. Any frontier claim must name seed/timeout
  and ideally be re-run isolated.

## Certificates

- Unsat core at m=3 (INT, tracked): all 11 tracked assertions
  (dom/odd/step/max) — uninformative, no smaller explanation.
- z3 proof object at m=3: 27,077 chars of z3-internal proof sexpr
  (needs global `proof=True` before any solver is created; script uses
  a subprocess). No independent checker for this format is installed
  here, so it is **not** treated as a checkable certificate.
- cvc5 cross-check on z3-emitted SMT-LIB: INT m=5, m=6 unsat
  (0.05 s, 0.16 s); BV m=12 unsat (1.8 s), BV m=10 unsat (5.3 s).
  cvc5 BV m=15 gave no result in ~3 min and was killed (its `tlimit`
  was not honoured through the parser path used). So independence is
  established only at small m, where enumeration already agrees.

## Comparison with exhaustive composition enumeration

Enumeration (journal): all compositions of A in the exact A-range,
check `C ≡ 0 mod (2^A-3^m)` in exact integer arithmetic; m ≤ 20,
2,333,838,384 compositions, counts validated against binomials,
growth ~×4 per m (m=21 alone ≈5.21×10^9).

- **Same logical content per m** (given L1/L2 resp. the A-range lemma):
  "no nontrivial positive cycle with exactly m odd elements."
  BV without L2 is strictly weaker (bounded elements); INT without L1
  is strictly weaker (bounded exponents); enumeration without its
  A-range would not terminate. Every method smuggles in exactly one
  proved finiteness lemma; SMT just has two places to put it.
- **Reach/compute:** BV+L2 wins clearly at these sizes — m=21,23,24,25
  excluded in seconds where enumeration needs billions of compositions
  per m — because bit-blasting propagates the step equations and the
  L2 width is tiny (W≤17). INT (unbounded x) is much weaker in reach
  (frontier m≈10–12, erratic) despite being the cleanest statement.
- **Trust/transparency:** enumeration wins. It is short exact-arithmetic
  code whose only trust is the A-range derivation and a rerun; SMT
  unsat trusts solver correctness + encoding correctness, with no
  checkable certificate obtained here and an erratic frontier.
  cvc5 agreement at m≤12 mitigates but does not close this.
- **Failure mode:** enumeration degrades predictably (×4/m); SMT
  degrades unpredictably (`unknown`, seed-dependent, non-monotone in
  m: m=25 unsat while m=22 unknown in the same run).

## What was proved / not proved

Proved (modulo solver correctness, cross-checked at small m): no
nontrivial positive accelerated cycle with m odd elements for
m ≤ 21 and m ∈ {23,24,25} (BV+L2; m=22 in isolated runs), and
independently m ≤ 11 by unbounded-integer encoding in the scripted run
(m=12 in an earlier run). This extends the *unconditional* finite
check from m ≤ 20 (enumeration) to m ≤ 25 modulo the m=22 caveat —
a computational fact, not progress on the conjecture.

Not proved: anything for m ≥ 26 (unknown ≠ sat), anything about
divergent trajectories, anything conditional-free at large m. Finite-m
unsat can never, by itself, exclude a cycle of larger length.

## What failed

- INT encoding frontier m≈10–12 with timeouts and non-monotone
  behaviour; selector-Boolean encoding worse than plain disjunction.
- BV frontier m=26 (and 27–39 isolated, 30 s each): all unknown.
- No checkable certificate: core trivial, z3 proof unchecked,
  cvc5 too slow at BV m=15 / not tried beyond m=12.
- cvc5 `tlimit` not honoured via the parser path (had to kill).

## Next step (if SMT is pursued further)

1. Make it certifiable: bit-blast BV encoding to CNF, solve with a
   DRAT-producing SAT solver (kissat/cadical, not installed) and check
   with drat-trim — that converts m=21–25 from solver-trust to a
   checkable certificate, the one thing enumeration has and SMT lacks.
2. Push frontier: add redundant global constraints to BV (sum-A in
   A-range via selector/popcount; `Δ | C` congruence), lex-leader
   rotation breaking beyond x₀=max, per-solver seed portfolio at
   m=22/26. Expect erratic gains; pre-register timeout/seed.
3. Otherwise stop: for cycle exclusion this is already dominated by
   the conditional m ≥ 7.2×10^10 bound; SMT's value here was as an
   independent-method sanity check, which it passed.
