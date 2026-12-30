# Track B — How much memory does the accelerated map have?
29 Dec 2026 afternoon. Exploratory; no novelty/proof-of-Collatz claims.
Journal `proof_notes.md` not edited. Script: `experiments/track-b/trackB_memory_2026-12-29.py`,
raw output: `data/trackB_memory_2026-12-29_results.json`.

Notation: `x` odd, `T(x)=(3x+1)/2^{a}`, `a=v2(3x+1)>=1`, `x_{i+1}=T(x_i)`,
`a_i` its exponent, `S_t=a_0+...+a_{t-1}`, `R_k = x_0 mod 2^k`.
"Haar" = Haar measure on odd 2-adic integers (natural density).
All entropies/MI in bits. Empirical MI uses bins `a=1,2,3,4,5,6+`
unless stated; plug-in bias quoted is Miller–Madow `(r-1)(c-1)/(2N ln2)`.

## Answer in one table (three different notions of "memory")

| Question | Answer |
|---|---|
| Past exponents -> future exponents, Haar | **Zero memory.** `a_i` iid, `P(a=j)=2^{-j}`, MI of any finite past block with any finite future block (any lag) is exactly 0. Entropy rate 2 bits/step. |
| Residue state `R_k` (k-1 bits) -> future | **Finite memory, lost at rate `a_i` bits/step.** `I(R_k; X_t mod 2^k)=E[(k-1-S_t)_+]`; exactly 0 iff `t>=k-1` (worst case), typically gone after ~(k-1)/2 steps since `E a_i=2`. |
| Exact prediction of next `a` | **No finite k works for all x.** `R_k` determines `a_0` unless `x=-3^{-1} mod 2^k` (prob `2^{-(k-1)}`); optimal error `2^{-k}`, residual entropy `2^{2-k}`. Certifying a given `a_0=j` needs exactly `k=j+1` bits. |
| Along integer orbits (empirical) | Apparent MI is **measure/selection-dependent**, not intrinsic: pooled-to-termination lag-1 MI 0.0302 bits, but ~0 for fixed early step / large starts, and concentrated in terminal suffix + small x + survival conditioning (below). |

## Proved (elementary; in essence known Terras/Everett picture)

### 1. Exponent sequence is iid under Haar — memory order 0
For a prescribed block `(a_0,...,a_{m-1})` with sum `A`, the set of odd
2-adic `x` realising it is exactly **one residue class mod `2^{A+1}`**.
Proof: inverse branches `phi_a(y)=(2^a y-1)/3` map odd `y` to odd `x`
with `v2(3x+1)=a`; composing, `x=(2^A x_m-C)/3^m`, and `x_m` odd fixes
`x mod 2^{A+1}`; conversely that class gives the block. Hence density
`2^{-A}=prod 2^{-a_i}`: the `a_i` are iid geometric `P(a=j)=2^{-j}`,
`E a=2`, `H(a)=2` bits. Therefore

- `I((a_{-m},...,a_{-1}); (a_t,...,a_{t+n-1})) = 0` for all `m,n,t>=0`.
  Knowing any amount of exponent history does not change the law of the
  future at all; best guess for next `a` is 1, success prob 1/2,
  regardless of history length.
- Stronger: the block `(a_0,...,a_{m-1})` is independent of the full
  future state `x_m` (Haar on odds), by the same inverse-branch map.
- Finite version: for starts uniform over odd residues in `[0,2^K)`,
  `P(block)=2^{-A}` **exactly** whenever `A<K`; the joint law of
  `m` exponents differs from iid only on the tail `S_m>=K`
  (total variation `<= P_iid(S_m>=K)`). Memory in a finite ensemble
  can only appear once cumulative exponents reach the bit-length,
  i.e. after ~K/2 steps — *unless* one conditions on survival
  (`x_i>1`), which is extra selection not covered by this.

### 2. Residue state: exact memory-loss formulas
Condition on `R_k=r`. Either no "crossing" (`S_t=s<k-1`, in which case
the whole block is already determined by `r` and `x_t` is Haar on one
class mod `2^{k-s}`), or crossing occurs at some step `i<t`
(`S_i<k-1<=S_{i+1}`), in which case `x_{i+1}` given `r` is exactly
Haar on all odds (two cases: `a_i=m-1` gives `const+6u`, `u` Haar;
`a_i>=m` gives the odd part of a Haar 2-adic integer, where
`m=k-S_i`), and Haar is `T`-invariant thereafter. Consequently:

- `I(R_k; X_t mod 2^k) = E[(k-1-S_t)_+]` bits.
  Zero iff `t>=k-1` (since `S_t>=t`); at `t=k-2` it is `2^{-(k-2)}`
  (only the all-ones block retains 1 bit). This refines the journal's
  `P_k^{k-1}=(1/N)J`, spectrum `{1,0,...,0}`: the *typical* loss is
  `a_i` bits at step `i` (mean 2/step), the worst case is 1 bit/step.
- `H(a_t | R_k) = E[min(2, 2^{S_t-k+2})]`, so
  `I(R_k; a_t)=2-H(a_t|R_k)`, zero iff `t>=k-1`, and
  `H(a_0|R_k)=2^{2-k}`.
- Information split: `I(R_k; a_0..a_{m-1}) = (k-1)-E[(k-1-S_m)_+]`,
  hence `I(R_k; exponent block) + I(R_k; X_m mod 2^k) = k-1` exactly:
  state information is either revealed as exponents or still in the
  state; nothing is created/lost in this accounting.
- Exponents determined with certainty by `R_k`: max `m` with
  `S_m<=k-1`. Its expectation is exactly `(k-1)/2`, and the revealing
  time `tau=min{m:S_m>=k-1}` has `E tau=k/2`.
  (Bernoulli picture: geometric(1/2) `a_i` are gaps between successes
  in fair coin flips; #determined = #successes in `k-1` flips.)
  Certainty for next `m` exponents: `P(S_m<=k-1)`, `S_m` negative-binomial.
  Conversely certifying `m` exponents needs `S_m+1` bits, mean `2m+1`.
- Automaton view: `R_k` evolves as the stochastic Markov chain `P_k`,
  not deterministically — from `r` with `a(r)<k` there are `2^{a(r)}`
  possible next residues, from `r*=-3^{-1} mod 2^k` all `2^{k-1}`.
  Exact state is the full 2-adic integer (infinite bits); each step
  consumes `a_i` fresh high bits, mean 2/step = entropy rate.
  Past exponents plus current `R_k` extend knowledge *backwards*
  (`x_{i-1} mod 2^{k+a_{i-1}}` is determined) but add nothing forward
  beyond the current state.
- Side remark (proved, elementary): `a_i` parity determines
  `x_{i+1} mod 3` (`2^{a_i}x_{i+1}=3x_i+1=1 mod 3`), so exponent
  history does carry exact information about the state mod 3 (and
  similarly other odd moduli) along an integer orbit — but by CRT it
  is independent of future exponents in density. The coupling that
  matters is through magnitude, not congruences.

Exact values (from the formulas; `S_t` negative-binomial sums):

| k | H(a0\|R_k) | err. predict a0 | E[#determined] | E[tau] | I(R_k;X_t), t=0,1,2,3,4,5,6,7 | I(R_k;a_t), t=0..7 |
|---|---|---|---|---|---|---|
| 4 | 0.25 | 0.0625 | 1.5 | 2 | 3, 1.25, 0.25, 0,... | 1.75, 1, 0.25, 0,... |
| 8 | 0.015625 | 0.00390625 | 3.5 | 4 | 7, 5.016, 3.141, 1.594, 0.594, 0.141, 0.016, 0 | 1.984, 1.875, 1.547, 1, 0.453, 0.125, 0.016, 0 |
| 12 | 0.000977 | 0.000244 | 5.5 | 6 | 11, 9.001, 7.013, 5.078, 3.305, 1.854, 0.854, 0.305 | 1.999, 1.988, 1.935, 1.773, 1.451, 1, 0.549, 0.227 |
| 20 | 3.8e-6 | 9.5e-7 | 9.5 | 10 | 19, 17, 15.000, 13.001, 11.005, 9.024, 7.088, 5.255 | 2, 2.000, 1.999, 1.995, 1.981, 1.936, 1.833, 1.641 |

## Computationally checked

Verification of proved formulas: sequence-class uniqueness enumerated
for all 251 blocks of length <=4 with sum <=9 (0 failures);
`I(R_k;X_t mod 2^k)` from explicit `P_k` matrices, k=3..9, all t,
matches `E[(k-1-S_t)_+]` to floating-point exactness (max diff 0.0).

### Fixed-horizon ensembles (cleanest orbit analogue of Haar)
1e6 random odd starts, lag-1 MI `I(a_i;a_{i+1})` at fixed step `i`,
conditioning only on `x_i,x_{i+1}>1` (jackknife SE over 20 start-blocks):
- 40-bit starts: MI = 1.1e-5..2.9e-5 for i=0..27 (plug-in bias
  ~1.8e-5, SE ~3e-5 — consistent with 0), rising to 9.2e-5 (i=31),
  2.1e-4 (i=34), 4.3e-4 (i=38) as cumulative exponents approach
  40 bits and survival conditioning bites (98.1% alive at i=39).
  Pooled i=0..29: MI 1.15e-6, bias 6.0e-7, N=29,981,850.
  Block MI `I((a_{i-1},a_i);a_{i+1})` (cap-4 bins) pooled: 2.7e-6,
  bias 1.1e-6. `P(a_{i+1}=1|a_i=j)` at i=10: 0.499,0.500,0.501,
  0.498,0.505,0.497 for j=1..5,6+ — flat.
- 20-bit starts: MI crosses 1e-4 at i=6, 1e-3 at i=9, 1e-2 at i=17,
  reaching 0.059 at i=38 (56% alive). Same phenomenon, timescale
  ~bits/2 steps, as the finite-ensemble statement predicts
  (plus survival selection).

### Pooled along orbits to termination (measure-dependent!)
All 1e6 odd starts <2e6, all steps before reaching 1:
48,371,354 steps, mean 48.37 steps/orbit, max 207 (start 1,723,519).
Marginal `P(a=1..4)=0.5002,0.2399,0.1241,0.0835` (Haar: .5,.25,.125,
.0625; excess at a=4 is the terminal step 5->1, once per orbit).
Lag MI (bits, bias ~4e-7 negligible): lag1 0.0302 (jackknife SE
0.0039 over start-blocks), lag2 0.0147, lag3 0.0250, lag4 0.0558,
lag5 0.0263; block `I((a_{i-1},a_i);a_{i+1})` cap-4: 0.0568.
`P(a_{i+1}=1|a_i=j)`: 0.517,0.475,0.563,0.415,0.349,0.496 (j=1..5,6+).
This is **not** intrinsic memory; stratification shows where it lives:
- By step band of `a_i`: MI = 1.8e-8 (i=0), 1.5e-6 (1-4), 1.5e-4
  (5-9), 0.0040 (10-19), 0.0277 (20-39), 0.163 (40+).
- By size of `x_i`: MI = 0.206 (x<2^10), 0.038 (2^10-2^15),
  3.6e-4 (2^15-2^20), 8.9e-5 (2^20-2^25), 0.0056 (>=2^25, N=163k).
- By steps remaining after `a_i`: MI = 0.939 (2-5 left), 0.249
  (6-10), 0.019 (11-20), 0.0066 (21+). Excluding last 5/10/20 steps:
  MI drops 0.0302 -> 0.0089 / 0.0038 / 0.0066 (last figure rises again
  because conditioning on >20 remaining selects long orbits).
  Restricting to `x_i>=2^20`: MI 8.9e-5 (bias 3.6e-6, N=4,989,690) —
  small residual from survival/merging selection, ~340x below pooled.
  Per-orbit-normalised weighting barely changes pooled MI (0.0279).
- Residue prediction along pooled steps: `H(a|R_k)` = 0.486, 0.226,
  0.0442, 0.0106, 0.00233 for k=3,4,6,8,10 vs Haar 0.5,0.25,0.0625,
  0.0156,0.00391 — pooled steps visit `r*` less often than Haar for
  k>=6 (e.g. P(r*)=0.00544 vs 0.00781 at k=8), so residue state is
  if anything *more* predictive along real orbits; the deterministic
  part (r != r*) is exact mathematics, not statistics.
- Single orbits: MI estimation is hopeless — start 27 (41 steps):
  plug-in lag-1 MI 0.283 bits vs Miller–Madow bias 0.451;
  longest orbit <2e6 (207 steps): 0.124 vs bias 0.088. No conclusion
  about "memory of one orbit" can be drawn from such samples.

## Failed / gaps
- No finite-state exact predictor exists (proved above: `r*` class
  always ambiguous, `a` unbounded). Finite automaton = stochastic
  projection `P_k` only.
- Pooled-orbit MI does not measure an intrinsic memory length: it is
  dominated by the shared terminal suffix (all orbits end through the
  same small values), small-x weighting, and survival conditioning.
  Different orbit measures (fixed step, pooled, per-orbit) give
  0 / 0.030 / 0.028 bits respectively.
- Gap to a single orbit: Haar statements are almost-all; integers are
  a countable null set in Z2. A cycle would have periodic `a_i`, a
  divergent orbit needs `liminf` mean `a_i <= log2(3)=1.585` (vs Haar
  mean 2) — both are exactly the atypical, perfectly "remembering"
  exponent sequences that MI=0 under Haar cannot exclude (cf. -1:
  all `a_i=1`). Past exponents of a *specific* integer do constrain
  its future through current magnitude (`log x_t ~ log x_0 +
  t log3 - S_t log2`) and exact state, but no bound proved here
  controls that conditional dependence for an individual orbit.

## Next step
Separate the two finite-size effects cleanly: (a) prove an explicit
MI bound for K-bit starts *without* survival conditioning from the
TV bound `P(S_m>=K)` (entropy continuity on capped bins), predicting
MI(i) negligible for `2i<<K`; (b) computationally, fixed-step MI with
256-bit starts and conditioning on `log2 x_i` band, to check whether
the residual 8.9e-5 at `x_i>=2^20` is pure survival selection.
Expectation (idea, not proved): both confirm memory is a
finite-bit-length/selection artefact, with no exploitable correlation
for a proof about all orbits.
