# Track C — Orbit entropy (29 Dec 2026, afternoon)

Exploratory session. No proof of Collatz, no novelty claim. Labels:
**[proved]** = proved here or elementary from journal results;
**[cited]** = standard theorem used, not reproved; **[checked]** =
computation in `experiments/track-c/trackC_entropy_2026-12-29.py` (seed 20261229, rerun OK);
**[idea]** = interpretation/next step.

Setup: odd `x`, accelerated map `T(x)=(3x+1)/2^a`, `a=v2(3x+1)>=1`,
`alpha=log2(3)=1.584962500721`. Journal density model: `a_i` iid
geometric `P(a)=2^-a` in natural density; stopping tail `rho≈0.86374`
per run-stage; Haar measure on odd `Z_2` is `T`-invariant.

## 1. Entropy rate [proved]

**Cylinders are exact.** For any finite pattern `(a_1..a_n)` with
`A=a_1+...+a_n`, the set of odd `x` with those first exponents is a
single residue class mod `2^(A+1)`, hence density `2^-A` among odds.
Proof sketch: the branch `{a_1=a}` is one class mod `2^(a+1)`, and
`T` maps it bijectively onto odd `Z_2` with inverse
`y -> (2^a y-1)/3` (division by 3 is fine in `Z_2`; numerator odd, so
`x` odd; `3x+1=2^a y` gives `v2=a`). Induction on `n`; equivalently
Haar pushes forward to the product measure. So under Haar / fixed-block
natural density, `a_i` are exactly iid `P(a)=2^-a`, not just a model.
[checked: pattern proportions mod `2^12` equal `2^-A` exactly for
8 patterns incl. `(3,1,2)`, `(4,3)`; inverse-branch integer checks.]

**Entropy per accelerated step.** Since `-log2 P(a)=a`,

```
H(a) = sum_a a 2^-a = E[a] = 2 bits/accel step,   H(a_1..a_n)=2n.
```

The identity `H=E[a]` is special to this geometric law and drives
everything below.

**Entropy per original Collatz step.** One accelerated step is
`1` odd step `3x+1` plus `a` halvings: block length `a+1`, mean
`E[a+1]=3`. The parity sequence is exactly the gaps between odd
iterates, so by renewal reward / Abramov's formula [cited standard
theorems] the entropy rate per original step is

```
2/3 = 0.666667 bits/original step.
```

Caveat: this is for the tower invariant measure over Haar-odd
(`mu(odd)=1/3`, since 1 of 3 steps is odd on average), *not* Haar on
all of `Z_2` (mass `1/2` on odds, not invariant for the original map).
Starting from Haar-odd, `H(parities up to N)/N -> 2/3` likewise.

**Consistency with journal stage model.** A stage (run `t` of `a=1`s
plus terminal `a=s+1`, `s>=1`) has `t,s` independent with
`P(t)=2^-(t+1)`, `P(s)=2^-s`, so `H(stage)=H(t)+H(s)=2+2=4` bits,
mean accel steps `E[t+1]=2`, mean original steps `6`: ratios `2` and
`2/3` again. Entropy bookkeeping agrees with the journal's density
model exactly; it adds no new restriction.

## 2. Entropy vs drift [proved]

Log-multiplier per accel step is `alpha - a_i` up to the `+1`
correction. Typical drift: `alpha-2 = -0.415037499` bits/accel step,
`-0.138345833` bits/original step. Zero drift needs mean
`a_bar = alpha = 1.584963`, i.e. `0.415037` below the typical mean 2.

Key identity: for *any* distribution `q` on `{1,2,...}` with finite mean,

```
D(q||p) = E_q[a] - H(q)   (bits),   so   H(q) <= E_q[a],
```

with equality iff `q=p`. Consequences:

- A growth segment (`a_bar < alpha`, ignoring `+1`) automatically has
  empirical single-symbol entropy `H(q_n) <= a_bar < 1.584963`, a
  deficit of at least `0.415037` bits/step vs typical. Block entropy
  rate is `<=` single-symbol entropy, so it is low too.
- Conversely `H(q_n) > alpha` forces `a_bar > alpha` (descent drift).
  But low entropy does **not** force growth: the 1-cycle `a=(2,2,...)`
  has `H=0`, mean 2. Entropy is a lossy proxy; the drift quantity is
  the mean, and `D=E-H` is exactly the information lost.
- High entropy is also atypical if the mean is too large: geometric
  mean 3 has `H=2.754888 > 2` but `D=0.245112` bits/step (fast descent
  is rare too). Rarity is governed by `D=E-H`, not by `H` alone.

## 3. Large deviations for atypical segments [proved + cited]

By Sanov/Cramér [cited], an empirical distribution `q` over `n` accel
steps has density `≈ 2^(-n D(q||p)) = 2^(-n(E_q[a]-H(q)))`. For a
prescribed mean `mu<2`, the cheapest (most likely) way is the tilted
geometric `q_mu` (mean `mu`, ratio `1-1/mu`), with

```
H(q_mu) = log2(mu) + (mu-1) log2(mu/(mu-1)),   I(mu) = mu - H(q_mu).
```

| mu | H(q_mu) | I(mu) bits/step | density factor/step |
|---|---|---|---|
| 1.2 | 0.780027 | 0.419973 | 0.747439 |
| 1.4 | 1.208369 | 0.191631 | 0.875615 |
| alpha=1.584963 | 1.505644 | 0.079319 | 0.946505 |
| 1.8 | 1.783937 | 0.016063 | 0.988928 |
| 2.0 | 2.000000 | 0 | 1 |
| 3.0 | 2.754888 | 0.245112 | 0.843750 |

So a segment that merely breaks even (`a_bar≈alpha`) is most likely to
have entropy `1.505644` bits/step (deficit `0.494356`, more than the
bare `0.415037` bound of §2) and density `≈2^(-0.079319 n)`, i.e.
factor `0.946505` per accel step, `0.9790` per original step under the
tilted clock (mean block `alpha+1=2.584963`). Extreme low entropy is
much rarer: all-ones (Mersenne run) has `H=0`, mean 1, `D=1` bit/step,
density exactly `2^-n`, growth `(3/2)^n`.

**Exact endpoint density [proved].** For fixed `n`,
`y_n=(3^n x+C)/2^A` with `C>0` depending only on the pattern. If
`2^A<3^n` then `y_n>x` for all large `x`; if `2^A>3^n` then `y_n>=x`
only for bounded `x` (density zero). Hence density of `{y_n>=x}` is
exactly `P(A_n < n alpha)` in the iid model, with rate `I(alpha)`
above. [checked exactly via `P(A_n<=m)=P(Bin(m,1/2)>=n)`:
`n=20: 7.480639e-2`, `n=50: 1.190990e-2`, `n=100: 5.212831e-4`,
`n=500: 6.934935e-14`; empirical rate `-(1/n)log2 P` decreases
`0.187035 (n=20) -> 0.087426 (n=500)` toward `I=0.079319`, the gap
being the `n^(-1/2)` prefactor. A lattice Bahadur–Rao prefactor was
tried and only matched within a factor `0.52–0.85` (floor/lattice
oscillation in `floor(n alpha)`); only the rate is claimed.]

**Comparison with journal `rho≈0.86374`.** Not a discrepancy:
`rho` is per run-stage for the stopping/endpoint event on the stage
clock (`-log2 rho = 0.2113` bits/stage), while `0.946505` is per accel
step for the fixed-`n` endpoint event. Tilting changes the mean stage
length, so naive conversion by mean clock ratio (2 accel/stage) is
wrong — same phenomenon the journal noted for `r≈0.965907` per bit vs
naive stage conversion. Different clocks, different LD optimizers.

## 4. What this does / does not say about one divergent orbit

**Necessary condition [proved].** If `x_n -> infinity` along accel
steps, then `x_n > 3^n x_0 / 2^(A_n)` gives
`A_n < n alpha + log2(x_0/x_n)`, so `limsup a_bar <= alpha`
(`<= alpha - gamma` if growth is exponential at rate `gamma`
bits/step). Hence empirical entropy `H(q_n) <= a_bar` has
`limsup <= 1.584963`, and block entropy rate likewise. A divergent
orbit *must* be low-entropy in this empirical sense; it cannot look
typical. Same for an orbit that never drops below its start
(`A_n < n alpha` for all `n`). For mere unboundedness with returns to
small values, the bound holds only along peak subsequences; the whole
prefix could still look near-typical if peaks are sparse.

**Why entropy cannot exclude it [proved obstructions].**

1. *Zero-entropy exceptional orbits exist in `Z_2` and as segments.*
   `-1` is a fixed point of `T` on `Z_2` with `a=(1,1,...)`, `H=0`,
   mean 1. `{-5,-7}` is a 2-cycle with pattern `(1,2)`, mean 1.5,
   block entropy 0. The trivial positive cycle `a=(2,2,...)` has
   `H=0`, mean 2. A hypothetical nontrivial positive cycle has mean
   slightly *above* `alpha` (product formula) and block entropy 0.
   So any claim "every orbit has entropy rate `>1.505644`" is false,
   and block entropy does not separate trivial cycle, hypothetical
   cycle, and divergent orbit.
2. *Arbitrarily long low-entropy segments occur in positive orbits.*
   Every finite pattern is realized by a full residue class mod
   `2^(A+1)` (any representative works: lifting `x` by `2^(A+1)`
   perturbs each `x_i` by a multiple of `2^(a_i+1)` or more).
   E.g. `x=2^64-1` gives 63 ones then `a=9` [checked]. No finite-time
   entropy lower bound can hold; only infinite persistence is at issue,
   which is the original problem restated.
3. *Exceptional set is small but huge.* The set
   `E={limsup a_bar <= alpha}` (containing all never-descending and
   divergent exponent sequences) has Haar measure zero and Hausdorff
   dimension, in sequence metric `2^-n`, at most
   `H(q_alpha)=1.505644` of a maximum 2 [proved upper bound: count
   compositions `sum_{A<=n alpha} C(A-1,n-1)`, dominant term rate
   `H(q_alpha)`]; in the `Z_2` metric at most
   `H(q_alpha)/alpha = 0.949956 < 1` [same counting with cylinder
   diameters `2^-(A+1)`; the variational max over `A/n<=alpha` is at
   `A/n=alpha`]. Matching lower bounds (dimension exactly these
   values, via `q_alpha`-typical sequences) are standard
   Eggleston/Billingsley-type results [cited, not proved here;
   unbounded alphabet needs a truncation step]. So `E` is a
   measure-zero, dimension-`<1` set that still has cardinality of the
   continuum in `Z_2`. Positive integers are countable: dimension and
   entropy arguments of this type can never exclude a single one.
   This is the entropy face of the journal's repeated conclusion:
   density/Haar/transfer-operator methods prove "almost all", and the
   exceptional set they leave is exactly where a counterexample would
   live.

**What would suffice [idea].** Proving `liminf a_bar > alpha` for
every positive orbit (plus control of the `+1` correction when `x_i`
is small) would rule out divergence — but that is essentially the
conjecture itself, and cycles satisfy it only barely (mean `>alpha`
by `O(1/x_min)`). Entropy adds nothing beyond the mean here, because
`H<=mean` with equality only at the typical law.

## 5. Computational check [checked]

Script `experiments/track-c/trackC_entropy_2026-12-29.py`, deterministic seed.

**(a) Fixed horizon, many starts (preferred design).** 4000 random
512-bit odd starts, first 100 accel steps each (`N=400000`, max
`sum A=289 << 512`, so finite-bit truncation of Haar is negligible):
mean `a=2.006353`, plug-in `H=2.006299` bits (theory 2; both `+2.8`
sigma of the iid sampling sd `sqrt(2/N)=0.002236` — one seed
fluctuation, and necessarily the *same* fluctuation, see bias note).
Frequencies match `2^-a` (a=1: 0.498123 vs 0.5; a=2: 0.250685 vs
0.25; a>=9: 0.004000 vs 0.003906). Grouped alphabet `1..7,>=8`:
`H=1.990174` vs theory `1.984375`; grouped pair entropy `3.980563`
vs `3.968750`; conditional `H(next|cur)=1.990390` vs `1.984375` —
consistent with independence. Per-start mean sd `0.142110` vs iid
`0.141421`. Fraction with `a_bar<=alpha`: `0.074250 / 0.012000 /
0.000750` at horizons `20/50/100` vs exact model
`0.074806 / 0.011910 / 0.000521`.

**(b) Long orbits to 1.** 20 random 4096-bit odd starts followed to 1:
lengths 9207–10768 accel steps, pooled 196476 steps, mean
`a=2.001893`, plug-in `H=2.001841`, freq `a=2` is `0.249293`.
Per-orbit `H` range `1.9642–2.0273`, tracking per-orbit mean.

**(c) Small orbit sanity.** `x=27`: 41 accel steps, mean `1.7073`,
plug-in `H=1.6315` — a growth-flavoured, low-entropy segment, as
expected for a famous climber; small-sample bias applies.

**Estimator bias discussion.**

- Plug-in entropy is biased *down* by about `(K-1)/(2N ln 2)` bits
  (Miller–Madow). Here `K=20` distinct values, `N=400000`:
  correction `+3.43e-5` bits — 65x smaller than sampling sd
  `0.002236`. Bias is negligible at this scale; variance dominates.
  For pair/block entropy the category count squares/cubes: grouping
  the tail (`>=8`, which lowers true `H` by exactly `0.015625` bits)
  keeps `K=64` pairs and bias `~1.15e-4`. Ungrouped block entropy
  from one orbit would be severely downward-biased (sparse cells,
  unseen tail); do not use it.
- Identity `H_hat = mean_hat - D(q_hat||p)` (from §2): the empirical
  entropy estimate is *not* independent evidence beyond the empirical
  mean; here `D(q_hat||p)=5.4e-5` bits. Reporting both as separate
  confirmations would double-count.
- Censoring biases are the real danger, not plug-in bias: stopping at
  absorption (design b) conditions on descent and randomizes length
  (length-biased pooling across starts; terminal step into 1 always
  has `a=2`, 1 per orbit, negligible here); keeping only survivors at
  a horizon would bias mean/entropy down toward the tilted law;
  including post-absorption steps (`a=2` forever at 1) would bias
  toward `H=0`. Fixed-horizon-from-large-starts (design a) avoids all
  three and is the estimator that actually tests the Haar model.
- Steps within one start are iid only under the model being tested;
  per-start dispersion (sd `0.142110` vs `0.141421`) is the honest
  check that no extra within-orbit correlation is visible at this
  scale.

## 6. Summary: tested / proved / failed / next

- **Proved:** exact iid cylinders; `H=2` bits/accel step, `2/3`
  bits/original step (renewal/Abramov cited); `D(q||p)=E_q[a]-H(q)`;
  growth segments have `H<=a_bar<alpha`; LD rate `I(alpha)=0.079319`
  bits/accel step with optimal entropy `1.505644`; exact endpoint
  density `P(A_n<n alpha)`; divergent orbit must have
  `limsup a_bar<=alpha` and empirical entropy `<=alpha`; exceptional
  set Hausdorff dimension `<=0.949956` in `Z_2`.
- **Checked:** cylinder proportions exact mod `2^12`; exact LD
  probabilities to `n=500`; empirical entropy/mean/frequencies/pairs
  from 4000x100 fixed-horizon steps and 20 long orbits, all matching
  theory within sampling error; Mersenne run `2^64-1`.
- **Failed / does not work:** entropy lower bounds for all orbits
  (false: 1-cycle, `-1`, `{-5,-7}`, arbitrary finite patterns);
  entropy as a substitute for drift (lossy by exactly `D`);
  dimension/measure smallness excluding a single positive integer
  (exceptional set is still continuum-sized in `Z_2`); Bahadur–Rao
  prefactor not verified (lattice oscillation), rate only.
- **Next step [idea]:** unify the three clocks via a pressure
  function: tilted kernel with weight `2^(-theta a)` (resp. stage
  weight) whose log spectral radius Legendre-transforms to `I(mu)`
  and whose minimum gives journal `rho`; check whether the stage
  operator's pressure root reproduces `kappa0≈0.52421`. Alternatively
  formalize the cylinder-iid + `D=E-H` identity in Lean (elementary,
  finite patterns only). Neither is expected to touch a single
  divergent orbit.
