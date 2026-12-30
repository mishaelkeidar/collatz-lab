# Track B — Bit-run distribution along orbits (29 Dec 2026, late afternoon)

Exploratory session for מישאל. No proof of Collatz, no novelty claim.
Script: `experiments/track-b/trackB_bitruns_2026-12-29.py` (seeded, exact integer arithmetic,
runs in ~58 s, all assertions pass). Every claim is labeled **proved**,
**computationally checked**, or **idea/estimate**, with its domain.
Controls throughout: random odd numbers of the same bit length (paired, or
exact expectations), and the `3n-1` map. Conditioning (survival / endpoint /
pooling) is treated as a trap to be measured, not a signal.

## 0. Setup

For odd `x`, `T(x) = (3x+1)/2^a`, `a = v2(3x+1) >= 1`; control
`T-(x) = (3x-1)/2^a`, `a = v2(3x-1)`. Run statistics of the binary expansion
(no leading zeros): `L` bit length, `R` number of maximal runs
(`R1` one-runs, `R0` zero-runs; since `x` starts and ends with `1`,
`R1 = R0 + 1`, `R = 2R0 + 1`), `M` max run length (`M1, M0` separately),
`lead` leading-ones run, `trail` trailing-ones run.

**Headline.** Runs split into three regimes with opposite behaviour.
(i) *Bottom-up* runs (trailing end) are exactly invariant in density and
rigid pointwise: `trail` counts down deterministically. (ii) *Top-down*
runs (leading end) are not invariant at all: the leading-run distribution
rotates with the mantissa by `n·log2(3)`, producing a proved, oscillating
deficit against size-matched random odd numbers (mean `lead = 5/3`, not 2,
after one step). (iii) *Whole-number* statistics `R, M` of orbit elements
match size-matched random odd numbers up to `O(1)` boundary effects
(not `O(L)`), identically for `3n-1`; but pointwise one step is wildly
asymmetric: `R` can collapse from `~L` to 1 yet at most triples
(**proved** `R(T(x)) <= 3R(x)`, sharp), while `M` can jump from 2 to
arbitrary yet drops by at most 2 (**proved** `M(T(x)) >= M(x) - 2`, sharp).
Nothing here separates a single divergent orbit; §6 states the gap.

Random-odd baseline (**proved**, uniform odd `L`-bit `x`, `L >= 3`):
`E[R] = (L+1)/2`; `P(R = r) = C(L-1, r-1)/2^(L-2)` for odd `r`, else 0
(transition positions among `L-1` adjacencies, even #transitions);
`E[lead] = E[trail] = 2` exactly (bit reversal symmetry);
`P(trail >= s) = 2^(1-s)` for `1 <= s < L`; `E[M]` by DP in the script
(e.g. `≈ 8.17` at `L ≈ 231`, `≈ log2 L + O(1)`).

## 1. Proved: trailing runs are rigid; bottom-up distribution invariant

**Lemma 1 (trail = v2(x+1), countdown).** For odd `x`,
`trail(x) = v2(x+1) =: t`. If `t >= 2` then `a(x) = 1` and
`trail(T(x)) = t - 1` exactly. If `t = 1` then `a(x) >= 2`.
*Proof.* `T(x) + 1 = (3x+3)/2 = 3(x+1)/2` when `a = 1`, and `a = 1` iff
`x ≡ 3 (mod 4)` iff `t >= 2`. ∎
So a trailing-ones run is a deterministic countdown timer for the initial
climb (journal: run of `a_i = 1` has length `t - 1`), and
`trail(y) >= s` iff the next `s-1` exponents of `y` are all `1`
(induction on Lemma 1). The reset value after the countdown is *not*
determined by `(trail, a)`: **counterexamples** (script) — `trail = 1, a = 2`
with `trail(T(x)) = 1,2,3,4,5,6,7,8` at `x = 1,25,9,105,41,425,169,1705`.

**Lemma 2 (low-bit invariance in density).** For each `k >= 1` and odd
residue `r mod 2^k`, `{odd x : T(x) ≡ r (mod 2^k)}` has density
`2^(1-k)` among odd `x` — the same as `{x ≡ r}`.
*Proof.* Split by `a = a(x)`: `T(x) ≡ r (mod 2^k)` with given `a` iff
`3x + 1 ≡ 2^a r (mod 2^(a+k))`, one residue class for `x` modulo `2^(a+k)`
(3 invertible; `x` automatically odd, `v2(3x+1) = a` automatic since `r`
odd), of density `2^(1-a-k)` among odd `x`. Sum over `a >= 1`:
`2^(1-k)`. ∎
Hence *every* statistic depending only on finitely many low bits — the
bottom-up run-length sequence `(trail, first zero-run, next one-run, …)`
truncated at any fixed height, `trail` itself — has exactly the same
distribution for `T(x)` (and `T^n(x)`) as for `x`, in density. In
particular `P(trail(T(x)) = j) = 2^-j` in density. **Computationally
checked:** exact counts over odd `x < 2^18` match `2^-j` to `<= 1.5e-5`
for `j <= 8`, for both `x` and `T(x)`. This is the 2-adic side; it says
nothing about leading/whole-number runs, which are archimedean.

## 2. Proved: one step `x -> T(x)` via `3x+1 = x + 2x + 1`

Write the addition `x + 2x + 1` bit by bit: `s_i = x_i ⊕ x_{i-1} ⊕ c_i`,
`c_{i+1} = majority(x_i, x_{i-1}, c_i)`, `c_0 = 1`, `x_{-1} = 0`.
Within an `x`-run of bit `b`, length `l`, carry-in `c`, the `s`-segment
(bottom to top) is

```
l=1: [1-c]      l=2: [1-c, c]      l>=3: [1-c, c, b, b, ..., b]
```

(carry is unchanged at the first, differing, position; then forced to `b`),
and carry-out is `c` if `l = 1`, else `b`. Division by `2^a` afterwards
just deletes the trailing zero-run of `3x+1`.

**Lemma 3 (max run drops by at most 2; sharp).**
`M(T(x)) >= max(1, M(x) - 2)`, and separately `M1(T(x)) >= M1(x) - 2`,
`M0(T(x)) >= M0(x) - 2`.
*Proof.* Take a run of bit `b`, length `m >= 3`, starting at position `l`.
By the segment formula, `3x+1` has `b`'s at positions `l+2 … l+m-1`
(`m-2` of them), and `s_l, s_{l+1}` are opposite bits. The division shift
is by `a`; if `a > l+2` then bits `0 … l+2` of `3x+1` are all zero,
contradicting `s_l ≠ s_{l+1}`. So `a <= l+2`, the `b`-segment survives
the shift intact (merging with a neighbouring `b`-run only lengthens it),
giving a `b`-run of length `>= m-2` in `T(x)`. For `m <= 2` it is trivial.
Sharp: `x = 33 = 100001`, `M0 = 4`, `T(x) = 25 = 11001`, `M = 2`;
`x = 113 = 1110001`, `M1 = 3`, `T(x) = 85 = 1010101`, `M1 = 1`. ∎

**Lemma 4 (run count at most triples; sharp).** `R(T(x)) <= 3R(x)`.
*Proof.* Count transitions of `s = 3x+1`. State before an `x`-run:
`(carry-in c, previous s-bit p, run bit b)`. Only six states are reachable
from the initial run (`b = 1, c_0 = 1`); with potentials
`Φ(0,1,0) = Φ(1,0,1) = 0`, `Φ(0,1,1) = Φ(1,0,0) = -1`,
`Φ(0,0,1) = Φ(1,1,0) = -2`, a finite check over the 18 transitions
(state × `l ∈ {1,2,>=3}`, segment formula above) gives
`weight = (boundary transition) + (internal transitions)
        <= 3 + Φ(next) - Φ(state)`,
the initial run satisfies `weight <= 3 + Φ(next)`, and the top tail
(bits `L, L+1` of `3x+1` are `[1-c, c]`, leading zeros excluded) satisfies
`tail weight + Φ(final) <= 0`. Summing: `transitions(3x+1) <= 3R(x)`, so
`R(3x+1) <= 3R(x) + 1`, and deleting the trailing zero-run gives
`R(T(x)) = R(3x+1) - 1 <= 3R(x)`. The script asserts the full table.
Sharp: blocks `111` separated by `000`,
`x = Σ_{j<r} 7·2^(6j)` (e.g. `455 = 111000111`, `R = 3`) gives
`T(x) = 683 = 1010101011`, `R = 9 = 3R(x)`; also `x = 3 -> 5`. ∎

**No reverse bounds (explicit families, proved by direct computation).**
- `R` collapse, arbitrary: alternating `x = (2^(2n) - 1)/3 = 101…101`
  (`R = 2n-1`, `M = 1`) has `3x + 1 = 2^(2n)`, `T(x) = 1`, `R = 1`.
- `M` and `lead` jump, arbitrary: for odd `m >= 5`,
  `x = (2^(m+2) - 5)/3 = 1 + Σ_{odd i, 3<=i<=m} 2^i`
  (e.g. `169 = 10101001`, `M = 2`, `lead = 1`) has `3x + 1 = 4(2^m - 1)`,
  `T(x) = 2^m - 1`, `M = lead = m`.
- `lead` collapse, arbitrary: Mersenne `x = 2^m - 1` (`lead = trail = m`)
  gives `T(x) = 3·2^(m-1) - 1 = 10111…1`, `lead = 1`, `trail = m - 1`.
  Leading run is fragile both ways; trailing run is a countdown. The
  asymmetry is exactly low-bit (2-adic) vs high-bit (archimedean).
- Run *distribution* without position determines nothing:
  `57 = 111001` and `39 = 100111` have the same run-length multiset
  `{3,2,1}`, same `L, R, M`, but `trail` 1 vs 3, `a` 2 vs 1,
  `T(57) = 43` (descent) vs `T(39) = 59` (climb).

**Computationally checked:** Lemmas 1, 3, 4 and the trail↔exponent
equivalence exhaustively for odd `x < 2^18`; worst `M`-drop in range is
exactly 2 (`x = 33`), worst `R`-ratio exactly 3.

## 3. Proved (asymptotic): leading run rotates with the mantissa

**Lemma 5.** Fix `n`, let `x_0` be uniform odd `L_0`-bit, `L_0 → ∞`.
Write `θ = log2(x_0 / 2^(L_0-1)) ∈ [0,1)` for the log-mantissa; its density
is `(ln 2)·2^θ`. Then the log-mantissa of `x_n = T^n(x_0)` is
`θ_n = {θ + n·log2(3)} + o(1)` (the `+C` in `x_n = (3^n x_0 + C)/2^A` is
relatively negligible; division by `2^A` does not move the mantissa), and
`lead(x_n) >= s` iff `θ_n >= log2(2 - 2^(1-s))` for `s >= 2`. Hence
`E[lead(x_n)] → E_lead({n·log2 3})`, an explicit oscillating function:
`n=1: 5/3` (deficit `-1/3` vs random-odd 2; `P(lead >= 2) = 1/3`, not
`1/2`), `n=2: -0.111`, `n=12: -0.014`, `n=60: -0.066`, `n=100: -0.291`.
Averaged over `n` (rotation equidistributes), `E[lead] → 1.792`, deficit
`-0.208`. Size-matching does not remove this: conditioning on `L(x_n)`
constrains `A` and the integer part, not the mantissa rotation (low bits
vs mantissa of `x_0` are asymptotically independent). Same for `3n-1`
(`3^n x_0 - C'`): identical leading-run law. ∎ (sketch as stated;
finite-`L_0` corrections are `O(2^-L_0)`-relative in the mantissa plus
discreteness, invisible at the sizes below.)

So orbit elements are *not* distributed as random odd numbers of the same
size at the top end, in a proved, quantitative, purely archimedean way —
the mirror image of Lemma 2. Any claim "orbit elements look random at
fixed size" is false for `lead` and must be restricted to interior/bottom
statistics, with `O(1)` tolerances.

## 4. Computationally checked: clean ensembles vs size-matched controls

Design: random odd starts, *fixed horizon*, one element per orbit, no
survival/endpoint conditioning; comparison against random odd of the same
`L` (paired) or exact random-odd expectations (`R, lead, trail`).

Clean ensemble, 256-bit starts, `N = 30000`, `n = 60` (mean `L = 231.1`):

| stat | Collatz mean | paired diff vs rand-odd same L | 3n-1 paired diff |
|------|-------------:|-------------------------------:|-----------------:|
| R    | 115.93 | -0.197 (se 0.061) | -0.145 (se 0.062) |
| M    | 8.19   | +0.028 (se 0.015) | +0.010 (se 0.015) |
| M1   | 7.21   | +0.024 (se 0.015) | +0.011 (se 0.015) |
| M0   | 7.19   | +0.020 (se 0.015) | +0.013 (se 0.015) |
| lead | 1.934  | -0.064 (se 0.011) | -0.065 (se 0.011) |
| trail| 2.002  | +0.014 (se 0.012) | +0.011 (se 0.012) |

`lead` deficit matches Lemma 5 theory `-0.066` and is identical for
`3n-1`, as predicted. `trail` matches invariance (Lemma 2). `R, M`
deviations are `O(0.1)`, i.e. boundary-layer size, against
`sd(R) ≈ 7.6` at this `L`. (Paired `R` diff `-0.197` vs exact-expectation
diff `-0.134` (se 0.044): the difference is paired-control sampling noise;
exact-expectation diffs are primary where available.)

Horizon scan (same starts; diff vs exact random-odd expectation):

| n | mean L | R diff | lead diff | lead theory | P(lead>=2) | theory | trail diff |
|--:|-------:|-------:|----------:|------------:|-----------:|-------:|-----------:|
| 0 | 256.0 | -0.019 | -0.008 | 0.000 | 0.499 | 0.500 | -0.007 |
| 1 | 255.7 | +0.260 | -0.335 | -0.333 | 0.333 | 0.333 | +0.001 |
| 2 | 255.2 | -0.099 | -0.108 | -0.111 | 0.447 | 0.444 | -0.010 |
| 3 | 254.8 | +0.147 | -0.296 | -0.296 | 0.404 | 0.407 | -0.000 |
| 5 | 253.9 | +0.051 | -0.189 | -0.173 | 0.469 | 0.473 | -0.001 |
| 10 | 251.9 | +0.087 | -0.255 | -0.249 | 0.441 | 0.445 | -0.000 |
| 12 | 251.0 | +0.012 | -0.024 | -0.014 | 0.491 | 0.493 | +0.014 |
| 20 | 247.8 | +0.162 | -0.300 | -0.308 | 0.384 | 0.384 | -0.010 |
| 40 | 239.5 | +0.046 | -0.238 | -0.241 | 0.382 | 0.379 | -0.002 |
| 60 | 231.1 | -0.134 | -0.066 | -0.066 | 0.468 | 0.467 | +0.002 |
| 100 | 214.6 | +0.111 | -0.290 | -0.291 | 0.359 | 0.355 | -0.003 |

(se ≈ 0.045 for `R`, 0.007–0.008 for `lead/trail`.) `lead` tracks the
rotation theory at every horizon; `trail` is null at every horizon;
`R` diff oscillates in `[-0.13, +0.26]` with no growth in `n` or `L`
(size scaling at `n = 60`: `L_0 = 64`: `R` diff `-0.088`, `lead` `-0.040`;
`L_0 = 1024`: `R` diff `+0.080` (se 0.158), `lead` `-0.070` vs theory
`-0.066`). **Idea/estimate:** `R` diff has a limit constant depending on
`n` (top mantissa layer + bottom exponent layer, interior random), not
derived here.

One step from random 256-bit `x`, stratified by `a` (fractions
`0.499/0.247/0.127/0.127` for `a = 1/2/3/>=4`, matching `2^-a`):
mean `ΔL = +0.67/-0.33/-1.33/-3.36`; mean `ΔR = +1.15/+0.11/-0.92/-2.97`
— in every stratum `R(T(x))` exceeds the size-matched random expectation
by `+0.17…+0.31` (addition creates transitions; cf. Lemma 4), so the
naive prediction `ΔR ≈ ΔL/2` fails by `~+0.3` per step at `n = 1` and
the surplus does not accumulate (horizon scan: it oscillates away).
Mean `ΔM ≈ 0` in every stratum (`-0.03…0.00`), despite Lemma 3's
one-sided pointwise bound and arbitrary upward jumps: typical `M` is
preserved, extremal `M` is not.

Exact enumeration, all `2^14` odd 16-bit starts (no sampling error;
diffs vs size-matched exact expectations, `TV_R` = total variation of the
`R`-distribution vs size-matched random mixture): `n=1`: `R +0.167`,
`M -0.029`, `lead -0.333`, `trail +0.000`, `TV_R 0.033`; `n=10`:
`R +0.119`, `M -0.070`, `lead -0.256`, `trail -0.035`, `TV_R 0.016`;
`n=20, 40` show absorption contamination (mean `L` 8.3, 4.7; many orbits
already at 1 — fixed horizon no longer clean when horizon ≳ size).
`lead` diffs again match Lemma 5 (`-0.333/-0.112/-0.176/-0.256` at
`n = 1/2/5/10` vs theory `-0.333/-0.111/-0.173/-0.249`).

## 5. Conditioning traps, measured (adversarial controls)

- **Future-growth conditioning fakes trailing regularity.** 128-bit
  starts, `n = 24`, condition `x_24 >= x_0` (7.3% survive). Midpoint
  `x_12` unconditional: all stats null vs size-matched random
  (`|z| <= 1.4` except `M0` `z = 2.9`, one of six stats). Midpoint
  growth-conditioned: `trail` diff `+0.76` (mean 2.76, `z = 20`) — forced,
  since `trail >= s` iff next `s-1` exponents are 1 and growth favours
  small exponents — with knock-on `M1 +0.18`, `R -0.34`. Endpoint `x_24`
  growth-conditioned: everything null again (`trail` diff `-0.01`),
  because `trail` depends on *future* exponents, independent of the past
  conditioning. Same fake-regularity mechanism as the journal's
  compression/survivor results, now in run language.
- **Pooling small orbits fakes top-end regularity.** Odd starts `< 20000`,
  all elements until 1 pooled (336,622 elements, mean `L = 9.7`, 3.0%
  equal to 1): diffs vs size-matched expectation `R +0.030`, `M +0.103`,
  `lead -0.269`, `trail -0.014` (naive se's ~0.002, understated —
  elements correlated). Excluding 1s barely moves them. The `lead`
  deficit is the Lemma 5 rotation averaged over step index (theory
  average `-0.208`) plus small-size/endpoint/indegree weighting; it is
  not evidence about any individual orbit. `M` excess `+0.10` at mean
  `L ≈ 10` vs `+0.03` in the clean large ensemble is likewise a
  small-size/pooling artifact, not a bulk effect.
- **`3n-1` control:** clean-ensemble run statistics are indistinguishable
  from Collatz (table in §4), including the proved `lead` deficit.
  Since `3n-1` has nontrivial cycles, no statistic measured here can
  distinguish the two maps — run distribution alone cannot exclude
  cycles, let alone divergence.

Naive claims broken, collected: "orbit elements look like random odd
numbers of the same size" (false at the top end, Lemma 5; true only
bottom/interior up to `O(1)`); "`R` drifts like `ΔL/2`" (off by `~+0.3`
at one step, oscillates thereafter); "max run shrinks under `T`"
(jumps arbitrary; only the drop is bounded, Lemma 3); "run count is
roughly preserved" (collapses `2n-1 -> 1`, triples `R -> 3R`);
"long trailing run means atypical orbit" (it is a countdown timer with
geometric reset, Lemmas 1–2; atypical only under future conditioning,
which manufactures it).

## 6. Gap to excluding a single divergent orbit

Everything distributional here is density/ensemble: Lemmas 2 and 5 are
statements about almost all starts, and §4 deviations are `O(1)` against
`O(sqrt L)` fluctuations. A single divergent orbit needs
`limsup A_n/n <= log2(3)` — an exponent sequence in the measure-zero
exceptional set (journal: Hausdorff dimension `< 1` in `Z_2`). Its run
statistics are unconstrained by anything above: finite segments of
*any* exponent pattern, hence any prescribed sequence of `trail` resets,
are realised by a residue class (cylinder), and Lemmas 3–4 permit `R` to
collapse or triple and `M` to jump at every step, so no run statistic
tested has a monotone or Lyapunov property along individual orbits.
The `3n-1` control makes the point sharp: identical clean run
distributions, different cycle structure. What run analysis does give is
exact bookkeeping of *where* information lives — bottom bits = future
exponents (rigid), top bits = mantissa rotation (archimedean), interior
= random up to `O(1)` — which is a map of why distributional arguments
stop where they do, not a step past that point.

## 7. What was tested / proved / failed / next step

- **Tested:** run-length/count/max/leading/trailing distributions of
  orbit elements vs size-matched random odd numbers and `3n-1`, in exact
  enumeration (16-bit starts), clean fixed-horizon ensembles (256-bit,
  `n` to 100; size scaling 64–1024 bits), one-step stratification by `a`,
  and two conditioning traps (growth survivors, pooled small orbits).
- **Proved:** `trail = v2(x+1)` countdown and reset non-determinism;
  exact low-bit/bottom-up distributional invariance in density (Lemma 2);
  `M(T(x)) >= M(x) - 2` and `M1/M0` versions, sharp (Lemma 3);
  `R(T(x)) <= 3R(x)`, sharp, via finite-state potential (Lemma 4);
  arbitrary `R` collapse, `M`/`lead` jump, `lead` collapse families;
  leading-run mantissa-rotation law with oscillating deficit, `5/3` at
  `n = 1` (Lemma 5, asymptotic in start size, fixed `n`).
- **Failed / broken:** size-matched randomness at the top end;
  `ΔR ≈ ΔL/2`; every monotone run claim; pooled/survivor "regularity"
  (manufactured by conditioning); distinguishing Collatz from `3n-1` by
  run distribution.
- **Next step:** (a) Lean-formalise Lemmas 3–4 (segment formula +
  6-state potential table is finite and formalisation-friendly);
  (b) derive the `n`-dependent `O(1)` constant for the `R` diff
  (boundary-layer analysis: mantissa layer + exponent layer) or show it
  has no limit; (c) position-resolved runs (run length vs height) —
  the permutation pair in §2 shows position, not distribution, is where
  dynamics lives, and `trail`/`lead` are its two ends.
