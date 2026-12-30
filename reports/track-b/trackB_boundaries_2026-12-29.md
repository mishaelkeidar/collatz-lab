# Track B — Boundaries between behavior regions (29 Dec 2026, late afternoon)

Exploratory session for מישאל. No proof of Collatz, no novelty claim.
The finite-horizon characterizations below are elementary/known in essence
(Terras/Everett cylinder machinery); the first-crossing question is Terras's
coefficient-stopping-time (CST) conjecture, which is open in general.
Script: `experiments/track-b/trackB_boundaries_2026-12-29.py` (runs in ~4 s, exact integer
arithmetic; numpy int64 with range assertions). Every claim below is labeled
**proved**, **computationally checked**, or **idea/estimate**, with its domain.

## 0. Setup and regions

For odd `x`, `T(x) = (3x+1)/2^{a(x)}`, `a(x) = v2(3x+1) >= 1`.
For `s` accelerated steps with exponents `a_0,...,a_{s-1}`, `A = sum a_i`,
`S_j = a_0+...+a_{j-1}`:

```
T^s(x) = (3^s x + C)/2^A,   C = sum_{j=0}^{s-1} 3^{s-1-j} 2^{S_j} > 0.
```

`alpha = log2 3`, `A0(s) = floor(s*alpha)+1`, so `2^A > 3^s iff A >= A0(s)`
("coefficient descent"). Regions (odd `x > 1` unless stated):

- `E_s = {A_s >= A0(s)}` — coefficient region at exact step `s`;
- `D_s = {T^s(x) < x}` — actual descent at exact step `s`;
- `G_s = {A_j >= A0(j) for some j <= s}` — coefficient first crossing `<= s`;
- `F_s = {T^j(x) < x for some j <= s}` — actual first descent `<= s`;
- `tau(x)` = first `j` with `T^j(x) < x` (accelerated stopping time);
- peak ratio `P(x) = max_{1<=j<=tau(x)} T^j(x)/x`.

**Headline answer.** Finite-horizon boundaries are *sharp*: `E_s, G_s` are
exact unions of residue classes modulo `2^{A0(s)}`, and `D_s, F_s` differ
from them by only *finitely many* small exceptions. For `s <= 30` this is
settled completely here (bound + exhaustive check): `F_s = G_s` exactly, and
`D_s = E_s` exactly except `s = 17, 29`, where `D_s` is provably *not*
periodic modulo any `2^k`. The infinite-horizon boundary (never descend /
survival in `Z_2`) is genuinely *fractal*: a perfect, nowhere-dense Cantor
set of Hausdorff dimension `>= 1/3` (numerical pressure estimate `~0.91`).
Naive boundaries in `(log2 x, v2(x+1))` or modulo `3^j` fail on both sides
arbitrarily far out, with explicit families.

## 1. Proved: coefficient regions are sharp periodic sets

**Lemma 1 (cylinders, known).** A prescribed exponent vector
`(a_0,...,a_{s-1})` with sum `A` is realized exactly by one odd residue
class modulo `2^{A+1}`; its density among odd `x` is `2^{-A}`.
*Proof sketch.* If `x' = x + 2^{A+1} m` then inductively
`T^j(x') = T^j(x) + 3^j 2^{A+1-A_j} m`, and
`3T^j(x')+1 = (3T^j(x)+1) + 3^{j+1} 2^{A+1-A_j} m` where the second term has
2-adic valuation `>= A+1-A_j >= a_j+1` (for `j < s`), so `v2` is unchanged:
same vector. Conversely, two starts with the same vector satisfy
`3^s(x-x') = 2^A(y-y')` with `y-y'` even, so `2^{A+1} | x-x'`.
Existence is the standard Terras lift (each doubling of the modulus splits
a cylinder into the two possible next parities). ∎

Hence exponents are iid geometric in density: `P(a_i = j) = 2^{-j}` for any
fixed finite block (journal, tracks B/C of the memory/entropy session).

**Lemma 2 (truncation).** `x mod 2^{A0(s)}` determines whether
`A_s >= A0(s)`, and determines the exact vector if `A_s < A0(s)`.
*Proof.* Inductively maintain `T^j(x) mod 2^{A0(s)-A_j}` while `A_j < A0(s)`
(true at `j=0`). From that residue, `a_j = v2(3T^j(x)+1)` is either read off
exactly (if `a_j < A0(s)-A_j`) or detected to satisfy `a_j >= A0(s)-A_j`,
i.e. `A_{j+1} >= A0(s)`. In the exact case the next residue is determined
by dividing the known numerator residue by `2^{a_j}`. ∎

**Theorem 3 (proved).** `E_s` and `G_s` are unions of odd residue classes
modulo `2^{A0(s)}` (for `G_s`, apply Lemma 2 at each `j <= s`;
`A0(j) <= A0(s)`). Their densities among odd `x` are exactly

```
dens E_s = 1 - sum_{A=s}^{A0(s)-1} C(A-1, s-1) 2^{-A},
dens G_s = 1 - P(no j<=s has A_j >= A0(j))   (finite DP over surviving A),
```

the first because `P(A_s = A) = C(A-1,s-1) 2^{-A}` (compositions × Lemma 1).
Values (script §1): `dens E = 1/2, 1/2, 11/16, 0.656250, 99/128, ...`;
`dens G = 1/2, 5/8, 3/4, 0.796875, 109/128, 0.875, ...`;
survival `1 - dens G_s`: `0.5, 0.375, 0.25, 0.203125, 0.148438, 0.125,
0.110352, 0.089600, 0.079041, 0.064514, ..., 0.019254` at `s=20`.
Survival ratios oscillate (`0.849`–`0.926` for `s=10..19`) around the
journal's stage-clock `rho ~ 0.864` — different clock, no contradiction.

## 2. Proved: actual regions differ by finitely many exceptions

**Lemma 4 (threshold bound).** For any segment of length `s`,
`C/2^A <= (3/2)^s - 1`.
*Proof.* `C/2^A = sum_j 3^{s-1-j} 2^{S_j-A}` and
`A - S_j = a_j+...+a_{s-1} >= s-j`, so the `j`-th term is at most
`3^{s-1-j} 2^{-(s-j)} = (1/2)(3/2)^{s-1-j}`. Summing the geometric series
gives `(3/2)^s - 1`. ∎

**Theorem 5 (proved).** Let
`X_s = ((3/2)^s - 1) / (1 - 3^s/2^{A0(s)})`.
For odd `x > X_s`: `T^s(x) < x iff A_s >= A0(s)`. Consequently
`D_s Δ E_s` and `F_s Δ G_s` are finite (contained in `x <= max_{j<=s} X_j`).
*Proof.* If `A_s < A0(s)` then `2^{A_s} < 3^s` and
`T^s(x) = (3^s x + C)/2^{A_s} > x` for every `x`. If `A_s >= A0(s)`, descent
is equivalent to `x > C/(2^{A_s} - 3^s)`, and by Lemma 4
`C/(2^{A_s}-3^s) = (C/2^{A_s})/(1 - 3^s/2^{A_s})
<= ((3/2)^s-1)/(1 - 3^s/2^{A0(s)}) = X_s`. ∎

`X_s` is small except near good rational approximations to `log2 3`:
`X_1=2.0, X_5=129.8, X_10=572.5, X_17=26017.5, X_20=17666.3,
X_27=426949.4, X_29=5174656.1` (largest for `s<=30`), `X_30=714079.1`.
Inside one cylinder the boundary is a single Archimedean threshold:
lifts `x_m = r + 2^{A+1} m` have `T^s(x_m) = T^s(r) + 3^s m`, so descent
flips exactly once as `m` grows (when `2^{A+1} > 3^s`). Sharp, not fractal,
at finite horizon — the only "fuzz" is finitely many small `x` where the
additive term `C` beats the coefficient.

## 3. Settled for s <= 30 (bound + exhaustive computation)

Script §2 checks all odd `x` in `[3, 5_200_000]` (which exceeds
`max_{s<=30} X_s = X_29 ≈ 5.17e6`) for all `s <= 30`, exact integer
arithmetic. Combined with Theorem 5 this *proves* (modulo the computation):

- **`F_s = G_s` for all `s <= 30`, all odd `x > 1`.** In range:
  2,581,948 of 2,599,999 odd `x` cross/descend by step 30, with
  `tau = coefficient-crossing time` in every case; zero mismatches.
  This is the finite case (crossing time `<= 30`) of Terras's CST
  conjecture. The general statement — first coefficient crossing always
  equals first descent — is **open**; nothing here proves it beyond
  crossing time 30, and a counterexample would have to cross first at
  some `j >= 31` with `x <= X_j`.
- **`D_s = E_s` for `s <= 30`, `s != 17, 29`** (odd `x > 1`; `x=1` is the
  trivial exception for every `s`, since `T^s(1)=1`, `A_s=2s>=A0(s)`).
- **`D_17 != E_17`: exactly 12 exceptions** (all `x <= X_17`), smallest
  `x=165`: `A_17 = 27 = A0(17)` but `T^17(165) = 167 > 165`.
  Note `165 -> 31` descends at step 1, then reclimbs through the
  27-trajectory (`31,47,71,...,2429,...`) and is still above start at
  step 17. Endpoint coefficient descent does **not** imply endpoint
  descent once an earlier descent + reclimb has occurred.
- **`D_29 != E_29`: exactly 56 exceptions**, smallest `x=313`:
  `A_29 = 46 = A0(29)`, `T^29(313) = 319 > 313`.
- Further endpoint exceptions verified in script: `x=313, s=41`
  (`A=65=A0(41)`, `T^41=325`) and `x=1071, s=46` (`A=73=A0(46)`,
  `T^46=1079`). The exceptional `s` values `17, 29, 41, 46` sit at
  near-convergents of `log2 3` (`27/17, 46/29, 65/41, 73/46`), where
  `1 - 3^s/2^{A0(s)}` is small and `C` can win. **Idea, not proved:**
  exceptions exist for infinitely many such `s` via reclimb segments;
  no construction is proved here.

**Corollary (proved).** `D_17, D_29` (and `D_41, D_46`) are not periodic
modulo `2^k` for any `k`. *Proof.* If `D_s` were periodic mod `2^k`, then
`D_s Δ E_s` would be periodic modulo `lcm(2^k, 2^{A0(s)})`; by Theorem 5
it is finite, and it is nonempty (165 resp. 313), but a nonempty periodic
set of odd integers is infinite — contradiction. ∎
So the exact-endpoint boundary is "eventually periodic with finitely many
defects", and the defects are exactly what destroys exact periodicity.
In `Z_2` terms: `D_s` is a clopen set (`E_s`) with finitely many points
added/removed; its topological boundary is that finite defect set.

## 4. Region map (computationally checked, odd x in [3, 2^22))

2,097,151 odd starts; all descend; max `tau = 141` at `x = 1126015`;
max peak ratio `73882.14` at `x = 3873535` (script §3).

- `P(tau=1) = 0.500000`, `P(tau<=2) = 0.625000`, `P(tau<=5) = 0.851562`,
  `P(tau>=10) = 0.079041`, `P(tau>=20) = 0.021998` — matching the exact
  densities `dens G_1, G_2, G_5`, survival at 9 and 19 to all printed
  digits (the range is a complete residue system mod `2^22`, and
  `F_s = G_s` is periodic mod `2^{A0(s)}`, `A0(19)=31 > 22`, hence the
  small discrepancy at `tau>=20`: 0.021998 vs density 0.022018).
- Peak: `P(P>1.5)=0.500000` (exactly the non-immediate half),
  `P(P>2)=0.286275`, `P(P>5)=0.103013`, `P(P>10)=0.043597`,
  `P(P>50)=0.008172`.
- By `v2(x+1)` (run length `t = v2-1`, §5): mean `tau` rises
  `1.000, 3.812, 5.630, 8.250, 10.538, 13.176, 15.571, ...` for
  `v2 = 1..7`; `P(tau>=10)` rises `0, 0.06030, 0.12061, 0.24121,
  0.38281, 0.56641, 0.73438`; `P(P>10)` is `0, 0.02465, 0.04934,
  0.09850, 0.16661, 0.27386`, then exactly `1` for `v2>=7`
  (forced: run peak ratio `> (3/2)^6 = 11.39`, §5). Caution: high-`v2`
  rows in a bounded range have truncated odd part `u`, so e.g. mean peak
  is non-monotone (`91.5` at `v2=8`, `86.6` at `v2=9`) — range artifact,
  not dynamics.
- By `log2 x` bin: proportions are already stable at bin 14–20
  (`P(tau>=10) = 0.07904`, `P(P>10) ≈ 0.0436`, mean `tau ≈ 3.48`).
  Size alone carries essentially no information about region — as it must,
  since finite-horizon regions are periodic (Theorem 3) and defects are
  finite (Theorem 5).
- By `x mod 9`: all nine classes agree to ~`1e-4`
  (`P(tau>=10) ∈ [0.07900, 0.07907]`, mean `tau ∈ [3.479, 3.495]`).
  **Proved** reason for fixed horizon: `F_s Δ G_s` finite and `G_s`
  periodic mod `2^{A0(s)}`, coprime to `3^j`, so by CRT the density of
  `tau > s` inside each mod-`3^j` class tends to the same survival
  density. Mod-3 coordinates are asymptotically irrelevant to every
  finite-horizon region.
- By `x mod 16`: classes `1,3,5,13` are in `E_2` (`min A_2 >= 4` over
  lifts), class `9` descends at step 1; together `G_2` = 5 of 8 classes,
  density `5/8`. Classes `7, 11, 15` are undecided at horizon 2:
  `P(tau>=10) = 0.12061, 0.12061, 0.39111`, mean `tau = 5.63, 5.62, 10.64`.
  This is the hierarchical picture: at resolution `2^k` some cylinders are
  decided, the rest split at finer resolution; undecided density at
  horizon `s` is exactly survival `1 - dens G_s -> 0`.

## 5. Proved: immediate descent and runs are exactly v2-boundaries

**Theorem 6 (proved).** For odd `x > 1`:
(i) `T(x) < x iff a(x) >= 2 iff x ≡ 1 (mod 4) iff v2(x+1) = 1`.
Density `1/2`. (If `a=1`, `T(x)=(3x+1)/2 > x`; if `a>=2`,
`T(x) <= (3x+1)/4 < x` for `x>1`; `a>=2 iff 3x+1 ≡ 0 mod 4 iff x≡1 mod 4`.)
(ii) The initial run of `a=1` steps has length exactly `t = v2(x+1)-1`:
writing `x = 2^{t+1} u - 1`, `u` odd, `T^t(x) = 2·3^t u - 1`
(since `T(z)+1 = (3/2)(z+1)` when `a(z)=1`), and the next exponent is
`1 + v2(3^{t+1}u - 1) >= 2`. Run peak ratio
`(2·3^t u - 1)/(2^{t+1} u - 1)` lies in `((3/2)^t, (2·3^t-1)/(2^{t+1}-1)]`,
decreasing in `u`. Hence `v2 >= S+1 ⇒ tau > S`, and `v2 >= 7 ⇒ P > 10`:
one-sided sharp thresholds. `P(v2 >= t+1) = 2^{-t}` among odd `x`.

So the *first* boundary is exactly a `v2` threshold; everything after the
first run is not (§6).

## 6. Failed: naive boundaries, broken on both sides arbitrarily far out

**Lift lemma (proved, with domain condition).** Fix a segment of length
`s` from `x_0` with coefficient ratios `R_j = 3^j/2^{A_j} > 1` for `j < s`
(no coefficient crossing before `s`). Then lifts
`x_m = x_0 + 2^{A_s+1} m` satisfy `T^j(x_m)/x_m -> R_j` for each `j <= s`
(same exponent vector by Lemma 1; `T^j(x_m) = T^j(x_0) + 3^j 2^{A_s+1-A_j} m`),
so `tau(x_m) >= s` for all large `m`, with `v2(x_m+1) = v2(x_0+1)` once
`A_s+1 > v2(x_0+1)`, and peak ratio tending to `max_{j<=s} R_j`.
If also `R_s < 1` then `tau(x_m) = s` for large `m`.

Counterexample families (script §4, all verified numerically):

1. **No `log x` threshold.** `phi(x) = 4x+1` satisfies `T(phi(x)) = T(x)`
   (since `3(4x+1)+1 = 4(3x+1)`), so `phi^k(27)` has `tau = 1` with
   `log2 x ≈ 44.8` at `k=20`, arbitrarily large. Lifts
   `27 + 2^60 m` have `tau = 37`, `v2(x+1)=2`, peak ratio `-> 105.332`
   (max coefficient `R_j`, `j<=37`; `27` itself: peak `113.963`),
   at `log2 x = 60.0, 63.3, 70.0` for `m=1,10,1000`. Both regions contain
   arbitrarily large `x` at the same log scale.
2. **No `v2` threshold (necessity fails).** The same lifts have
   `v2 = 2` (run length 1) yet `tau = 37`, peak ratio `> 105`.
   More generally, for any fixed `v >= 2` and any `S`, prescribed vectors
   (run `v-1`, then `a>=2`, then ones — deficit `A_j - j*alpha` stays
   negative) plus the lift lemma give arbitrarily large `x` with
   `v2(x+1)=v` and `tau >= S`, and with peak ratio arbitrarily large
   (append a long one-run after the `a>=2`). Only `v2=1` is decisive
   (Theorem 6), and large `v2` is merely sufficient.
3. **No linear boundary in `(log2 x, v2)`.** The late region
   `{tau >= 37}` contains the horizontal ray `v2=2, log2 x -> ∞`
   (lifts of 27) and the diagonal Mersenne family `x=2^{t+1}-1`,
   `v2 = t+1 ≈ log2 x`, `tau > t` (e.g. `t=20`: `x=2097151`, `tau=40`,
   peak ratio `3325.258`); the immediate region contains `v2=1`,
   `log2 x -> ∞`. No line `v2 = c·log2 x + d` separates them: for
   `c > 0` the `v2=2` ray eventually lies below the line yet is late;
   for `c <= 0` the `v2=1` ray lies above it yet is immediate.
4. **No mod-`3^j` boundary.** Lifts `27 + 2^60 m` hit every residue mod 9
   (step coprime to 9) with `tau = 37` in each (verified); CRT likewise
   gives `tau=1` examples in each mod-`3^j` class. Combined with the CRT
   density argument (§4), mod-3 coordinates neither separate nor bias
   finite-horizon regions.
5. **No fixed mod-`2^k` decision for `tau`.** Decided cylinders exist
   (e.g. `x≡1 mod 4`: `tau=1`), but the class `x ≡ -1 (mod 2^k)` contains
   `x = 2^{S+1}-1` with `tau > S` for any `S`, and also points with
   `tau = k` exactly (prescribe ones for `k-1` steps then a huge exponent;
   take the representative `> X_k`, Theorem 5). Resolution must grow with
   horizon: `tau > s` is decided mod `2^{A0(s)}` up to finite defects,
   and at any fixed resolution the undecided density is positive.
6. **Endpoint coefficient boundary is false in general** (`D_s = E_s`
   fails at `s=17,29,41,46`, §3), while the first-crossing version
   (`F_s = G_s`, Terras CST) is unproved in general — the adversarial
   distinction the mechanism exists to catch. Any claim of the form
   "`2^A > 3^s` implies descent at step `s`" must specify *first*
   crossing and carry the CST caveat, or carry `x > X_s`.

**Scaling self-similarity (proved).** Three exact scalings, none of which
preserves the Archimedean regions: (a) cylinder lifts
`x -> x + 2^{A+1} m` preserve the exponent vector, shift the landing by
`3^s m`, and cross the descent threshold exactly once in `m`;
(b) `phi(x)=4x+1` merges onto `T(x)` and maps *everything* into the
immediate-descent region (`phi^k(x) -> -1/3` in `Z_2`);
(c) run scaling `x = 2^{t+1}u-1 -> peak 2·3^t u-1` (§5).
Boundary behavior is 2-adically self-similar but Archimedeanly
threshold-like; that mismatch is exactly the finite-defect phenomenon.

## 7. Infinite horizon: the boundary is a Cantor set (proved structure)

Let `S = {x ∈ Z_2, x odd : A_j(x) <= j·alpha for all j>=1}` — never
coefficient-descends. (Exponent sequences of 2-adic points are defined by
the nested cylinders of Lemma 1; every sequence `a_i>=1` occurs.)

**Theorem 7 (proved).** `S` is closed, perfect, nowhere dense in the odd
2-adics, uncountable, and `dim_H S >= 1/3`. Moreover `S` is self-similar
with a deficit parameter: intersecting `S` with a cylinder of prefix
length `s`, sum `A`, gives an affine copy (scale `2^{-(A+1)}`) of
`S^{(d)} = {y : A_j(y) <= j·alpha + d ∀j}` with `d = s·alpha - A >= 0`,
via `y = T^s(x)`, which ranges over all of `Z_2` as `x` ranges over the
cylinder (the affine map `m -> y_0 + 3^s m` is a 2-adic bijection since
`3^s` is a unit).
*Proof.* Closed: each condition `A_j <= floor(j·alpha)` is clopen
(Lemma 2 truncation). Nowhere dense: every cylinder contains a
sub-cylinder prescribing a huge next exponent, which crosses and is
disjoint from `S`. Uncountable + dimension: after an initial `a=1`
(deficit `d_1 = 1-alpha ≈ -0.585`), blocks `(1,2)` and `(2,1)` each have
net deficit change `3-2·alpha ≈ -0.170` and worst intermediate deficit
`<= -0.170` (script §5 verifies `max d_j = -0.1699` over all `2^12`
block choices, `j<=25`; the bound is uniform by the net drift). So all
`2^ℕ` block sequences lie in `S`; two sequences agreeing on `n` blocks
lie in one cylinder of diameter `2^{-(3n+2)}` in the metric
`2^{-v2(x-y)}`, giving `dim_H >= log 2 / (3 log 2) = 1/3` by the standard
mass-distribution argument. Perfect: any cylinder around a point of `S`
contains another point of `S` (keep a long prefix, then follow ones,
with one `(1,2)` block inserted far out where the deficit is large, if
needed to differ from the original). ∎

**Estimate (not proved).** Pressure roots
`sum_{surviving vectors, length s} 2^{-d(A+1)} = 1` give
`d ≈ 0.7747, 0.8453, 0.8880, 0.9140` at `s = 20, 40, 80, 160` (script §5),
increasing toward the journal's upper bound `0.949956` for the related
growth-exceptional set (entropy track, cited there, not re-proved here).
Exact `dim_H S` is not determined here.

**Domain warning.** A positive integer `x > 1` in `S` would satisfy
`T^j(x) > x` for all `j` and would disprove Collatz; existence is unknown.
Conversely a non-descending orbit need not lie in `S` (it could cross the
coefficient without descending, if CST fails). The fractal boundary lives
in the 2-adic completion; its integer points are the open problem.
Finite-horizon shadows of `S` are exactly the undecided cylinders of §4,
with density `1 - dens G_s -> 0`.

## 8. Summary: tested / proved / failed / next step

**Proved here** (elementary, known in essence): `E_s, G_s` exact periodic
mod `2^{A0(s)}` with exact densities (Thm 3); `D_s, F_s` differ from them
finitely, with explicit threshold `X_s` (Thm 5); `D_17, D_29, D_41, D_46`
not periodic mod any `2^k` (Cor.); immediate descent and run length are
exact `v2` boundaries (Thm 6); lift/phi/run scalings; survival set `S`
Cantor structure, `dim_H >= 1/3`, deficit self-similarity (Thm 7);
mod-`3^j` density independence at fixed horizon.

**Proved modulo exhaustive computation** (script, exact arithmetic):
`F_s = G_s` and `D_s = E_s` (`s != 17,29`) for all `s <= 30`, odd `x>1`;
exactly 12 exceptions at `s=17`, 56 at `s=29`.

**Computationally checked:** region map on odd `x < 2^22` (§4 numbers);
lift families; pressure dimension estimates.

**Failed / broken claims:** `log x` threshold; `v2` threshold as
equivalence; any linear `(log2 x, v2)` separator; mod-`3^j` separation;
fixed mod-`2^k` decision of `tau`; endpoint claim `D_s = E_s` in general;
exact periodicity of `D_s` in general.

**Not proved / open:** Terras CST (`F_s = G_s` for all `s`); infinitely
many exceptional `s` for `D_s`; exact `dim_H S`; any integer point of
`S` beyond the trivial 2-adic ones (`-1`, `-5`, ...); peak-ratio region
`{P > R}` exact characterization (finite-horizon approximations have
coefficient-boundary cases `max_j R_j = R` not resolved here).

**Next step (if pursued):** (a) push the `s<=30` settlement to `s=41`
without scanning to `X_41 ≈ 1.46e9`, by enumerating surviving cylinders and
checking only their least representatives against the threshold
`C/(2^A-3^s)`; (b) construct reclimb segments proving `D_s != E_s` for
infinitely many near-convergent `s`; (c) rigorous pressure/transfer-operator
dimension for `S`; (d) Lean formalization of Lemmas 2/4 and Theorem 5
(the finite-defect statement is formalization-friendly). None of these
would by itself rule out a single escaping orbit.
