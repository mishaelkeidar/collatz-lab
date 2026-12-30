# Track C — Discovering regularity via orbit compression (29 Dec 2026, late afternoon)

Script: `experiments/track-c/trackC_compression_2026-12-29.py` (seed 20261229, runtime ~60 s,
`ALL CHECKS PASSED`). Exponent sequence `a_i = v2(3x_i+1)` of the accelerated
map `T(x)=(3x+1)/2^{a_i}`. No proof, no novelty claim. Every apparent
regularity below was given a breaking test; each one broke for an identified,
quantified reason.

## Verdict

**No regularity found, and for the clean ensemble none can exist:** for
fixed-horizon orbits of huge random starts, the exponent vector is *exactly*
iid geometric up to total-variation error `< 2^-2823` (proved below), so
*every* compression statistic has exactly the iid distribution. Empirically
all 14 metrics (LZ78, LZ77, Re-Pair grammar, zlib on two encodings, runs,
k-mer counts, H1) agree with iid / 3n−1 / shuffled controls at |z| ≤ 1.82.

The dramatic compressibility that *does* appear in the naive designs —
pooled small orbits compress ~40–48% better than iid, long orbits and
survivors have much lower entropy — is fully reproduced by iid controls
subjected to the same conditioning, and mechanistically explained by
(i) suffix sharing / coalescence (96.07% of pooled steps land on an
already-seen node), (ii) termination conditioning (entropy by
steps-remaining), and (iii) an exact endpoint identity forcing
`mean_a ≈ log2(3) + log2(x0)/L` on terminating orbits. Compression is
measuring selection and bookkeeping, not dynamics.

## Designs and sample sizes

| design | ensemble | purpose |
|---|---|---|
| MAIN | R=320 seqs, L=1000 steps, 8192-bit odd starts (x_L still >2^6000 bits, asserted; E[Σa]=2000 ≪ 8192) | unconditioned, uncensored |
| controls | iid geometric P(a=k)=2^-k (R=320,L=1000); 3n−1 on the *same* starts; each Collatz sequence shuffled | marginal/order/sign controls |
| BLOCK | pooled H_k/k, k=1..8, overlapping within-sequence, N≈318k blocks; uncapped and capped at 4; sequence-bootstrap B=200 | block entropy + bias |
| FINITE | iid L=100/500/1000/10000, R=3200/640/320/32 | finite-length bias scale |
| CONDITION | L=100, 30000 starts of 512 bits; keep Collatz iff x_L>x_0, iid iff Σa<L·log2(3); tilted iid mean=log2(3), n=1000 | survival conditioning break |
| POOLED | all odd starts in [3,200000) run to 1: 99,999 orbits, 4,041,077 symbols, mean length 40.41, max 141 (start 156159) | concatenation/termination artifacts |
| SINGLE | longest orbit in range (L=141), n=27 (L=41), vs 20,000 iid replicates of same length | single-orbit power |

## Tested — main ensemble (per-sequence mean ± sd; z = diff / pooled SEM)

| metric | Collatz | iid | 3n−1 | shuffled | z (Col−iid) | z (Col−shuf) |
|---|---|---|---|---|---|---|
| mean_a | 2.0001±0.0434 | 1.9944±0.0449 | 2.0024 | 2.0001 | +1.64 | 0 |
| H1 (bits) | 1.9913±0.0434 | 1.9854±0.0448 | 1.9938 | 1.9913 | +1.69 | 0 |
| runs/sym | 0.6664±0.0161 | 0.6657±0.0179 | 0.6668 | 0.6667 | +0.55 | −0.18 |
| max run of 1s | 9.38±1.92 | 9.39±1.93 | 9.35 | 9.25 | −0.04 | +0.90 |
| LZ78 phrases | 253.36±4.12 | 252.80±4.27 | 253.49 | 253.20 | +1.69 | +0.49 |
| LZ77 phrases | 284.19±8.93 | 283.60±8.93 | 285.22 | 284.36 | +0.84 | −0.24 |
| Re-Pair grammar size | 390.76±8.30 | 389.58±8.45 | 391.37 | 390.64 | +1.79 | +0.18 |
| zlib bytes (byte enc.) | 362.93±7.20 | 361.89±7.14 | 363.59 | 362.93 | +1.82 | +0.01 |
| zlib bytes (unary enc.) | 261.48±5.44 | 260.76±5.66 | 261.73 | 261.48 | +1.65 | 0.00 |
| distinct 4-mers | 321.86±18.95 | 320.29±19.30 | 323.99 | 322.56 | +1.04 | −0.47 |
| max freq 4-mer | 63.58±11.90 | 64.03±12.76 | 62.44 | 62.74 | −0.46 | +0.90 |
| distinct 6-mers (cap4) | 646.77±25.29 | 644.68±25.90 | 648.22 | 646.19 | +1.03 | +0.29 |

Notes. (a) Collatz is if anything slightly *less* compressible than iid in
this sample; the common driver is the sample mean_a difference (+0.0057,
z=1.64; the iid sample mean happened low), and the metrics are strongly
correlated through it — max |z|=1.82 over 14 correlated metrics is unremarkable
under the null. (b) The shuffled control isolates order: with marginals held
exactly fixed, every order-sensitive statistic (LZ78/77, grammar, runs,
k-mers) matches, i.e. no detectable serial dependence — as the journal's
MI=0 theorem requires. (c) 3n−1 matches throughout: compression cannot
distinguish the signs, again as cylinder theory requires.
Tail check: P(a≥8)=0.00789 Collatz vs 0.00749 iid (theory 0.00781);
P(a≥10)=0.00205 vs 0.00184 (theory 0.00195); max a = 18 vs 21.

## Tested — block entropies H_k/k (pooled, plug-in)

Cap4 truth is exactly 1.75 for all k (probs 1/2,1/4,1/8,1/8); uncapped
truth is 2.

| k | cap4 Col | cap4 iid | cap4 shuf | uncapped Col | uncapped iid | distinct uncapped Col/iid |
|---|---|---|---|---|---|---|
| 1 | 1.7489 | 1.7478 | 1.7489 | 2.0001 | 1.9944 | 18/19 |
| 2 | 1.7490 | 1.7478 | 1.7490 | 2.0000 | 1.9941 | 169/163 |
| 4 | 1.7488 | 1.7476 | 1.7489 | 1.9958 | 1.9904 | 3,870/3,714 |
| 6 | 1.7474 | 1.7461 | 1.7474 | 1.9693 | 1.9647 | 29,543/29,153 |
| 8 | 1.7311 | 1.7297 | 1.7311 | 1.8807 | 1.8771 | 105,049/104,103 |

Bootstrap (over sequences) 95% CIs for cap4 (Collatz−iid) all contain 0:
k=1: +0.0011 [−0.0023,+0.0050]; k=4: +0.0013 [−0.0023,+0.0050];
k=8: +0.0014 [−0.0026,+0.0055]. The difference is *constant in k* — a
marginal (mean_a) shift, not an order effect; shuffled = Collatz to 4
decimals at every k. The dominant feature is estimator bias, identical in
controls: uncapped H_8/8 is biased down by 0.119 bits at N=317,760
(105k distinct blocks; Miller–Madow only recovers to 1.9105), cap4 H_8/8
by 0.019 (MM: 1.7428). **Any H_k/k "entropy deficit" reported without a
same-N iid control is mostly this bias.**

Finite-length bias (iid): per-sequence plug-in H1 = 1.9313 / 1.9850 /
1.9865 / 1.9963 at L=100/500/1000/10000 (truth 2); LZ78 phrases per symbol
= 0.3807 / 0.2830 / 0.2529 / 0.1858. LZ ratios across different lengths are
not comparable without controls — a single long orbit will always look
"more regular" than short ones.

## Adversarial break 1 — survival conditioning reproduces the regularity

L=100, 30,000 starts. Collatz kept iff x_L>x_0: 19 kept (0.00063).
iid kept iff Σa<100·log2(3): 14 kept (0.00047). Exact iid probability
P(Σa≤158)=0.000521 (negative binomial; the journal's 2^(−IL)=0.00410 is
only the exponential scale, prefactor omitted). Growth ⇔ sum-condition
agreed on 30,000/30,000 (the +1 correction is <2^−500 at this size).

| ensemble | n | mean_a | H1/seq | LZ78 | Re-Pair |
|---|---|---|---|---|---|
| Collatz unconditioned | 1000 | 1.9984 | 1.9339 | 38.08 | 56.96 |
| iid unconditioned | 1000 | 2.0040 | 1.9386 | 38.15 | 57.00 |
| **Collatz survivors** | 19 | **1.5468** | **1.4094** | **32.58** | **46.11** |
| **iid conditioned on sum** | 14 | **1.5586** | **1.4257** | **32.57** | **46.14** |
| iid tilted, mean=log2(3) | 1000 | 1.5793 | 1.4510 | 32.75 | 47.08 |

Survivors look strikingly regular (H1 down 0.52 bits, grammar down 19%)
and iid conditioned on the same sum event matches to within noise
(exact E[mean_a | Σa≤158]=1.5564). Tilted-iid theory: H=log2(3)−I=1.5056
bits (journal), plug-in at L=100 reads 1.4510 — the same finite-length
bias as above. Conditioning on survival/long orbit *is* conditioning on
low Σa, and low Σa mechanically lowers entropy (H≤mean_a, journal D
identity) and every compression statistic. Nothing dynamical remains.

## Adversarial break 2 — pooled/concatenated small orbits (the big fake)

All odd starts <200,000 run to 1, concatenated (4,041,077 symbols):
LZ78 phrases 258,021 vs iid same-N 434,040 (**40.5% fewer**); zlib
634,272 vs 1,230,223 bytes (**48.4% smaller**); cap4 H_8/8 within-orbit
1.3729 vs truth 1.75. Yet pooled mean_a=1.9905 and H1=1.9801 are near 2.
Mechanisms, quantified:

- **Suffix sharing / coalescence.** Distinct odd nodes visited: 158,747
  vs 4,041,077 steps; **96.07% of steps land on a node already visited by
  an earlier orbit**. Pooled-over-starts weights each tree node by the
  number of starts passing through it, so the pooled sequence is mostly
  replays of shared suffixes — exactly what dictionary compressors eat.
  Resetting LZ78 per orbit instead gives 1,820,649 phrases total
  (0.45/symbol, dictionary warm-up on length-40 orbits) vs 0.0639/symbol
  concatenated vs 0.1074/symbol iid: the "regularity" lives in the
  concatenation, not in any orbit.
- **Termination conditioning.** Cap4 H1 by steps-remaining r:
  r=1: 0.0000 (last symbol always cap4=4; proved below), r=2: 1.3134,
  r=3: 1.3495, r=5: 1.3611, r=10: 1.3474, r=20: 1.3223, r>20: 1.6145
  (truth 1.75). By position from start, cap4 H_4/4 for blocks starting at
  position 0/5/10/20 = 1.7496 / 1.7456 / 1.7332 / 1.6631: exactly iid at
  the start, decaying as shrinking size + finite remaining length bite.
  Trimming the last 1/5 steps only moves cap4 H_8/8 from 1.3729 to
  1.3758/1.3781 — the constraint is not just the final step; blocks
  ≥20 steps before the end still give H_4/4=1.5824 because only long
  (survival-conditioned) orbits contribute there.
- **Boundaries and weighting.** Boundary positions are 99,999/4,041,077
  = 2.47% of symbols, but 17.32% of concatenated 8-mers cross a boundary.
  First-step frequencies are exactly geometric (0.5000/0.2500/0.1250/…);
  last-step: a=4 with freq 0.9368, a=8: 0.0241, a=10: 0.0384 (even a only).
  Pooled freq of a=4 is 0.08744 vs iid 0.0625, a=2 is 0.23799 vs 0.25 —
  the termination signature. Length-weighting flips signs: pooled
  mean_a=1.9905 but orbit-weighted mean of per-orbit mean_a=2.1484
  (short orbits must descend fast).

## Adversarial break 3 — single long orbits and the endpoint identity

Longest orbit in range (start 156159, L=141): mean_a=1.7092 (iid
percentile 0.6), H1=1.6649 (pct 1.0), LZ78=46 (pct 3.8). n=27 (L=41):
mean_a=1.7073 (pct 9.6), H1=1.6315 (pct 14.1), LZ78=17 (pct 11.9).
Against *unconditioned* iid these look regular; but selecting for length
is survival conditioning, and the exact identity (proved below)

  mean_a = log2(3) + (log2 x0 − log2 x_L)/L + (1/L)Σ log2(1+1/(3x_i))

gives log2(3)+log2(156159)/141 = 1.7073 vs observed 1.7092, and
log2(3)+log2(27)/41 = 1.7009 vs 1.7073. The low mean — hence low entropy
(H≤mean_a) and low phrase counts — is endpoint bookkeeping, forced for
*any* terminating orbit with L ≫ log2(x0). A single known orbit (L~10^2)
also has huge statistic variance (iid sd of H1 at L=141 is 0.1185 bits),
so single-orbit compression has essentially no power beyond mean_a.

## Adversarial break 4 — alphabet truncation

Pooled H1 of min(a,cap), Collatz vs iid vs exact iid truth:
cap2: 1.00000/0.99999/1.00000; cap3: 1.49874/1.49852/1.50000;
cap4: 1.74892/1.74781/1.75000; cap6: 1.93730/1.93409/1.93750;
cap8: 1.98426/1.97956/1.98438. Truncation lowers entropy mechanically
(cap4 by exactly 0.25 bits) and manufactures a frequent symbol
(P(a≥4)=1/8) with artificial runs/repeats. Comparing a capped entropy to
the uncapped 2 bits/symbol would fake a 0.25-bit "regularity" at cap4.
Large a is rare but carries the entropy: P(a≥10)=0.00195 contributes
≈0.021 bits/symbol; discarding it is discarding signal, in both ensembles
equally.

## Proved here (elementary, known in substance; domain conditions stated)

1. **Ensemble compression is exactly iid.** Starts uniform odd in
   [2^8191, 2^8192), fixed horizon L=1000. An exponent vector with sum A
   is one odd residue class mod 2^(A+1) (journal; re-verified in-script
   for all 2,046 (vector, sign) pairs with A≤10, both 3x±1). The interval
   length 2^8191 is a multiple of 2^(A+1) for A≤8190, so each such vector
   has probability exactly 2^−A, as under iid geometric. Hence total
   variation between the Collatz (or 3n−1) exponent-vector distribution
   and iid is at most P_iid(Σa>8190) ≤ 2^−2823 (Chernoff via
   E[2^(a/2)]=1/(√2−1)≈2.414). *Every* compression/entropy statistic of
   this ensemble therefore has the iid distribution up to that error.
   Domain: fixed horizon, no conditioning on survival/termination,
   start interval length ≫ 2^(typical Σa). Outside that domain the
   conclusion fails exactly as measured above.
2. **Conditioning on the sum is uniform over compositions.** Under iid
   geometric (hence, by 1, under the huge-start ensemble),
   P(vector)=2^−Σa depends only on the sum, so given Σa=A the vector is
   uniform over the C(A−1,L−1) compositions; given Σa≤s it is iid
   conditioned on that event. Survival conditioning is, up to the tiny
   +1 correction, sum conditioning — so survivor regularity is *exactly*
   the conditioned-iid regularity measured above, not an analogy.
3. **Endpoint identity.** For any orbit segment x0→…→x_L,
   Σa = L·log2(3) + log2(x0/x_L) + Σ log2(1+1/(3x_i)) (telescoping
   x_{i+1}=(3x_i+1)/2^{a_i}). Corollary: terminating orbits with
   L≫log2(x0) have mean_a→log2(3) from above, hence empirical entropy
   ≤mean_a≈1.585<2 (journal D identity) — forced compressibility with
   no dynamical content. Symmetrically a divergent orbit needs
   limsup mean_a≤log2(3) (journal), so it too would be compressible in
   the mean/unary sense: finite-prefix compressibility at this level
   cannot distinguish termination from divergence.
4. **Last-step constraint.** The final step into 1 comes from
   x=(2^a−1)/3>1 integral, forcing a even and a≥4; hence cap4 last
   symbol is deterministically 4 (H=0 at steps-remaining 1, measured).
5. **No finite prefix is evidence.** Every finite exponent vector is
   realised by a positive start for both signs (journal; checked A≤10
   here), including arbitrarily compressible ones (all-1s, periodic).
   A periodic vector gives a 2-adic cycle x=C/(2^A−3^m); positivity/
   integrality is exactly what compression of the exponent sequence
   cannot see.

## Failed / not found

- No deviation in LZ78, LZ77, Re-Pair grammar size, zlib (byte or unary
  encoding), run-lengths, max run of 1s, distinct/max-frequency k-mers,
  H1, or H_k/k (k≤8) beyond iid/3n−1/shuffled controls in the clean
  ensemble; the largest |z| (1.82) is in the *less*-compressible direction
  and explained by the sample mean_a.
- No order-only effect: shuffled Collatz is indistinguishable from
  Collatz on every order-sensitive statistic.
- Every apparent regularity in conditioned/pooled/single-long designs was
  reproduced by the corresponding conditioned/shared iid control or by an
  exact identity. Compression patterns here are not proof of anything
  about individual orbits, and (by Proved 1) cannot be, in ensemble form.

## What a real deviation would and would not imply

A deviation in the fixed-horizon huge-start ensemble is impossible
(Proved 1) — it would refute elementary residue counting, not Collatz.
A deviation for deterministic starts (e.g. all n<N, horizon growing with
N) at scales where 2^(Σa)≪N is likewise excluded by counting; at larger
scales it measures termination/size effects already quantified here.
The only place regularity could hide is the exceptional set: a single
divergent orbit or nontrivial cycle, whose exponent sequence must have
entropy rate ≤log2(3) (journal) — genuinely compressible asymptotically,
but indistinguishable on any finite prefix from a long terminating orbit
(Proved 3, 5), and invisible to ensemble statistics (measure zero).
Compression can therefore neither find nor exclude it.

## Next step

Ensemble orbit compression is closed by Proved 1 — do not rerun variants
of it. The only non-closed compression question is single-orbit:
pre-register one statistic (e.g. Re-Pair size or context-tree log-loss)
for record-holding orbits against the *correct* null — iid conditioned
on length and endpoints (equivalently on Σa, by Proved 2) — where the
endpoint identity is already conditioned out. Expectation, honestly:
null, since conditioning on Σa leaves a uniform composition and the
orbit is one such composition selected by size constraints the null
ignores. Worth one session at most; the pooled/survivor artifacts above
are the cautionary tale for any such test.
