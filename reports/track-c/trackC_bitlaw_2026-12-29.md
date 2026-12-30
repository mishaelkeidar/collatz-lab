# Track C — Common law search via CEGIS over bit-metric laws (29 Dec 2026, late afternoon)

Exploratory session for מישאל, coordinated by a parent agent. Topic: binary-representation
metrics and the search for a law common to all orbits. Method: מישאל's adversarial
propose–break–improve loop — every candidate law gets an explicit domain and at least one
breaking test, including the 3n−1 sanity test. **No proof of Collatz and no novelty claim.**
Elementary observations below are likely known in essence; the value is in the exact
obstructions and in which candidate families are now closed.

Script: `experiments/track-c/trackC_bitlaw_2026-12-29.py` (deterministic, seed 20261229, runtime ≈85 s),
results in `data/trackC_bitlaw_2026-12-29_results.json`. `proof_notes.md` was not edited.

## Notation and domain

Accelerated map on odd positive x: T(x) = (3x+1)/2^a, a = v2(3x+1) ≥ 1.
Sanity map: S(x) = (3x−1)/2^{a−}, a− = v2(3x−1), odd positive x (equivalently 3n+1 on
negative odds under negation). Bit metrics of odd x with binary expansion of length L:

- L = bit length, s = popcount, density = s/L,
- tr = number of transitions between adjacent bits (= #runs − 1),
- R1, R0 = longest run of 1s / 0s, trail = trailing ones = v2(x+1),
- lead = leading ones.

c := log2(3/2) = 0.584963. All descent claims are for odd x > 1 (T(1) = 1, so x = 1 must
always be exempted).

## What a "common law" would have to imply

To exclude a divergent orbit (and nontrivial cycles), a law must imply at least one of:

1. **Proper strict descent:** φ(Tx) < φ(x) for all odd x > 1, with φ proper
   (φ(x) → ∞ as x → ∞, e.g. φ ≥ α·log2 x − C, α > 0). Then the orbit is bounded,
   hence eventually periodic, and strict decrease rules out every cycle except {1}.
   (Uniform decrease φ(Tx) ≤ φ(x) − ε is sufficient but not necessary.)
   The same holds for a K-step version φ(T^K x) < φ(x) with φ proper.
2. **Segment exponent bound:** writing A_m for the sum of the first m exponents,
   x_m/x_0 ≈ 3^m/2^{A_m}, so descent over a segment needs A_m/m > log2(3) ≈ 1.584963
   (up to a small positive correction term). A uniform bound A_m/m ≥ log2(3) + δ for all
   segments of length m is **false** (Mersenne segments have A_m/m = 1), so any usable
   law must allow bad segments of length O(log x) — the Mersenne run from 2^t−1 has
   length t ≈ log2 x — while forbidding bad segments of length ≫ log x. That is
   essentially Collatz-strength information.
3. **Distinguishing 3n+1 from 3n−1:** S has cycles {1}, {5,7},
   {17,25,37,55,41,61,91} (verified in script), so any φ strictly decreasing along
   both T and S is impossible (Δφ sums to 0 around a cycle). A law that holds verbatim
   for S cannot prove Collatz, however elegant.

Nothing found below comes close to (1) or (2). The exact laws that survive are local;
the potential-like laws are provably impossible for a large linear subfamily.

## Surviving exact laws (proved, elementary) — and why each is insufficient

All verified computationally on every odd x ≤ 200001 (100001 values) in addition to the
proof sketches; each has a 3n−1 analogue, so none can distinguish the sign.

- **E1 (trailing-ones countdown).** a = 1 ⟺ trail ≥ 2 ⟺ x ≡ 3 (mod 4). On an a = 1 step,
  Tx + 1 = 3(x+1)/2 and trail(Tx) = trail(x) − 1 exactly. Hence trail(x) − 1 is exactly
  the length of the initial run of a = 1 steps, and over that run
  x_m + 1 = (3/2)^m (x + 1). *Insufficiency:* at the reset step (a ≥ 2, trail = 1) the
  next trail can jump arbitrarily: alt01 family below has trail 1 → 2t+1 in one a = 2
  step. The run invariant log2(x+1) + c·trail is exactly constant along a = 1 steps and
  jumps by ≈ 2ct → ∞ at that reset. *3n−1 analogue:* u = v2(x−1) counts down on
  a− = 1 steps (x ≡ 1 mod 4), Sx − 1 = 3(x−1)/2; verified on 100000 odd x.
- **E2 (popcount/carry identity).** s(Tx) = s(3x+1) = 2s(x) + 1 − C, where C ≥ 1 (x > 1)
  is the total carry count in x + (2x+1) (carry out of bit 0 already gives C ≥ 1).
  Hence s(Tx) ≤ 2s(x). *Insufficiency:* Δs is unbounded in both signs at fixed a
  (table below), so no bound of the form Δs ≤ f(a) or density monotonicity exists.
  *3n−1 analogue:* s(Sx) = s(3x−1), same carry structure.
- **E3 (large a needs many low ones/transitions).** a ≤ 2s(x), and a ≥ 2 ⇒ tr ≥ a − 2.
  (From the journal's low-bit pattern: a is the first index where the bits of x differ
  from the alternating −1/3 pattern, so the low a bits already contain ≥ a/2 ones and
  ≥ a−2 transitions.) *Insufficiency:* s and tr count high bits too; a large s does not
  force a large a (Mersenne: s = t, a = 1). The law bounds a by global metrics, but the
  converse direction — metrics forcing descent — is exactly what fails.
- **E4 (bit-length window).** For x > 1, L(Tx) − (L(x) − a) ∈ {1, 2}.
  *Insufficiency:* this is just size bookkeeping; L(Tx) > L(x) whenever a = 1 and the
  leading bits are dense.
- **E5 (metric vector does not determine a).** Computationally checked: x = 152917
  (a = 16) and x = 174761 (a = 2) have identical (L, s, tr, R1, R0, trail) =
  (18, 9, 16, 1, 2, 1). So no function of these six metrics can even predict the next
  exponent, let alone force descent. (trail does determine a = 1 vs a ≥ 2, by E1.)

## Proved obstruction: no linear bit-metric potential is even nonincreasing

**Theorem (proved).** Let α > 0 and
φ(x) = α·log2 x + w_L·L + w_s·s + w_tr·tr + w_R1·R1 + w_R0·R0 + w_trail·trail
for arbitrary real weights. Then φ is **not** nonincreasing along all accelerated steps:
sup over odd x > 1 of Δφ = φ(Tx) − φ(x) is at least α·(c − 1/3) ≈ 0.2516α > 0.
A fortiori there is no strict or ε-descent, with or without a properness assumption.
This covers every linear combination of L, s, tr, #runs, #1-runs, #0-runs, #zeros = L−s,
R1, R0, trail (runs counts are affine in tr).

**Proof.** Four parametric families (t ≥ 8; exact metric deltas verified in the script
for t = 8..200, and each is a direct binary-pattern computation):

| family | x | a | Tx | Δ(L,s,tr,R1,R0,trail) | Δlog2 x → |
|---|---|---|---|---|---|
| sparse+3 | 2^t + 3 | 1 | 3·2^{t−1} + 5 | (0, 1, 2, 0, −2, −1) | c |
| dense_top | 2^{2t} − 2^t + 1 = 1^t 0^{t−1} 1 | 2 | bits 10 1^{t−2} 0 1 0^{t−3} 1 | (0, 0, 4, −2, −2, 0) | c − 1 |
| alt11 | (10)^t 11 = (2^{2t+3}+1)/3 | 1 | 2^{2t+2} + 1 | (1, −t, 2−2t, −1, 2t, −1) | c |
| alt01 | (10)^t 01 = (2^{2t+3}−5)/3 | 2 | 2^{2t+1} − 1 | (−1, t, −2t, 2t, −2, 2t) | c − 1 |

Suppose Δφ ≤ M for all odd x > 1. The two bounded-delta families give, as t → ∞,

- sparse+3: αc + w_s + 2w_tr − 2w_R0 − w_trail ≤ M,
- dense_top: α(c−1) + 4w_tr − 2w_R1 − 2w_R0 ≤ M,

and the two growing families, divided by t, give coefficient constraints

- alt11: −w_s − 2w_tr + 2w_R0 ≤ 0,
- alt01: w_s − 2w_tr + 2w_R1 + 2w_trail ≤ 0.

Adding sparse+3 + alt11: αc − w_trail ≤ M, i.e. w_trail ≥ αc − M.
Adding dense_top + alt01 + alt11: α(c−1) + 2w_trail ≤ M.
Eliminating w_trail: 2αc − 2M ≤ M − α(c−1), i.e. M ≥ α(c − 1/3) ≈ 0.2516α.
For M = 0 this is the contradiction w_trail ≥ αc = 0.585α vs
w_trail ≤ α(1−c)/2 = 0.208α. ∎

**Corollary (bounded/normalized corrections, proved under stated conditions).**
The same conclusion holds for φ = α·log2 x + w·(L,s,tr,R1,R0,trail) + g(x) provided
Δg → 0 along the sparse+3 and dense_top families and Δg = o(t) along the alt families.
In particular this covers g = h(density, tr/L, R1/L, R0/L, trail/L, lead/L) for any
continuous h (the normalized profiles of x and Tx have the same limit along sparse+3
and dense_top, and g is bounded along the alt families), and any bounded correction
that is a continuous function of normalized metrics. This extends the journal's
bounded-correction Mersenne obstruction (Lean) to unbounded linear metric terms.
It does **not** cover: lead with a nonzero linear weight (dense_top has Δlead = 1−t,
alt01 has Δlead = 2t, changing the coefficient constraints), nonlinear terms such as
√s or s²/L (Δ√s along sparse+3 tends to 2−√3 ≠ 0), position-weighted popcounts,
K-step potentials, or potentials depending on the full bit string. Those were tested
computationally only (below).

**Relation to journal:** this is the bit-metric special case of the slope-constraint
mechanism from the CEGIS session (~line 2457), but with an explicit 4-family Farkas
certificate and no properness hypothesis: even α·log2 x + (linear bit metrics) with the
log coefficient free to be partially cancelled by w_L cannot be nonincreasing.

## Proved obstruction: normalized metrics cannot predict segments (low/high independence)

**Construction (proved, using the journal's cylinder fact).** The first m exponents are
determined by x modulo 2^{A_m+1} (low bits), while normalized metrics (density, tr/L,
R1/L, R0/L) at large L are determined by the high bits. Explicitly, with low block
r = 2^{m+1} − 1 (forcing m initial a = 1 steps, E1) and arbitrary high part above bit
m+1, the first m exponents are all 1 and x_m/x ≈ (3/2)^m regardless of the high part.
Script instances at m = 50 (growth factor 6.376e8 = (3/2)^50 in each case):

- sparse high + low Mersenne: L = 501, s = 52, tr = 2, density 0.104, trail 51;
- alternating high + low Mersenne: L = 451, s = 251, tr = 400, density 0.557, trail 51;
- dense high + low Mersenne: L = 352, s = 351, tr = 2, density 0.997, trail 51.

Conversely, dense high bits with a large-a low block (r = (2^50−1)/3) give L = 500,
density 0.950, yet a = 51 and a one-step drop x/Tx = 7.506e14.

**Consequence.** No law of the form "normalized-metric condition on x ⇒ descent / good
exponent average over the next m steps" can hold if the condition is satisfiable by a
high-bit profile while the low bits force growth — which is every condition on
(density, tr/L, R1/L, R0/L) alone that is satisfiable at all at large L with m = o(L).
The only metrics that see the forced run are trail/R1 through the low block itself
(trail = m+1 above), i.e. exactly the 2-adic information. Bit metrics that are
position-blind (s, density) or high-bit-dominated lose precisely the information that
determines the future exponents; this is the structural reason the search fails, not a
shortage of features. The same construction works verbatim for 3n−1.

## Metric change at fixed a is unbounded (proved by families)

No law bounding metric change by a alone exists. Script table (t = 201):

| family | a | Δs | Δtr | ΔR1 | ΔR0 | Δtrail | density |
|---|---|---|---|---|---|---|---|
| alt01 | 2 | +201 | −402 | +402 | −2 | +402 | 0.500 → 1.000 |
| alt11 | 1 | −201 | −400 | −1 | +402 | −1 | 0.502 → 0.005 |
| block111000: (111000)^t 11 | 1 | 0 | +806 | −2 | −2 | −1 | 0.501 → 0.500 |
| pred. of Mersenne (a=2) | 2 | +100 | −200 | +200 | −2 | +200 | 0.500 → 1.000 |
| sparse+3 | 1 | +1 | +2 | 0 | −2 | −1 | 0.015 → 0.020 |

So Δs, Δtr, ΔR1, ΔR0, Δtrail and Δdensity are each unbounded (in the sign shown; Δs and
Δtr in both signs) already at a ∈ {1, 2}. Multiplication by 3 rewrites periodic bit
patterns into different periodic patterns, so run/transition structure is not preserved
in any amortized-per-step sense at fixed a.

## CEGIS computational loop (checked, not proved)

Propose φ = log2 x + w·F, LP-minimize the worst margin sup Δφ over a pool, then break
with an adversarial pool and add the 300 worst counterexamples per round.
Base pool 7540 points (odd x < 10000, structured families t ≤ 60, 2000 random patterns
of 16–512 bits at several densities/block structures); adversarial pool 128941 points
(odd x ≤ 200001, families to t = 1000, 10000 random patterns, 10000 constructed
predecessors, low/high constructions). |w| ≤ 3.

| feature set | rounds | pool margin | adversarial worst Δφ | frac. adv. steps with Δφ > 0 |
|---|---|---|---|---|
| F1: {s} | 6 | +0.736966 | +0.736966 | 0.4899 |
| F2: {L, s, tr} | 6 | +0.609486 | +0.609486 | 0.4449 |
| F3: {L, s, tr, R1, R0, trail} | 6 | +0.594467 | +0.594467 | 0.4886 |
| F4: F3 + {lead, density, tr/L, √s, s²/L, min(trail,10)} | 6 | +0.583107 | +0.583107 | 0.4115 |
| F3 with properness α = 1/2 (slope constraints) | 4 | +0.594467 | +0.594467 | 0.4886 |
| segment K = 5, F3 | 4 | +0.937691 | +0.978276 | 0.1130 |
| segment K = 10, F3 | 4 | +0.888458 | +0.888458 | 0.1693 |
| segment K = 5, F3, α = 1/2 | 4 | +1.914482 | +1.914482 | 0.2616 |
| segment K = 10, F3, α = 1/2 | 4 | +3.306034 | +3.752733 | 0.2007 |
| **3n−1 sanity, F3** | 4 | **+0.584963** (= c, w = 0) | +0.584963 | 0.5118 |

Reading of the loop (propose → break → improve):

- Every round's candidate was broken by the adversarial pool (worst Δφ ≫ 0 in round 0,
  e.g. +14.02 for F3, +5.45 for F4, +17.73/+4.15 for segments); adding counterexamples
  drove weights toward ≈ 0 on all metric features. The surviving "best" potentials are
  essentially φ ≈ log2 x (F3: w_L = −0.1436, all other |w| ≤ 0.0083) with margin
  ≈ 0.594 ≈ c, and ≈ 49% of adversarial steps increase. This matches the theorem:
  margin ≥ 0.2516 for any F3 weights, and the pool optimum 0.594467 is above that
  floor (small x such as 3, with Δlog2 = log2(5/3) = 0.736966, bind F1 exactly).
- F4 (lead + nonlinear terms, outside the theorem) does no better in the loop:
  margin +0.583107, 41% of steps increase. Computational evidence only.
- Segment potentials without properness degenerate to φ ≈ log2 x − L (w_L ≈ −0.99),
  a bounded fractional-part function; margin < 1 is then trivial and meaningless as a
  descent law. With properness α = 1/2 imposed via slope constraints on extremal
  profiles, segment margins are large positive (+1.91 over 5 steps, +3.31 over 10),
  i.e. no amortized linear bit-metric law survives either. Computational evidence only;
  a K-step analogue of the theorem is not proved here.
- 3n−1 sanity: the identical loop on S returns w = 0, margin exactly c = 0.584963,
  51% of steps increasing — the method fails on 3n−1 for the right reason (cycles force
  margin ≥ 0 for any φ; here even the pool optimum is c). No candidate law found for T
  would have distinguished the sign: E1–E4 and low/high independence all have verbatim
  S-analogues.

## Candidate-by-candidate verdicts

| candidate law | domain | breaking test | verdict |
|---|---|---|---|
| φ = log2 x decreasing | odd x > 1 | any a = 1 step, e.g. Mersenne run | false (proved) |
| φ = log2 x + bounded correction | odd x > 1 | Mersenne run length t → ∞ | false (journal, Lean) |
| φ = α log2 x + linear (L,s,tr,R1,R0,trail) nonincreasing | odd x > 1, any weights | 4 families above | **false (proved here), margin ≥ α(c−1/3)** |
| + continuous normalized-metric correction | as above | same 4 families | false (proved, corollary) |
| + lead / √s / s²/L / capped trail | odd x > 1 | CEGIS adversarial pool | no survivor (checked only) |
| K-step linear potential, K = 5, 10, proper α = 1/2 | odd x > 1 | CEGIS segment loop | no survivor (checked only) |
| Δmetric ≤ f(a); density monotone | all steps | alt/block families at a ∈ {1,2} | false (proved by families) |
| normalized-metric condition ⇒ segment descent | large L, m = o(L) | low/high constructions | false (proved by construction) |
| trail countdown; run invariant log2(x+1)+c·trail | a = 1 steps only | reset step alt01: trail 1 → 2t+1 | exact on domain, insufficient globally; S-analogue exists |
| popcount carry identity, s(Tx) ≤ 2s(x) | all odd x | Δs unbounded both signs | exact, insufficient; S-analogue exists |
| a ≤ 2s, tr ≥ a−2 | all odd x | Mersenne: s = t, a = 1 | exact one-way bound, insufficient |

## What was tested / proved / failed / next step

**Tested:** CEGIS potential search over 1–12 bit-metric features (linear, lead,
nonlinear, capped), 1-step and K = 5/10 segment versions, with and without properness
α = 1/2, against 128941 adversarial points including Mersenne-like, periodic-pattern,
random-pattern, constructed-predecessor and low/high points; exact-law candidates
E1–E5; metric-change bounds at fixed a; normalized-metric segment conditions;
identical-metric-vector pairs; the full 3n−1 sanity suite.

**Proved (elementary, no novelty claim):** (i) no φ = α·log2 x + linear combination of
(L, s, tr, R1, R0, trail), α > 0, is nonincreasing on all steps — explicit 4-family
Farkas certificate, quantitative margin ≥ α(log2(3/2) − 1/3); extension to continuous
normalized-metric corrections under stated Δg conditions. (ii) Low/high independence:
normalized metrics cannot imply segment descent. (iii) Metric change at fixed a ∈ {1,2}
is unbounded in Δs, Δtr, ΔR1, ΔR0, Δtrail, Δdensity. (iv) Exact laws E1–E4 with exact
domains, each with a 3n−1 analogue.

**Failed:** every potential-like candidate, including nonlinear/lead features and
proper segment potentials (computationally); every metric-change and conditional
segment law. Nothing found implies proper descent or a segment exponent bound, and
nothing distinguishes 3n+1 from 3n−1 except the sign-sensitive cycle equation itself,
which bit metrics do not see.

**Next step (suggested):** (a) extend the 4-family argument to a K-step theorem for
fixed K by iterating the families (asymptotic Δ coefficients are computable; the
bounded-family constants depend on K, so the contradiction is not automatic);
(b) close the lead loophole by adding a fifth family controlling Δlead, or prove lead
must have weight 0 via dense_top/alt01 coefficients combined with properness;
(c) test position-weighted potentials (weights on low bits = residue-class potentials,
where the journal's slope constraints already bite) and base-3 digit metrics, the
feature the CEGIS session flagged as not pre-determinable by predecessors;
(d) formalize the 4-family theorem in Lean next to `MersenneObstruction.lean`.
Any future "common law" proposal should be required to state how it sees the sign
(3n+1 vs 3n−1) and how it bounds bad-segment length by O(log x); bit metrics alone,
as shown here, do neither.
