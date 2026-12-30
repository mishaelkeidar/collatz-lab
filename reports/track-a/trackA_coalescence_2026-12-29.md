# Track A — orbit merging / coalescence (29 December 2026)

Exploratory session for מישאל. No proof of Collatz, no novelty claim:
everything proved below is elementary / known in essence. Labels are
explicit: **proved**, **computationally checked**, **idea**.
`proof_notes.md` was read in full and not edited.

Scripts (in `~/workspace/collatz/`):

- `experiments/track-a/trackA_coalescence_2026-12-29.c` — exact σ (steps to 1) by memoised
  iteration (uint64, overflow-guarded), first-meeting/LCA climbing,
  adjacent/offset exact finite populations, random odd pairs
  (deterministic xorshift, 200,000 pairs with replacement).
  Build: `gcc -O3 -march=native -o /tmp/coalescence experiments/track-a/trackA_coalescence_2026-12-29.c -lm`
  Runs used: `N full 200000` for N=10^6 (offset cap 200,000) and
  N=10^7; `N scale 200000` for N=10^3..10^7; `1000000 full 200000 1000000`
  (offset cap 10^6).
- `experiments/track-a/trackA_coalescence_checks_2026-12-29.py` — theorem checks and
  breaking tests; final run: ALL CHECKS PASSED (~28 s).

## Definitions

C(n)=n/2 (n even), 3n+1 (n odd). T(x)=(3x+1)/2^{a(x)}, a(x)=v2(3x+1),
for odd x. σ(n)=steps to first reach 1 (σ(1)=0), when it exists.
x,y **merge** (coalesce) if C^i(x)=C^j(y) for some i,j≥0.
**Synchronous** merging: C^t(x)=C^t(y) for some t.
For x,y reaching 1, the **first meeting** w is the common descendant
maximising σ(w) (LCA in the reverse tree rooted at 1, cycle edge cut);
i=σ(x)−σ(w), j=σ(y)−σ(w) are then componentwise minimal among all
meeting pairs, Δ=i−j=σ(x)−σ(y). Coalescence times reported: i+j, max(i,j).
τ=∞ if no merge.

## Proved

**P1. Tail equivalence = merging; classes.** "Orbits intersect" is an
equivalence relation (transitivity by aligning the two meeting indices
on the middle orbit). Each class contains **at most one cycle**; if it
contains a cycle, every element enters that cycle; distinct cycles give
disjoint classes. If a class (in ℕ) contains no cycle, every orbit in it
is injective and tends to ∞ (a value visited twice, or infinitely many
visits to a finite set, would give a cycle). So a positive counterexample
is exactly a second class: a nontrivial cycle basin or a divergent
class. How many positive classes exist is the open problem; checked:
one class up to 10^7 (all σ computed). Sanity: 3n−1 positives and
3n+1 negatives each have ≥3 classes (below).

**P2. Merging ⟺ shifted histories eventually identical.** For odd x,y:
merge under T (equivalently under C) iff ∃i,j with
a_{i+t}(x)=a_{j+t}(y) for all t≥0. Forward is determinism. Converse:
u=T^i(x), v=T^j(y) have identical full exponent histories; if u≠v, P3
forces divergence at a finite step — contradiction, so u=v. Same for
C parity histories (if parities agree forever and difference d≠0,
v2(d) drops by 1 at each even step, never rises, yet d stays even and
even steps are infinite since two odd parities cannot be consecutive).

**P3. Exact exponent-agreement theorem (nearby starts).** Distinct odd
x,y, k=v2(x−y), A_m=sum of first m exponents of x. Then the histories
agree for exactly
  m* = max{m≥0 : A_m ≤ k−1}
initial steps and diverge at step m* (0-indexed). At divergence, with
r=k−A_{m*}≥1, min(a,a′)=r.
Proof: if first m exponents agree, T^m(x)−T^m(y)=3^m(x−y)/2^{A_m} is a
nonzero even integer, so k−A_m=v2(·)≥1. Conversely induction: if first
m−1 agree and A_m(x)≤k−1, then u=T^{m−1}(x),v=T^{m−1}(y) satisfy
v2(3u+1)=a_m(x)<k−A_{m−1}=v2((3u+1)−(3v+1)), so ultrametrically
v2(3v+1)=a_m(x). Divergence and min=r are the same ultrametric fact.
Corollaries: odd neighbours n,n+2 (k=1) **always diverge at the first
exponent** (one is ≡1, other ≡3 mod 4); agreement length m*≤k−1;
2-adic closeness controls agreement only through the cumulative
divisions A_m, and one large exponent ends agreement immediately
(e.g. 5 vs 13, k=3, a=4 vs 3, m*=0).

**P4. Distribution of m*.** Fixed even offset d with v2(d)=k, x odd in
natural density: m* ~ Binomial(k−1, 1/2) exactly,
P(m*=m)=C(k−1,m)/2^{k−1}, 0≤m≤k−1. (A_m≤k−1 iff ≥m successes in
k−1 fair coin flips, a_i being waiting times; uses the journal's
iid-geometric density.) In particular m* depends on d only through
v2(d), not |d|. For two independent odd starts in density,
P(first m exponents agree)=(1/3)^m, so P(m*=m)=(2/3)(1/3)^m.

**P5. Synchronous classes split by phase.** In the basin of a cycle of
period p, synchronous merging is an equivalence with exactly p classes,
indexed by phase φ(x)=τ(x)−index(entry point) mod p, where τ is entry
time to the cycle; φ(Cx)=φ(x)−1 mod p, and equal phase ⟺ synchronous
meeting (take t large, both on the cycle at the same point). Positive
C: p=3, φ=σ mod 3 — merging pairs meet synchronously iff
σ(x)≡σ(y) (mod 3). Positive T: p=1 (1 is fixed), all odd starts
reaching 1 eventually meet synchronously at 1. Negative cycles:
p=2,5,18 under C (m=1,2,7 under T). Breaking example: 3 and 5 merge
(3→10→5) but σ=7 vs 5, so they **never** meet synchronously.

**P6. The synchronous merging step.** C-predecessors of w are 2w and,
iff w≡4 mod 6, (w−1)/3; so a first synchronous C-merge at t>0 comes
through exactly those two branches. T-predecessors of odd w: none if
3|w; else (2^a w−1)/3 for all a≥1 of one fixed parity (a even iff
w≡1 mod 3). A synchronous T-merge step has exponents of equal parity
differing by ≥2, and v2 of the predecessors' difference equals the
smaller exponent.

**P7. Adjacent coalescence is unbounded (proved lower bounds).**
(i) x=2^{t+1}−1, y=x+1, t≥1: if they merge under C then i≥2t
(common descendant is a power of 2; during the run
C^{2r}(x)=x_r odd >1, C^{2r+1}(x)=2x_{r+1}, x_{r+1} odd >1, r<t).
(ii) x=2^{t+1}−1, y=x+2, t≥2: any T-meeting pair has
max(i,j)≥⌈t/2⌉. (Early orbits are disjoint: x_i=3^i2^{t+1−i}−1,
i≤t; T^s(y)=3^s2^{t+1−2s}+1, s<t/2; equality would give
3^i2^{t−i}=3^s2^{t−2s}+1, impossible by parity for i<t, mod 3 / size
for i=t.) In extended sense τ≥ these bounds even if τ=∞.
Sharpness check: t=2 (7 vs 9) meets with max=1=⌈t/2⌉ — the naive
">t/2" version is false, caught by the check script.

**P8. Trunk-split identity for the meeting value.** For a finite set S
of starts reaching 1, children c1,c2 = reverse-tree predecessors of w:
P(LCA=w) over uniform pairs from S is determined by the split of
S_w={x∈S: orbit passes w} into S_{c1}, S_{c2}, {w}∩S:
[(Σ parts)²−Σ parts²]/|S|². Also P(σ(w)≥d)=Σ_{σ(u)=d} p_u²,
p_u=|S_u|/|S| (collision probability at depth d). Every orbit
reaching 1 passes 16,8,4,2,1 at the end; before 16 it comes via 32
or 5, before 5 via 10, before 10 via 20 or 3, before 20 via 40,
before 40 via 80 or 13. This explains the w-distribution below
exactly, given pass-through proportions.

**P9. Identities.** i+j=σ(x)+σ(y)−2σ(w) (equality with σ(x)+σ(y)
iff w=1); Δ=σ(x)−σ(y). Mean coalescence = 2·mean σ − 2·mean σ(w)
for iid pairs.

## Computationally checked

Random odd pairs: sample of 200,000 with replacement per N
(deterministic seed; sampling error on mean i+j ≈0.2, on fractions
≈0.001). σ and pass-through proportions are exact. Adjacent/offset
rows are exact finite populations.

**Random pairs scaling** (mean σ_odd exact):

| N | mean σ_odd | mean i+j | med i+j | mean σ(w) | med σ(w) | P(w≤100) | P(sync) | P(w=1) |
|---|---|---|---|---|---|---|---|---|
| 10^3 | 65.80 | 87.03 | 78 | 22.36 | 8 | 0.759 | 0.334 | 0.00417 |
| 10^4 | 91.34 | 136.14 | 132 | 23.21 | 8 | 0.744 | 0.332 | 0.00041 |
| 10^5 | 113.57 | 182.04 | 178 | 22.59 | 8 | 0.752 | 0.335 | 0.00003 |
| 10^6 | 137.60 | 229.25 | 224 | 22.98 | 8 | 0.751 | 0.334 | 0.00000 |
| 10^7 | 161.46 | 277.41 | 271 | 22.87 | 8 | 0.752 | 0.334 | 0.00000 |

At N=10^6: mean max(i,j)=147.02, mean |Δ|=64.78,
P(σ(w)≥8,16,32,64,128)=0.884, 0.292, 0.185, 0.121, 0.0028;
q75/q95/q99 of σ(w)=19/97/114. Top meeting values:
w=40: 0.4386, 16: 0.1160, 22: 0.0976, 364: 0.0323, 58: 0.0214,
184: 0.0184, 94: 0.0176. Pass-through (exact, all starts ≤10^6):
40: 0.937689 (via 80: 0.462993, via 13: 0.474695; split identity
2·0.4630·0.4747=0.4395 ≈ observed 0.4386, odd-start sample),
16: ~1 (via 32: 0.062284, via 5: 0.937711; 2·product=0.1168),
22: 0.443737 (via 44: 0.253190, via 7: 0.190546; 2·product=0.0965).
σ mod 3 is near-uniform (odd ≤10^7: 0.33264/0.33378/0.33357), hence
P(sync)≈1/3 for random pairs, as P5 requires.

**Adjacent pairs (exact):**

| pairs | N | mean i+j | med | mean σ(w) | med σ(w) | P(sync) | max i+j | max w |
|---|---|---|---|---|---|---|---|---|
| (n,n+1) | 10^6 | 132.35 | 130 | 65.26 | 42 | 0.622 | 703 at (664062,664063), w=40 | 451,990,570 at (917502,917503), i=j=35 |
| (n,n+1) | 10^7 | 155.74 | 156 | 77.40 | 59 | 0.638 | 849 at (5978622,5978623), w=40 | 15,690,529,804 at (4194302,4194303), i=j=45 |
| (n,n+2) odd | 10^6 | 189.79 | 194 | 42.70 | 15 | 0.486 | 703 at (649215,649217), w=40 | 107,616,802 at (873809,873811), i=j=37 |
| (n,n+2) odd | 10^7 | 221.81 | 233 | 50.55 | 15 | 0.508 | 885 at (5598633,5598635), w=40 | 7,265,064,190 at (4310809,4310811), i=j=72 |

Adjacent pairs merge far earlier than random pairs at the same scale
(mean σ(w) 65–77 vs 23; P(σ(w)≥128)=0.187 at 10^6, 0.253 at 10^7,
vs 0.0028 random) and synchronously far more often than 1/3 —
despite P3: odd neighbours' exponent histories diverge immediately.

**Offset pairs (n,n+d), n odd ≤200,000, exact** (random odd pairs at
this scale: mean i+j=196.36, mean σ(w)=22.75, P(sync)=0.334):

| d | v2(d) | mean i+j | mean σ(w) | P(sync) |
|---|---|---|---|---|
| 2 | 1 | 166.94 | 37.38 | 0.465 |
| 4 | 2 | 173.45 | 34.12 | 0.440 |
| 6 | 1 | 177.28 | 32.21 | 0.419 |
| 8 | 3 | 178.83 | 31.43 | 0.418 |
| 10 | 1 | 182.36 | 29.67 | 0.398 |
| 12 | 2 | 182.15 | 29.77 | 0.401 |
| 14 | 1 | 181.97 | 29.87 | 0.403 |
| 16 | 4 | 183.84 | 28.93 | 0.397 |
| 24 | 3 | 186.56 | 27.57 | 0.384 |
| 32 | 5 | 187.86 | 26.92 | 0.382 |
| 64 | 6 | 190.86 | 25.43 | 0.369 |
| 128 | 7 | 193.99 | 23.88 | 0.356 |
| 256 | 8 | 196.33 | 22.73 | 0.346 |
| 1024 | 10 | 197.09 | 22.45 | 0.334 |
| 2048 | 11 | 197.05 | 22.59 | 0.329 |

Mean i+j rises with |d| and saturates at the random-pair level
around d≈256 at this scale; at cap 10^6 saturation is around
d≈1024 (d=2: 189.79, 8: 203.26, 32: 213.38, 128: 221.36,
256: 224.43, 512: 227.10, 1024: 229.08, 2048: 230.05;
random level 229.25). At fixed magnitude there is **no v2(d)
benefit**: d=10,12,14 give 182.36/182.15/181.97; d=20,24,28 give
186.01/186.56/187.05. Coalescence time tracks archimedean distance,
while exponent agreement (P4) tracks only v2(d) — the two notions of
"nearby" decouple.

**Agreement vs coalescence at fixed d=64** (sample 20,000 odd
n≤10^6): mean i+j by m*=0..5: 152.71 (count 640), 178.20 (3084),
205.34 (6310), 230.98 (6343), 254.33 (3024), 286.04 (599).
Longer initial agreement ⇒ **slower** coalescence (m* large means
small early exponents, i.e. a climbing run; m*=5 iff n≡−1 mod 64).
Random-pair agreement sample (50,000 pairs ≤10^6):
P(agree≥m), m=1..6: 0.3373, 0.1127, 0.0375, 0.0130, 0.0043, 0.0014
vs theory (1/3)^m: 0.3333, 0.1111, 0.0370, 0.0123, 0.0041, 0.0014.
m* counts over odd n≤2·10^6 for d=2^k are exactly binomial
(k=6: 31250, 156250, 312500, 312500, 156250, 31250).

**Mersenne families computed** (t up to 120, both merge in all cases
computed): (x,x+1) meets at w=16 for most t≥4, i up to 1462 at
t=100; (x,x+2) under T meets mostly at w=5, e.g. t=120: i=497,
j=290. Lower bounds of P7 hold with wide margin typically.

**Breaking sanity — merging is not universal for similar maps.**
3n−1 on [1,100000] exact basin counts: cycle {1,2}: 33030,
{5,7,10,14,20}: 32104, 18-cycle through 17: 34866. Random-pair
merge probability from counts: 0.333729; adjacent-pair merge
fraction 0.598036. 3n+1 on [−100000,−1]: identical counts by the
sign symmetry (cycles −1, −5, −17 basins 33030/32104/34866), same
merge probabilities. Any argument using only determinism/predecessor
structure must fail here — it cannot prove one positive class.

**Finite agreement ≠ merging.** y=27+2^43 shares the first 30
exponents with 27 (A=42), T^30 values differ by 2·3^30, first
meeting (i,j,w)=(3,217,124), σ(y)=325.

Theorem checks in the Python script: LCA = brute force all pairs
≤200; P3 all distinct odd pairs ≤2001 and 20,000 random 512-bit
pairs; P5 all pairs ≤200; P6 vs brute force x≤200000, odd w<1000;
P7 families t≤120; P4 counts; basins above. All passed.

## What failed / broke (adversarial list)

1. "Nearby starts have similar exponent histories" — false: n,n+2
   diverge at step 0 always (P3). Adjacent merging is nevertheless
   much faster than random — different mechanism (deep shared
   ancestor), not history similarity.
2. "2-adic closeness speeds merging" — false at fixed |d| (offset
   table); v2(d) controls agreement length only, and longer
   agreement at fixed d predicts slower coalescence (d=64 table).
3. "Merging pairs meet synchronously / at w=1" — false: random pairs
   sync 33.4% (=phase effect, P5), w=1 in 0/200,000 at N=10^6;
   modal w=40 (43.9%), explained by trunk split (P8).
4. "Adjacent coalescence time is bounded / small" — false: proved
   unbounded (P7), records i+j=849 (n,n+1) and 885 (odd n,n+2) at
   10^7, meeting values up to 1.57·10^10.
5. "Mean σ(w) for random pairs grows like mean σ" — not in data:
   mean σ(w)≈22.4–23.2, median 8, P(w≤100)≈0.75 stable over
   N=10^3..10^7 while mean σ_odd grows 65.8→161.5. (Stability is
   empirical; no limit proved — see Idea.)
6. Naive ">t/2" Mersenne bound — false at t=2; corrected to ⌈t/2⌉.
7. "All pairs merge" as a generic functional-graph fact — false for
   3n−1 / negatives (merge prob ≈1/3 random, 0.598 adjacent).

## Idea / open (not proved)

- Limiting distribution of (w, σ(w)) for random odd pairs ≤N as
  N→∞, equivalently limiting pass-through proportions p_u for fixed
  u and bounded mean σ(w). Data are stable over four decades
  (pass 40: 0.93724/0.93769/0.93791 at 10^5/10^6/10^7) but this is
  a statement about orbit-hitting densities, not proved here.
- Adjacent-pair asymptotics: mean σ(w) grows (65.3→77.4 per decade
  for (n,n+1)), P(sync) rises 0.622→0.638 (odd: 0.486→0.508).
  Limit/rate unknown; Δ=σ(n)−σ(n+1) mod 3 concentration is the
  mechanism to analyse.
- Offset saturation scale d*(N)≈256 at N=2·10^5, ≈1024 at N=10^6:
  whether d*(N) grows proportionally to N (ratio ~1/800–1/1000 in
  data) is untested beyond two scales.

## Next step

Analyse Δ=σ(n)−σ(n+1) (distribution and mod 3) and the deep-ancestor
sharing P(σ(w)≥d) for adjacent pairs via subtree partition at depth
d (P8 collision formula with adjacent-pair joint counts instead of
p_u²): that is where the adjacent-vs-random gap and the sync excess
live. Formalisation candidates if wanted: P3 (agreement theorem) and
P5 (phase classes) are short and self-contained for Lean on top of
the existing accel/accelExp infrastructure.
