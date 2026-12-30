# Track A scratch — cycles & Diophantine approximation (28 Dec 2026 evening)

Notation: m = number of odd elements in cycle (literature calls this K),
A = sum a_i, alpha = log2(3), x_min/x_max = min/max odd element.
Literature "m-cycle" (Hercher) = m local minima, a different parameter.

## 1. Crude inequalities rule out exactly m = 1, 2, 4 (proved)
Nontrivial cycle: 3^m < 2^A <= (10/3)^m, i.e. A in (m*alpha, m*log2(10/3)],
interval length m*log2(10/9) = 0.15200...*m > 1 for m >= 7, so an integer
A always exists for m >= 7. Remaining: m=3,A=5; m=5,A=8; m=6,A=10 work;
m=1: 2^A in (3,10/3]; m=2: (9,100/9]; m=4: (81,10000/81] contain no power
of 2. So the crude inequalities alone can never rule out any m >= 7
(or 3,5,6).

## 2. Approximation quality (proved)
0 < A/m - alpha = (1/m) sum log2(1 + 1/(3x_i))
  < 1/(3 ln2 x_min) = 0.480898.../x_min        [ln(1+t) < t]
  > 1/((3 x_max + 1) ln2)                       [ln(1+t) > t/(1+t)]
So A/m is a one-sided approximation to alpha with error O(1/x_min),
independent of m. This is the sharp form; the earlier bound
9 x_min <= 4m 3^m came from the much weaker integrality input
2^A - 3^m >= 1. Minor constant sharpening of that:
x_min < m 3^(m-1) / (1 - 1/(2*3^m))  [ln(1+3^-m) > 3^-m - 3^-2m/2],
still giving exactly m >= 43 from x_min >= 2^71 (m=42 excluded, 43 not).

## 3. Continued fractions + Farey => m >= 72,057,431,991 (conditional)
Assume literature verification: all starts < 2^71 reach 1, so x_min > 2^71
and 0 < A/m - alpha < eps := 1/(3 ln2 2^71) = 2.0367e-22.
CF of alpha (120-digit mpmath, experiments/track-a/trackA_cf.py): [1;1,1,2,2,3,1,5,2,23,2,2,1,1,55,...]
Convergents: p21/q21 = 10439860591/6586818670, err +2.2172e-21;
p22/q22 = 103768467013/65470613321, err -1.0163e-22.
Semiconvergent s = (p21+p22)/(q21+q22) = 114208327604/72057431991,
err +1.1034e-22 < eps (so s itself is NOT excluded; threshold is sharp
for this input).
Determinants (exact integer check): p21 q22 - p22 q21 = 1, hence also
s q22 - p22 q_s = p21 q_s - s q21 = 1 (Farey neighbours).
Farey lemma: a/b < e/f < c/d with bc - ad = 1 implies f >= b + d
(proof: 1/(bd) = c/d - a/b >= 1/(bf) + 1/(df)).
Now p22/q22 < alpha < A/m < alpha + eps < p21/q21. Cases:
- A/m = s: m >= q_s = 72,057,431,991 (s in lowest terms).
- p22/q22 < A/m < s: m >= q22 + q_s = 137,528,045,312.
- s < A/m < p21/q21: m >= q_s + q21 = 78,644,250,661.
Hence m >= 72,057,431,991.
Caveat: positions of alpha vs p21,p22,s and eps comparisons are
120-digit numerical (margins ~1e-22, i.e. ~98 digits of headroom),
not interval-certified here. This reproduces the known literature
bound K > 7.2e10 odd members; Hercher's m >= 92 is about local
minima, not odd members. Next CF threshold: q23 = 137,528,045,312
(= 1.375e11, the "next bound" in Hercher's abstract) would need
eps < err(s) = 1.1034e-22, i.e. x_min larger by factor ~1.85 or a
sharper reciprocal-sum estimate using cycle structure.

## 4. Exhaustive composition check extended to m <= 20 (computed)
experiments/track-a/trackA_cycle_extend.c: exact integer enumeration of all compositions
a_1+...+a_m = A in the allowed A-range, checking C mod (2^A - 3^m) = 0.
Validated: counts match binomial C(A-1,m-1); m<=12 agrees with
src/cycle_check.py / brute-force Python (no hits).
Result: m <= 20, total 2,333,838,384 compositions, ZERO with
C = 0 mod (2^A - 3^m), hence no nontrivial cycles with m <= 20.
Growth ~x4 per m (m=21 alone: 5.21e9 compositions) — brute force
dies quickly; and m >= 7.2e10 above makes small-m exclusion moot
given the 2^71 verification. Its value is only as an unconditional
check independent of that verification.

## 5. Why Diophantine approximation alone cannot close the cycle case
The inequalities 0 < A/m - alpha < 0.481/x_min have solutions with
m, x_min arbitrarily large: take convergents p_k/q_k > alpha
(error ~ c/q_k^2) and x_min ~ q_k^2. Approximation forces m to be
large compared with sqrt(x_min)-scale, never a contradiction, because
x_min is not bounded above. Closing cycles needs the exact
integrality/parity structure (C divisible by 2^A - 3^m AND the v2
pattern matching), and to bound local minima one needs an upper
bound on K in terms of the number of blocks (Simons–de Weger /
Hercher) to play against the lower bound K > 7.2e10. That upper
bound grows with the number of blocks, so it only ever excludes
finitely many block counts. Even full cycle exclusion would leave
divergent orbits untouched.
