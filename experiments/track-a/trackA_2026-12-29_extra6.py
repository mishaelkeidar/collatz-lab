"""Track A extra6, 29 Dec 2026: repair of the inner-block bound gap
in Hercher's Theorem 21 proof (arXiv:2201.00406v3), final step m2=m.

Setting (extra4/extra5): hypothetical nontrivial cycle, m_loc = 91
local minima n_i, block run lengths k_i (sum k_i = K odd elements),
T(n_i) = sum of reciprocals of the odds in block i, S = sum_i T(n_i),
delta = log2(3), and 0 < (K+L)/K - delta < S/(3K ln2)   (*).
Extra5 Part II (max-k block + backward chain + cited Thm 14 segment
bound, X0 = 2^71) excluded m_loc <= 90 and reached, for m_loc = 91,
the plateau K >= K0 = 205632218873398596256, where its error bound
(min_h E ~ 1.5572e-41) was ~25x too big to cross p/q - delta
~ 6.2447e-43.  This script certifies the missing final step.

New counting lemma (proved in the .md): put x_i = log2(n_i+1) and
D = 317/200 > delta.  Then k_i <= x_i (2^k_i | n_i+1, extra5 Lemma 8)
and x_{i+1} <= D x_i (extra5 Lemma 20, n_{i+1} < (n_i+1)^delta/2).
Hence sum_i x_i >= K.  If r of the x_i are <= s, the cycle splits
into r stretches starting at those small blocks; inside a stretch of
length g the x's are <= s, Ds, ..., D^{g-1}s.  Concentrating the
stretch lengths (convexity) maximises the total at lengths
(m-r+1, 1, ..., 1), so

    K <= sum_i x_i <= s * G_r,
    G_r := (D^{m-r+1}-1)/(D-1) + (r-1).

Therefore the r-th smallest x_(r) satisfies x_(r) >= K/G_r: at most
one minimum can be near the bottom, the second is >= ~D times
higher in log scale, etc.  This is the correct replacement for
Hercher's pointwise claim about later minima in a window (which is
false from forward dynamics alone; see the explicit drop example
checked below).  With T(n_i) < 3/n_i (extra5) and n_i > 2^71
(cited verification bound, via extra5), S is bounded exactly, E =
S/(3 K0 ln2_lo) comes out below the plateau gap, and the exact
Farey certificate of extra5 then jumps K past the cited
Simons-de Weger upper bound.  So m_loc = 91 is excluded too,
modulo the cited inputs only (opening, upper bound, X0 = 2^71,
Thm 14/Lemma 9 inside extra5 Part II).  Theorem 21's statement is
NOT used.  mpmath only guesses the Farey candidate; all checks exact.
"""
from fractions import Fraction
from math import floor, gcd

# ---------------------------------------------------------- ln enclosures
def ln_interval(y: Fraction, N: int):
    partial = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1)
                  for k in range(N))
    tail_upper = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail_upper

ln2_lo, ln2_hi = ln_interval(Fraction(1, 3), 60)
ln3_lo, ln3_hi = ln_interval(Fraction(1, 2), 90)
d_lo, d_hi = ln3_lo / ln2_hi, ln3_hi / ln2_lo
assert Fraction(79, 50) < d_lo < d_hi < Fraction(317, 200)
assert 2 ** 317 > 3 ** 200 and 2 ** 79 < 3 ** 50
D = Fraction(317, 200)          # rational upper bound for delta
assert d_hi < D
print("delta enclosure width ~ %.3e; D = 317/200 > delta" % float(d_hi - d_lo))

# ------------------------------------------- Farey denominator certificate
# (extra5, proved there): neighbours L,R of r/s with determinant 1,
# L < delta and R > delta+E  =>  every fraction in (delta, delta+E)
# has denominator >= s.  Candidate guessed numerically, certified exact.
from mpmath import mp, mpf, log as mplog, floor as mpfloor
mp.dps = 60
_delta_num = mplog(3) / mplog(2)

def _cf(x, n=100):
    a = []
    for _ in range(n):
        ai = int(mpfloor(x)); a.append(ai); x = 1 / (x - ai)
    return a

def _conv(a):
    pm2, pm1, qm2, qm1 = 0, 1, 1, 0
    for ai in a:
        p, q = ai * pm1 + pm2, ai * qm1 + qm2
        pm2, pm1, qm2, qm1 = pm1, p, qm1, q
    return pm1, qm1

def certify_denominator(E: Fraction):
    err = mpf(E.numerator) / mpf(E.denominator)
    A, B = _cf(_delta_num), _cf(_delta_num + err)
    k = 0
    while A[k] == B[k]:
        k += 1
    r, s = _conv(A[:k] + [min(A[k], B[k]) + 1])   # numeric guess only
    assert gcd(r, s) == 1 and s > 1
    inv = pow(r, -1, s)
    qL = inv % s or s;  pL = (r * qL - 1) // s
    qR = (-inv) % s or s; pR = (r * qR + 1) // s
    assert r * qL - pL * s == 1 and pR * s - r * qR == 1
    assert Fraction(pL, qL) < d_lo
    assert Fraction(pR, qR) > d_hi + E
    return r, s

# ------------------------------------------------- pointwise bound is false
# Explicit two-block segment: a huge local minimum whose next local
# minimum is just above X0 = 2^71.  Forward dynamics alone gives no
# lower bound on later minima.  (A segment, not a full cycle: it
# refutes the proof step, not Theorem 21's statement.)
X0 = 2 ** 71
n_next = X0 + 3                       # odd, > X0, not divisible by 3
ell = 200
assert (2 ** ell * n_next + 1) % 3 == 0
a = (2 ** ell * n_next + 1) // 3
assert a % 2 == 1                     # a odd
n = 2 * a - 1                         # n + 1 = 2a, so k = v2(n+1) = 1
assert (n + 1) % 4 == 2
peak = (3 * n + 1) // 2               # C(n), the block maximum
assert peak == 3 * a - 1 == 2 ** ell * n_next
assert n_next % 2 == 1                # so v2(peak) = ell exactly,
# i.e. ell e-steps land exactly on n_next: next local minimum.
assert (n_next + 1) % 8 == 4          # k_next = v2(n_next+1) = 2
# log2(n+1) ~ 270.4 while log2(n_next+1) ~ 71: the next minimum is
# nowhere near n^delta (log2 ~ 428).  T(n_next) > 1/n_next > 1/(2 X0).
assert 2 ** 270 < n + 1 < 2 ** 271
assert Fraction(1, n_next) > Fraction(1, 2 * X0)
print("\ndrop example: n+1 in (2^270, 2^271), k=1, next minimum "
      "n_next = 2^71+3 after ell=200 e-steps; T(n_next) > 1/(2 X0).")
print("=> no pointwise lower bound on later minima from dynamics alone.")

# ------------------------------------------------------- counting lemma
M = 91
K0 = 205632218873398596256            # extra5 Part II plateau, m_loc=91
p_plateau = 325919355854421968365     # plateau fraction p/q, q = K0
assert gcd(p_plateau, K0) == 1

def G(r: int) -> Fraction:
    """Max of sum_i x_i / s given r blocks with x_i <= s (m = M)."""
    return (D ** (M - r + 1) - 1) / (D - 1) + (r - 1)

# sanity: G_1 = sum_{j<91} D^j, G_91 = 91, G decreasing in r
assert G(1) == sum(D ** j for j in range(M))
assert G(M) == M
assert all(G(r) > G(r + 1) for r in range(1, M))

# x_(r) >= K/G_r >= K0/G_r;  n_(r) >= 2^{floor(K0/G_r)} - 1 and
# n_(r) > 2^71.  T(n_(r)) < 3/n_(r); cap exponents at 400 (exact:
# larger floor only makes the term smaller).
S_bound = Fraction(0)
rows = []
for r in range(1, M + 1):
    s_r = Fraction(K0) / G(r)
    e = min(floor(s_r), 400)
    denom = max(X0 + 1, 2 ** e - 1)
    S_bound += Fraction(3, denom)
    if r <= 6 or r == M:
        rows.append((r, float(s_r), floor(s_r)))
for r, s_r, fl in rows:
    print("r=%2d  x_(r) >= K0/G_r = %12.4f  (floor %d)" % (r, s_r, fl))
print("S <= %.6e  (= %.4f / X0)" % (float(S_bound), float(S_bound * X0)))

E = S_bound / (3 * K0 * ln2_lo)       # (*) with K >= K0
gap_lo = Fraction(p_plateau, K0) - d_hi   # exact lower bound on p/q-delta
print("E <= %.6e ; plateau gap p/q - delta > %.6e ; margin x%.3f"
      % (float(E), float(gap_lo), float(gap_lo / E)))
assert E < gap_lo                     # crosses the plateau, exactly
assert E < Fraction(62447, 10 ** 47)  # below extra5's 6.2447e-43 target

r_new, s_new = certify_denominator(E)
upper91 = Fraction(14784, 10000) * M * d_hi ** M   # cited SdW formula
print("\nFarey step: K >= %d" % s_new)
print("cited upper bound K < %.6e ; crossed: %s"
      % (float(upper91), s_new > upper91))
assert s_new > K0
assert s_new > upper91
print("\n=> m_loc = 91 excluded modulo cited inputs (SdW opening +")
print("   upper bound, X0 = 2^71, Thm 14/Lemma 9 via extra5 Part II).")
print("   With extra5's m_loc <= 90 exclusion: m_loc >= 92.")
print("   Theorem 21 statement not used.")
print("\nALL EXACT CHECKS PASSED")
