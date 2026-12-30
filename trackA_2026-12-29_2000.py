"""Track A, 29 Dec 2026 20:00: can the extra5/extra6 chain push
m_loc >= 92 to m_loc >= 93 (exclude m_loc = 92)?

Answer certified here (exact rational arithmetic throughout;
mpmath only guesses continued-fraction / Farey candidates, every
candidate is then verified exactly):

NO with the current inputs -- but the gap is now concentrated in a
single value of K.  For m_loc = 92:

1. Opening without Simons-de Weger: from (*) and sum_{odd x} 1/x
   <= K/X0 (X0 = 2^71 cited verification), E0 = 1/(3 X0 ln2) and
   the exact Farey certificate give K >= 72,057,431,991.
2. Repaired chain of extra5 (max-k block + backward chain +
   segment bound, the latter proved on paper in the 14:00 report
   modulo X0; abstract form in Lean) reaches the same plateau
   q = 205,632,218,873,398,596,256 and stalls there:
   min_h E_seg = 1.7351e-41, a factor 27.79 above the plateau
   gap p/q - delta = 6.2447e-43.
3. Counting lemma of extra6 at the plateau, m_loc = 92:
   x_(1) >= 47.59 (below the X0 cap 71, so the smallest block
   contributes the full 3/X0), x_(2) >= 75.44, x_(3) >= 119.57,
   S <= 3.1875/X0, E_count = 3.157058e-42 = 5.0556 * gap.
   So counting alone does not cross the plateau (for m_loc = 91
   the same computation gives E/gap = 0.297, reproducing extra6).
   Even deleting all r >= 2 terms leaves a factor 4.758.
4. Refined Farey enumeration (new here): nevertheless every
   K in [q, upper92) except K = q itself is excluded, where
   upper92 = 1.4784*92*delta^92 < 3.430260e20 is the cited
   Simons-de Weger upper bound.  Indeed p42/q42 < delta < p/q
   are consecutive convergents (determinant 1, verified exactly);
   a fraction strictly between them has denominator
   >= q+q42 with equality only for the mediant, which is < delta
   (exact), and any other such denominator exceeds upper92;
   a fraction > p/q, != p/q, has gap >= (p/q-delta) + 1/(K q)
   > 1.4801e-41 > E_count(q) >= E_count(K) (monotone in K);
   and a fraction equal to p/q forces q | K, hence K = q since
   upper92 < 2q.  Therefore m_loc = 92 forces K = q exactly,
   modulo the cited inputs below.
5. At K = q the exact identity gap = sum_x ln(1+1/(3x))/(q ln2)
   forces S*X0 = 0.63048942217073... (interval width 7.1e-15),
   T_(1)*X0 in [0.442989..., 0.630489...], and every local
   minimum satisfies 1.586069 X0 < n_i, with n_(1) < 6.772171 X0.
   No contradiction from the present inequalities: excluding
   K = q needs new input (minima-chain residue tracking of
   Hercher Corollary 19/29 type, or better verification).
6. Sensitivity: verification bound X0' > 6.772171 * 2^71
   (= 2^73.7596...) would make E_count < gap and exclude
   m_loc = 92 by the same enumeration; at X0' = 4*2^71 the
   ratio E/gap is still 1.487, at 6*2^71 it is 1.090, at
   7*2^71 it is 0.977 (Farey jump to 7.941964e21 > upper92).

Cited inputs (not proved here): verification X0 = 2^71;
Simons-de Weger upper bound K < 1.4784*m_loc*delta^m_loc.
The Simons-de Weger opening K > 7e11 is NOT needed for m_loc=92
(step 1 replaces it).  Segment bound: proved on paper at 14:00
modulo X0, abstract (H0)-(H6) form in Lean, dynamics connection
not formalised end to end.  Theorem 21 / Corollary 19 / 29 are
not used.  No proof of the Collatz conjecture is claimed.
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
D = Fraction(317, 200)
assert d_hi < D
print("delta enclosure width ~ %.3e" % float(d_hi - d_lo))

# ------------------------------------------- Farey denominator certificate
# (extra5): neighbours L,R of r/s with determinant 1, L < delta and
# R > delta+E  =>  every fraction in (delta, delta+E) has
# denominator >= s.  Candidate guessed numerically, certified exact.
from mpmath import mp, mpf, log as mplog, floor as mpfloor
mp.dps = 80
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

X0 = 2 ** 71          # cited verification bound
M = 92
upper92 = Fraction(14784, 10000) * M * d_hi ** M   # cited SdW formula
print("cited upper bound m_loc=92: K < %.6e" % float(upper92))

# ------------------------------------------------- 1. opening, no SdW
# (*) 0 < A/K - delta < S/(3K ln2), S = sum_{odd x} 1/x <= K/X0
# (every odd x in the cycle exceeds X0), so A/K - delta < E0.
E0 = Fraction(1, 3 * X0) / ln2_lo
r0, K_open = certify_denominator(E0)
print("\nopening: E0 = %.6e -> K >= %d" % (float(E0), K_open))
assert K_open == 72057431991

# --------------------------------------- 2. repaired chain (extra5) m=92
def repaired_E(K_lower: int, h: int, X0v: int, m_loc: int) -> Fraction:
    Km = -(-K_lower // m_loc)
    negl = sum(Fraction(3, 2 ** min(
        floor(Fraction(Km - 1) * Fraction(200, 317) ** j), 400))
        for j in range(h))
    rem = m_loc - h
    first = Fraction(97 * rem + 73, 54 * X0v) if rem else Fraction(0)
    return (first + negl) / (3 * K_lower * ln2_lo)

print("\nrepaired chain, m_loc=92, X0=2^71:")
K = K_open
while True:
    h, E = min(((h, repaired_E(K, h, X0, M)) for h in range(1, M + 1)),
               key=lambda t: t[1])
    r, s = certify_denominator(E)
    print("K>=%-22d h=%2d E_seg<=%.4e -> K>=%d" % (K, h, float(E), s))
    if s <= K:
        assert s == K
        E_seg_stall, h_stall = E, h
        break
    K = s
q = K
p = r
assert q == 205632218873398596256
assert p == 325919355854421968365
assert gcd(p, q) == 1
gap_lo = Fraction(p, q) - d_hi     # exact lower bound on p/q - delta
gap_hi = Fraction(p, q) - d_lo
print("plateau q = %d, p/q - delta in (%.6e, %.6e)"
      % (q, float(gap_lo), float(gap_hi)))
print("segment stall: min_h E_seg = %.6e (h=%d), factor %.4f above gap"
      % (float(E_seg_stall), h_stall, float(E_seg_stall / gap_lo)))
assert E_seg_stall > gap_hi        # stall certified: p/q in interval

# --------------------------------------- 3. counting lemma (extra6) m=92
def counting(m_loc: int, K0: int, X0v: int):
    def G(r):
        return (D ** (m_loc - r + 1) - 1) / (D - 1) + (r - 1)
    terms, rows = [], []
    for r in range(1, m_loc + 1):
        s_r = Fraction(K0) / G(r)
        e = min(floor(s_r), 400)
        terms.append(Fraction(3, max(X0v + 1, 2 ** e - 1)))
        if r <= 6:
            rows.append((r, s_r))
    S = sum(terms)
    return G, terms, rows, S, S / (3 * K0 * ln2_lo)

G, terms, rows, S_bound, E_count = counting(M, q, X0)
print("\ncounting at plateau, m_loc=92:")
for r, s_r in rows:
    print("r=%d  x_(r) >= %.4f (floor %d)" % (r, float(s_r), floor(s_r)))
print("S <= %.6e = %.6f/X0 ; E_count <= %.6e ; E_count/gap = %.6f"
      % (float(S_bound), float(S_bound * X0), float(E_count),
         float(E_count / gap_lo)))
assert floor(rows[0][1]) == 47 and floor(rows[1][1]) == 75
assert E_count > gap_hi            # counting does not cross plateau
assert certify_denominator(E_count) == (p, q)   # no Farey progress
rest = sum(terms[1:])
print("r>=2 terms sum to %.6f/X0; r=1 term alone is factor %.6f "
      "above the needed S" % (float(rest * X0),
                              float(terms[0] / (gap_lo * 3 * q * ln2_lo))))
# sanity: same computation at m_loc=91 reproduces extra6 crossing
_, _, _, _, E91 = counting(91, q, X0)
print("sanity m_loc=91: E_count/gap = %.6f (<1, extra6)"
      % float(E91 / gap_lo))
assert E91 < gap_lo

# --------------------------------------- 4. refined Farey enumeration
# Consecutive convergents bracketing delta (guessed via CF, verified
# exactly): p42/q42 < delta < p/q, determinant 1.
cf = _cf(_delta_num, 60)
p42, q42 = _conv(cf[:43])
p43, q43 = _conv(cf[:44])
assert (p43, q43) == (p, q)
assert Fraction(p42, q42) < d_lo and Fraction(p, q) > d_hi
assert p * q42 - p42 * q == 1
print("\nconvergents: p42/q42 = %d/%d < delta < p/q, det = 1"
      % (p42, q42))
mediant = Fraction(p + p42, q + q42)
assert mediant < d_lo              # mediant is below delta, exact
print("mediant denominator q+q42 = %d < upper92, but mediant < delta"
      % (q + q42))
assert q + q42 < upper92 < q + 2 * q42   # other (u,v) exceed upper
assert upper92 < 2 * q                   # p/q case forces K = q
# Fraction > p/q, != p/q: gap >= gap_lo + 1/(K q) > gap_lo + 1/(upper q)
above_lo = gap_lo + 1 / (upper92 * q)
print("fraction > p/q: gap > %.6e = %.4f * E_count(q)"
      % (float(above_lo), float(above_lo / E_count)))
assert above_lo > E_count
# E_count(K) <= E_count(q) for K >= q: each counting term is
# nonincreasing in K and the denominator 3K ln2_lo increases.
# Hence, with (*) : A/K in (delta, delta+E_count(K)) forces K = q.
print("=> m_loc=92 forces K = q exactly (modulo cited X0 + SdW upper)")

# --------------------------------------- 5. forced S at K = q
# gap = sum_x ln(1+1/(3x))/(q ln2), t - t^2/2 < ln(1+t) < t,
# sum t = S/3, sum t^2/2 <= S/(18 X0).
S_lo = 3 * q * ln2_lo * gap_lo
S_hi = 3 * q * ln2_hi * gap_hi / (1 - Fraction(1, 6 * X0))
print("\nforced S*X0 in (%.14f, %.14f), width %.3e"
      % (float(S_lo * X0), float(S_hi * X0), float((S_hi - S_lo) * X0)))
T1_lo = S_lo - rest                # T_(1) = S - sum_{r>=2} T_(r)
print("T_(1)*X0 in [%.12f, %.12f]"
      % (float(T1_lo * X0), float(S_hi * X0)))
print("every n_i > %.6f X0 ; n_(1) < %.6f X0"
      % (float(1 / (S_hi * X0)), float(3 / (T1_lo * X0))))
assert S_lo < S_hi < S_bound       # consistent, no contradiction

# --------------------------------------- 6. verification sensitivity
Sneed_lo = gap_lo * 3 * q * ln2_lo
Xthr = 3 / (Sneed_lo - rest)       # X0' above this: E_count < gap
print("\nverification threshold X0'/2^71 = %.6f (2^%.4f total)"
      % (float(Xthr / X0), 71 + float(mp.log(Xthr / X0) / mp.log(2))))
assert 6 * X0 < Xthr < 7 * X0 and Xthr < 2 ** 75 - 1
for f in (4, 6, 7):
    _, _, _, _, Ef = counting(M, q, f * X0)
    print("X0'=%d*2^71: E_count/gap = %.6f, Farey -> %d"
          % (f, float(Ef / gap_lo), certify_denominator(Ef)[1]))
    if f < 7:
        assert Ef > gap_hi
    else:
        assert Ef < gap_lo
        assert certify_denominator(Ef)[1] > upper92

print("\nALL EXACT CHECKS PASSED")
print("m_loc=92 NOT excluded; it forces K=q, S*X0=0.63048942217073,")
print("n_(1) in (1.586069, 6.772171) X0.  Gap: factor %.4f in E_count,"
      % float(E_count / gap_lo))
print("or verification X0' > %.6f * 2^71, or new dynamical input."
      % float(Xthr / X0))
