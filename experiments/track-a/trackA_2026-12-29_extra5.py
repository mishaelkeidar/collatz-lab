"""Track A extra5, 29 Dec 2026: rigorous (exact rational) bootstrap.

Two chains for a hypothetical nontrivial cycle with m_loc = 91 local
minima, K odd elements, delta = log2(3):

Part I: Hercher's Theorem 21 chain (m2 = 47,67,77,82,86,88,91,
X0 = 704*2^60) with every numerical inequality certified in exact
rational arithmetic: premise, v lower bound, error bound E, and the
denominator step via an exact Farey-neighbour certificate (replacing
Lemma 22).  CONDITIONAL on the statement of Theorem 21 as a cited
black box: its printed proof has a gap (see the .md file), so this
part does NOT prove Theorem 21.

Part II: a repaired bootstrap proved from elementary lemmas
(max-k block + backward chain n_{i-j} > n_i^{delta^{-j}}), plus
Hercher's Theorem 14 segment bound (cited; uses Lemma 9).  Run at
X0 = 704*2^60 and at X0 = 2^71.  It stalls below the cited
Simons-de Weger upper bound in both cases; the stall is certified
exactly (for every h, our error bound exceeds p/q - delta for the
plateau fraction p/q, so the Farey step cannot pass it).  The same
repaired chain at X0 = 2^71 does exclude every m_loc <= 90.

Cited inputs (not proved here): opening K > 7*10^11 for m_loc <= 91
and upper bound K < 1.4784*m_loc*delta^{m_loc} (Simons-de Weger via
Hercher); verification bound X0; Theorem 14 / Lemma 9 (Part II);
Theorem 21 statement (Part I only).  Corollaries 19 and 29 are NOT
used.  mpmath is used ONLY to guess candidate fractions r/s; every
candidate is then certified exactly, so no floating point decides
anything.
"""
from fractions import Fraction
from math import floor, gcd

# ---------------------------------------------------------- ln enclosures
# ln((1+y)/(1-y)) = 2*sum_{k>=0} y^{2k+1}/(2k+1), tail bounded by a
# geometric series.  ln2: y=1/3.  ln3: y=1/2.
def ln_interval(y: Fraction, N: int):
    partial = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1)
                  for k in range(N))
    tail_upper = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail_upper

ln2_lo, ln2_hi = ln_interval(Fraction(1, 3), 60)
ln3_lo, ln3_hi = ln_interval(Fraction(1, 2), 90)
d_lo, d_hi = ln3_lo / ln2_hi, ln3_hi / ln2_lo   # delta enclosure
assert Fraction(79, 50) < d_lo < d_hi < Fraction(317, 200)
assert 2 ** 317 > 3 ** 200 and 2 ** 79 < 3 ** 50  # 79/50 < delta < 317/200
print("delta enclosure width ~ %.3e" % float(d_hi - d_lo))

def ln_rat_interval(t: Fraction):
    """ln(t) enclosure, reducing t by powers of 2 into [1,2)."""
    e = 0
    while t >= 2:
        t /= 2; e += 1
    while t < 1:
        t *= 2; e -= 1
    lo, hi = ln_interval((t - 1) / (t + 1), 60)
    return lo + e * ln2_lo, hi + e * ln2_hi

# log2((162/97)*704*2^60) = 67 + 4*delta + log2(11) - log2(97),
# since 162*704 = 2^7 * 3^4 * 11.
ln11_lo, ln11_hi = ln_rat_interval(Fraction(11))
ln97_lo, ln97_hi = ln_rat_interval(Fraction(97))
log2arg_lo = 67 + 4 * d_lo + (ln11_lo - ln97_hi) / ln2_hi
log2arg_hi = 67 + 4 * d_hi + (ln11_hi - ln97_lo) / ln2_lo
print("log2((162/97)*704*2^60) in (%.12f, %.12f)"
      % (float(log2arg_lo), float(log2arg_hi)))

# ------------------------------------------- Farey denominator certificate
# Candidate r/s is guessed numerically; certification is exact:
# neighbours L=pL/qL, R=pR/qR with r*qL-pL*s = pR*s-r*qR = 1,
# L < delta and R > delta+E imply every fraction in (delta, delta+E)
# has denominator >= s (see .md for the three-line proof).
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
    """Return (r, s) with exact proof: denom >= s on (delta, delta+E)."""
    err = mpf(E.numerator) / mpf(E.denominator)
    A, B = _cf(_delta_num), _cf(_delta_num + err)
    k = 0
    while A[k] == B[k]:
        k += 1
    r, s = _conv(A[:k] + [min(A[k], B[k]) + 1])   # numeric guess only
    assert gcd(r, s) == 1 and s > 1
    inv = pow(r, -1, s)
    qL = inv % s or s;  pL = (r * qL - 1) // s   # r*qL - pL*s = 1
    qR = (-inv) % s or s; pR = (r * qR + 1) // s  # pR*s - r*qR = 1
    assert r * qL - pL * s == 1 and pR * s - r * qR == 1
    assert Fraction(pL, qL) < d_lo        # L < delta, exact
    assert Fraction(pR, qR) > d_hi + E    # R > delta + E, exact
    return r, s

M = 91
K_OPEN = 7 * 10 ** 11                      # cited opening bound
upper91 = Fraction(14784, 10000) * M * d_hi ** M   # cited formula, exact eval
print("Simons-de Weger upper bound at m_loc=91: K < %.6e" % float(upper91))
assert upper91 < 22 * 10 ** 19

# ------------------------------------------------ Part I: Theorem 21 chain
print("\n=== Part I: Hercher Thm 21 chain, exact (CONDITIONAL on Thm 21) ===")
X0_OLD = 704 * 2 ** 60
K = K_OPEN
for m2 in [47, 67, 77, 82, 86, 88, 91]:
    # Premise: ((delta^m2-1)/(delta-1)) * log2((162/97) X0) <= (m2/M) K.
    # (delta^m2-1)/(delta-1) = sum_{j<m2} delta^j <= sum d_hi^j.
    lhs_hi = sum(d_hi ** j for j in range(m2)) * log2arg_hi
    assert lhs_hi <= Fraction(m2, M) * K, m2
    # v = (m2/M) K / sum_{j<m2} delta^j >= v_lo >= V (integer).
    v_lo = Fraction(m2, M) * K / sum(d_hi ** j for j in range(m2))
    V = floor(v_lo)
    assert V >= 1
    if m2 == M - 1:
        first = Fraction(3, X0_OLD)
    elif m2 == M:
        first = Fraction(0)
    else:
        first = Fraction(97 * (M - m2) + 73, 54 * X0_OLD)
    # 3/(2^v-1) + 3(m2-1)/(2^v-1)^delta, using 2^v-1 >= 2^V-1,
    # delta >= 3/2, sqrt(2^V-1) >= 2^{floor((V-1)/2)}.
    base = 2 ** V - 1
    negl = Fraction(3, base) + Fraction(3 * (m2 - 1),
                                        base * 2 ** ((V - 1) // 2))
    E = (first + negl) / (3 * K * ln2_lo)   # error bound, exact rational
    r, s = certify_denominator(E)
    print("m2=%2d  K>=%-22d v>=%-8.4f E<=%.4e  ->  K>=%d"
          % (m2, K, float(v_lo), float(E), s))
    assert s > K
    K = s
print("final K >= %d > upper bound %.6e : %s"
      % (K, float(upper91), K > upper91))
assert K > upper91
print("=> m_loc=91 excluded IF Thm 21 statement + cited inputs accepted.")

# ------------------------------------------------ Part II: repaired chain
# h blocks ending at a max-k block are huge (backward chain); the
# other M-h consecutive blocks are bounded by Thm 14 (cited).
def repaired_E(K_lower: int, h: int, X0: int, m_loc: int = M) -> Fraction:
    Km = -(-K_lower // m_loc)              # ceil(K_lower/m_loc) <= k_max
    negl = sum(Fraction(3, 2 ** min(
        floor(Fraction(Km - 1) * Fraction(200, 317) ** j), 400))
        for j in range(h))
    rem = m_loc - h
    first = Fraction(97 * rem + 73, 54 * X0) if rem else Fraction(0)
    return (first + negl) / (3 * K_lower * ln2_lo)

def repaired_chain(X0: int, label: str):
    print("\n=== Part II: repaired bootstrap, %s ===" % label)
    K = K_OPEN
    while True:
        # choose h minimising our exact error bound (all h tried)
        h, E = min(((h, repaired_E(K, h, X0)) for h in range(1, M + 1)),
                   key=lambda t: t[1])
        r, s = certify_denominator(E)
        print("K>=%-22d h=%2d E<=%.4e  ->  K>=%d" % (K, h, float(E), s))
        if s <= K:
            # Stall certificate: E is the minimum over h, and
            # E > r/s - delta, so (delta, delta+E_h) contains r/s
            # for every h; no Farey step from our bound passes s.
            assert s == K
            assert E > Fraction(r, s) - d_lo
            print("STALL certified: min_h E = %.4e > r/s-delta ~ %.4e; "
                  "K>=%d stands, upper bound %.6e not crossed."
                  % (float(E), float(Fraction(r, s) - d_lo), K,
                     float(upper91)))
            assert K < upper91
            return K
        K = s

K_old = repaired_chain(X0_OLD, "X0 = 704*2^60")
K_71 = repaired_chain(2 ** 71, "X0 = 2^71")
assert K_old == 77692117359936589403
assert K_71 == 205632218873398596256

# Same repaired chain for every m_loc <= 90 at X0 = 2^71: all excluded.
# m_loc <= 49 already by opening vs upper bound (upper_m increasing).
def upper_bound(m_loc: int) -> Fraction:
    return Fraction(14784, 10000) * m_loc * d_hi ** m_loc

assert upper_bound(49) < K_OPEN
for m_loc in range(50, 91):
    K = K_OPEN
    while True:
        h, E = min(((h, repaired_E(K, h, 2 ** 71, m_loc))
                    for h in range(1, m_loc + 1)), key=lambda t: t[1])
        r, s = certify_denominator(E)
        if s > upper_bound(m_loc):
            break
        assert s > K, (m_loc, K, s)
        K = s
print("\nRepaired chain at X0=2^71 excludes every m_loc <= 90 "
      "(m_loc<=49 by opening vs upper bound alone).")
print("=> m_loc >= 91 modulo cited inputs; m_loc = 91 remains in "
      "[%d, %.6e)." % (K_71, float(upper91)))

# --------------------------------- unconditional bound unchanged (c = 3/4)
# Semiconvergent s = 114208327604/72057431991 (extra4); Thm 27 error
# 1/(4 ln2 * 2^71) still exceeds s - delta, so s is not excluded and
# the unconditional Farey bound K >= 72,057,431,991 is unchanged.
s_frac = Fraction(114208327604, 72057431991)
err27_lo = Fraction(1, 4 * 2 ** 71) / ln2_hi
assert err27_lo > s_frac - d_lo
print("\nThm 27 (c=3/4) error at 2^71 ~ %.4e > s-delta ~ %.4e: "
      "unconditional K >= 72057431991 unchanged."
      % (float(err27_lo), float(s_frac - d_lo)))
print("\nALL EXACT CHECKS PASSED")
