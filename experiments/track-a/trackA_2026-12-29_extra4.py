"""Track A extra4, 29 Dec 2026: Hercher block mechanism numeric checks.

Exact rational part: constants 35/18, 97/54, X0 comparisons, the
threshold err < s - alpha (s = semiconvergent 114208327604/72057431991),
Theorem 27's 3/4 constant at X0 = 2^71 vs 2836*2^60, Farey determinants,
K0 = 137528045312, total period 355504839929, Simons-de Weger upper
bound at m_loc = 91.  ln2/ln3 enclosed by exact rational series as in
experiments/track-a/trackA_rigorous_2026-12-29_am.py.  No floating point decides anything
in Part I.

Part II is a NUMERIC (mpmath, 80 digits, NOT exact) reproduction of
Hercher's bootstrap iteration in Theorem 23 (m_loc = 91,
X0 = 704*2^60, starting K > 7e11 cited from Simons-de Weger), using
Theorem 21's error formula and Lemma 22's continued-fraction
denominator.  It checks that the published rounded sequence is
reproduced; it is not a rigorous proof (that would need interval
arithmetic for alpha, delta^m2, 2^v, and the CF of alpha+err).
"""
from fractions import Fraction
from math import gcd

# ---------------------------------------------------------- ln enclosures
def ln_interval(y: Fraction, N: int):
    partial = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1)
                  for k in range(N))
    tail_upper = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail_upper

ln2_lo, ln2_hi = ln_interval(Fraction(1, 3), 40)
ln3_lo, ln3_hi = ln_interval(Fraction(1, 2), 70)
alpha_lo = ln3_lo / ln2_hi
alpha_hi = ln3_hi / ln2_lo

print("=== Part I: exact rational checks ===")

# --- block constants: T(n_i) < (3 - 3*(2/3)^k)/n_i, pair bound etc.
assert (3 + 3 * Fraction(2, 3) ** 3) / 2 == Fraction(35, 18)   # Lemma 11
assert (3 + 3 * Fraction(2, 3) ** 4) / 2 == Fraction(97, 54)   # Cor. 13
assert Fraction(5, 3) < Fraction(97, 54)        # k_i <= 2 case: 1+2/3
assert Fraction(3, 2) < Fraction(97, 54)        # ell_i >= 2 case: 3/(2 X0)
assert Fraction(57, 32) < Fraction(97, 54)      # k_i=3, ell_{i+1}>=2 case
assert Fraction(28, 9) < 2 * Fraction(97, 54)   # k_i=3, k_{i+1}<=2 pair
assert Fraction(1073, 243) < 3 * Fraction(97, 54)  # k_i=3,k_{i+1}>=3 triple
assert Fraction(19, 9) < 3 * Fraction(3, 4)     # weighted Lemma 26, k_i=3
print("constants 35/18, 97/54 and case inequalities: OK")
print("97/54 =", float(Fraction(97, 54)), " (97/54)/3 =", float(Fraction(97, 162)))

# --- X0 comparisons (integers)
assert 1536 * 2**60 == 3 * 2**69 < 2**71 < 2836 * 2**60 < 3781 * 2**60
print("1536*2^60 = 3*2^69 < 2^71 < 2836*2^60 < 3781*2^60: OK")
print("2^71 / (3*2^69) =", Fraction(2**71, 3 * 2**69))

# --- the semiconvergent s and the threshold err < s - alpha
p21, q21 = 10439860591, 6586818670
p22, q22 = 103768467013, 65470613321
ps, qs = p21 + p22, q21 + q22
s = Fraction(ps, qs)
assert (ps, qs) == (114208327604, 72057431991)
assert ps * q22 - p22 * qs == 1 and gcd(ps, qs) == 1
thr = Fraction(11032, 10**26)          # 1.1032e-22, Hercher Remark 28
assert alpha_hi < s - thr              # thr < s - alpha, exact
print("1.1032e-22 < s - alpha: OK,  s-alpha ~", float(s - alpha_lo))

# --- our eps and c* ; Theorem 27 (weighted, c = 3/4) at X0 = 2^71
eps_lo = Fraction(1, 3 * 2**71) / ln2_hi
eps_hi = Fraction(1, 3 * 2**71) / ln2_lo
cstar_lo = (s - alpha_hi) / eps_hi
cstar_hi = (s - alpha_lo) / eps_lo
print("c* = (s-alpha)/eps in (%.6f, %.6f)" % (float(cstar_lo), float(cstar_hi)))
assert cstar_hi < Fraction(3, 4)       # 3/4 does NOT exclude s at 2^71
err27_lo = Fraction(1, 4 * 2**71) / ln2_hi     # 1/(4 ln2 X0), X0=2^71
assert err27_lo > s - alpha_lo         # err27 > s - alpha (exact)
print("Thm27 err at X0=2^71 ~ %.6e > s-alpha: s not excluded" % float(err27_lo))
# ... but at X0 = 2836*2^60 it does beat the threshold:
err27_hi_big = Fraction(1, 4 * 2836 * 2**60) / ln2_lo
assert err27_hi_big < thr
print("Thm27 err at X0=2836*2^60 ~ %.6e < 1.1032e-22: OK" % float(err27_hi_big))
# effective weighted constant Cor. 29's computer proof must achieve
# at X0 = 3*2^69 to get err < 1.1032e-22:  c < thr * 3 ln2 X0
c_eff_hi = thr * 3 * ln2_hi * 3 * 2**69
print("Cor.29 effective c at X0=3*2^69 must be < %.6f" % float(c_eff_hi))
assert c_eff_hi < Fraction(41, 100)

# --- Farey conclusion if err < s - alpha: K >= q22 + qs
K0 = q22 + qs
Ptot = p22 + ps
assert K0 == 137528045312 and Ptot == 217976794617
assert K0 + Ptot == 355504839929
# 0 < Ptot - alpha*K0 < 1  =>  A > alpha*K >= alpha*K0 > Ptot - 1
# => A >= Ptot, total original period K + A >= K0 + Ptot.
assert alpha_hi * K0 < Ptot < alpha_lo * K0 + 1
print("K0 =", K0, " Ptot =", Ptot, " K0+Ptot =", K0 + Ptot)
print("0 < Ptot - alpha*K0 < 1: OK, value ~", float(Ptot - alpha_lo * K0))

# --- gain factor of Corollary 17 vs our eps, at m_loc=91, K=7e11
gain_ratio = Fraction(97, 54) * 91 / (7 * 10**11)   # err_Hercher / eps_ours
print("Cor.17 err / our eps at m_loc=91, K=7e11 =", float(gain_ratio),
      " gain x %.3e" % float(1 / gain_ratio))

# --- Simons-de Weger upper bound at m_loc = 91 (cited formula,
#     evaluated exactly with alpha < alpha_hi)
upper91 = Fraction(14784, 10000) * 91 * alpha_hi ** 91
assert upper91 < 22 * 10**19           # < 2.2e20 as Hercher states
print("1.4784*91*delta^91 < 2.2e20: OK, value ~ %.6e" % float(upper91))

print("\nALL EXACT CHECKS PASSED")

# ------------------------------------------------- Part II: numeric only
print("\n=== Part II: numeric bootstrap reproduction (mpmath, NOT exact) ===")
from mpmath import mp, mpf, log
mp.dps = 80
alpha = log(3) / log(2)
ln2 = log(2)

def cf(x, n=80):
    a = []
    for _ in range(n):
        ai = int(mp.floor(x)); a.append(ai); x = 1 / (x - ai)
    return a

def convergent(a):
    pm2, pm1, qm2, qm1 = 0, 1, 1, 0
    for ai in a:
        p, q = ai * pm1 + pm2, ai * qm1 + qm2
        pm2, pm1, qm2, qm1 = pm1, p, qm1, q
    return pm1, qm1

def min_denom(err):
    """Lemma 22: smallest denominator in (alpha, alpha+err)."""
    A, B = cf(alpha), cf(alpha + err)
    k = 0
    while A[k] == B[k]:
        k += 1
    return convergent(A[:k] + [min(A[k], B[k]) + 1])[1]

eps_num = 1 / (3 * ln2 * 2**71)
print("min denom, err=eps (ours):", min_denom(eps_num), " (expect qs)")
print("min denom, err=1.1032e-22 :", min_denom(mpf('1.1032e-22')),
      " (expect K0)")
assert min_denom(eps_num) == qs
assert min_denom(mpf('1.1032e-22')) == K0

m_loc, X0, K = 91, 704 * 2**60, mpf(7 * 10**11)
hercher = [(47, '6.9e-32', '5.2e15'), (67, '5.1e-36', '3.97e17'),
           (77, '4.1e-38', '4.64e18'), (82, '2.3e-39', '2.74e19'),
           (86, '2.3e-40', '7.76e19'), (88, '5.3e-41', '2.05e20'),
           (91, '1.11e-43', '7.94e21')]
for it, (m2_h, err_h, K_h) in enumerate(hercher):
    cand = [m2 for m2 in range(1, m_loc + 1)
            if (alpha**m2 - 1) / (alpha - 1) * (log(mpf(162) / 97 * X0) / ln2)
            <= mpf(m2) / m_loc * K]
    m2 = max(cand)
    v = mpf(m2) / m_loc * K * (alpha - 1) / (alpha**m2 - 1)
    if m2 == m_loc - 1:
        first = mpf(3) / X0
    elif m2 == m_loc:
        first = mpf(0)
    else:
        first = (97 * (m_loc - m2) + 73) / (54 * X0)
    S = first + 3 / (2**v - 1) + 3 * (m2 - 1) / (2**v - 1) ** alpha
    err = S / (K * 3 * ln2)
    Knew = min_denom(err)
    print(f"it{it}: K={mp.nstr(K,4)} m2={m2} (Hercher {m2_h}) "
          f"v={mp.nstr(v,5)} err={mp.nstr(err,3)} (Hercher {err_h}) "
          f"Knew={Knew:.4e} (Hercher {K_h})")
    assert m2 == m2_h
    K = mpf(Knew)
print("final K lower bound %.4e > upper bound %.4e: contradiction for m_loc=91"
      % (float(K), float(upper91)))
assert K > mpf(upper91.numerator) / upper91.denominator
print("NUMERIC REPRODUCTION DONE (not a rigorous proof)")
