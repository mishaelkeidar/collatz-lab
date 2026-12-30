"""Track A extra, 29 Dec 2026: exact-rational recomputation of the
conditional cycle bound for three verification bounds B:

  B1 = 2^71                 (Barina 2025, peer-reviewed)
  B2 = 2075 * 2^60          (Barina project page, fetched 29 Dec 2026)
  B3 = 2^73                 (Goeransson first pass, 8 Dec 2026,
                             second pass still under way on the
                             project page as fetched 29 Dec 2026)

Setup (proved in reports/track-a/trackA_2026-12-29_am.md): a nontrivial cycle with
m odd elements, A = sum of division exponents, alpha = log2(3),
x_min > B (x_min odd, B even) satisfies

    0 < A/m - alpha < c_B / (3 ln2 B),

where c_B < 0.85771 comes from the pairing argument.  Here c_B is
recomputed exactly for each B by the same formula as in
experiments/track-a/trackA_rigorous_2026-12-29_am.py:

    pair_hi   = 1 + 3B/(4B-1)          (a_i >= 2 pair, x_min > B)
    frac1_lo  = 2 - alpha_hi - eps_B_hi   (lower bound on #{a_i=1}/m)
    c_B       = (frac1_lo * 5/3 + (1-frac1_lo) * pair_hi) / 2
    eps_B     = 1/(3 ln2 B)

ln2, ln3, alpha, eps_B are enclosed in exact rational intervals via
the atanh series with geometric tail bound (same as the morning
script).  Every decision below is a comparison of Fractions; floats
are used only to display margins.
"""
from fractions import Fraction
from math import gcd


def ln_interval(y: Fraction, N: int):
    partial = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1)
                  for k in range(N))
    tail_upper = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail_upper


ln2_lo, ln2_hi = ln_interval(Fraction(1, 3), 40)
ln3_lo, ln3_hi = ln_interval(Fraction(1, 2), 70)
alpha_lo = ln3_lo / ln2_hi
alpha_hi = ln3_hi / ln2_lo

# Farey neighbours around alpha (from the morning session, plus the
# next mediant p23 = p22 + ps over q23 = q22 + qs).
p21, q21 = 10439860591, 6586818670
p22, q22 = 103768467013, 65470613321
ps, qs = p21 + p22, q21 + q22            # s = 114208327604/72057431991
p23, q23 = p22 + ps, q22 + qs            # 217976794617/137528045312
assert (ps, qs) == (114208327604, 72057431991)
assert (p23, q23) == (217976794617, 137528045312)
f22, s, f23 = Fraction(p22, q22), Fraction(ps, qs), Fraction(p23, q23)

print("=== exact integer / Farey checks ===")
for name, p, q in [("p21/q21", p21, q21), ("p22/q22", p22, q22),
                   ("s", ps, qs), ("p23/q23", p23, q23)]:
    print(f"gcd({name}) = {gcd(p, q)}")
    assert gcd(p, q) == 1
print("ps*q22 - p22*qs =", ps * q22 - p22 * qs)   # s, p22 Farey neighbours
print("ps*q23 - p23*qs =", ps * q23 - p23 * qs)   # p23 below s, det 1
print("p23*q22 - p22*q23 =", p23 * q22 - p22 * q23)
assert ps * q22 - p22 * qs == 1
assert ps * q23 - p23 * qs == 1
assert q22 + qs == q23 == 137528045312
# position of alpha
assert f22 < alpha_lo, "p22/q22 < alpha"
assert alpha_hi < f23 < s, "alpha < p23/q23 < s"
print(f"p22/q22 < alpha  margin > {float(alpha_lo - f22):.6e}")
print(f"alpha < p23/q23  margin > {float(f23 - alpha_hi):.6e}")
print(f"alpha < s        margin > {float(s - alpha_hi):.6e}")


def analyse(B: int, label: str):
    eps_lo = Fraction(1, 3 * B) / ln2_hi
    eps_hi = Fraction(1, 3 * B) / ln2_lo
    pair_hi = 1 + Fraction(3 * B, 4 * B - 1)
    frac1_lo = 2 - alpha_hi - eps_hi
    c_B = (frac1_lo * Fraction(5, 3) + (1 - frac1_lo) * pair_hi) / 2
    print(f"\n=== {label}: B = {B} ===")
    print(f"B / 2^71 = {float(Fraction(B, 2**71)):.9f}")
    print(f"c_B = {float(c_B):.15f}   (< 0.85771: {c_B < Fraction(85771, 100000)})")
    assert c_B < Fraction(85771, 100000)
    print(f"eps_B        ~ {float(eps_hi):.6e}   (plain constant)")
    print(f"c_B * eps_B  ~ {float(c_B * eps_hi):.6e}   (improved constant)")
    # Is s inside the admissible interval (alpha, alpha + delta)?
    # s excluded  <=>  alpha + delta <= s, certified by
    # alpha_hi + delta_hi < s.  s not excluded by this interval
    # <=> s < alpha + delta, certified by s < alpha_lo + delta_lo.
    for name, d_lo, d_hi in [("plain   ", eps_lo, eps_hi),
                             ("improved", c_B * eps_lo, c_B * eps_hi)]:
        excluded = alpha_hi + d_hi < s
        inside = s < alpha_lo + d_lo
        print(f"  {name}: s excluded? {excluded}   s inside interval? {inside}"
              f"   margin {float(abs(s - alpha_lo - d_lo)):.3e}")
        assert excluded != inside  # exactly one must hold, margins are wide
    # Is p23 inside the improved interval?  (sharpness of next step)
    p23_inside = f23 < alpha_lo + c_B * eps_lo
    print(f"  p23/q23 inside improved interval? {p23_inside}"
          f"   margin {float(alpha_lo + c_B * eps_lo - f23):.3e}")
    return c_B, eps_lo, eps_hi


c1, e1lo, e1hi = analyse(2**71, "Barina 2025 (peer-reviewed)")
c2, e2lo, e2hi = analyse(2075 * 2**60, "Barina project page 29 Dec 2026")
c3, e3lo, e3hi = analyse(2**73, "Goeransson first pass 8 Dec 2026")

# Threshold: with improved constant c <= 0.85771 (valid for all
# B >= 2^71 since c_B decreases as B grows -- checked numerically
# above for the three B; the formula is monotone in B), s is
# excluded as soon as 0.85771/(3 ln2 B) <= s - alpha, i.e.
# B >= 0.85771 / (3 ln2 (s - alpha)).  Exact rational enclosure:
c_fix = Fraction(85771, 100000)
thr_lo = c_fix / (3 * ln2_hi * (s - alpha_lo))   # s-alpha <= s-alpha_lo
thr_hi = c_fix / (3 * ln2_lo * (s - alpha_hi))   # s-alpha >= s-alpha_hi
print("\n=== threshold B for excluding s (improved constant 0.85771) ===")
print(f"B_threshold in ({float(thr_lo):.6e}, {float(thr_hi):.6e})")
print(f"B_threshold / 2^71 in ({float(thr_lo / 2**71):.9f},"
      f" {float(thr_hi / 2**71):.9f})")
# plain constant threshold
thr_lo_p = 1 / (3 * ln2_hi * (s - alpha_lo))
thr_hi_p = 1 / (3 * ln2_lo * (s - alpha_hi))
print("=== threshold B for excluding s (plain constant 1) ===")
print(f"B_threshold / 2^71 in ({float(thr_lo_p / 2**71):.9f},"
      f" {float(thr_hi_p / 2**71):.9f})")
print(f"2075*2^60 / 2^71 = {float(Fraction(2075, 2048)):.9f}"
      f"   2^73 / 2^71 = 4")

# Next step: excluding p23/q23 itself (to go beyond m >= q23 by this
# interval method) needs c/(3 ln2 B) <= p23/q23 - alpha.
for name, cc in [("improved", c_fix), ("plain", Fraction(1))]:
    t_lo = cc / (3 * ln2_hi * (f23 - alpha_lo))
    t_hi = cc / (3 * ln2_lo * (f23 - alpha_hi))
    print(f"threshold B to exclude p23/q23 ({name}):"
          f" B/2^71 in ({float(t_lo / 2**71):.6f}, {float(t_hi / 2**71):.6f})")

print("\nALL EXACT CHECKS PASSED")
