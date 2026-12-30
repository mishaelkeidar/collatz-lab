"""Track A, 29 Dec 2026 morning: rigorous (exact rational) verification of
the inequalities behind the conditional cycle bound m >= 72,057,431,991,
plus a sharpening of the epsilon constant by a pairing argument.

No floating point is used in any decision.  ln 2 and ln 3 are enclosed in
exact rational intervals via

    ln((1+y)/(1-y)) = 2 * sum_{k>=0} y^(2k+1)/(2k+1),   0 < y < 1,

with y = 1/3 (giving ln 2) and y = 1/2 (giving ln 3).  The tail after
N terms (k = 0..N-1 kept) satisfies

    0 < R_N = 2 * sum_{k>=N} y^(2k+1)/(2k+1)
            < 2 * y^(2N+1)/(2N+1) * 1/(1-y^2),

because each omitted denominator is >= 2N+1 and the powers form a
geometric series with ratio y^2.  All arithmetic is fractions.Fraction.
Decimal renderings at the end are for display only (mpmath, 40 digits,
applied to the exact fractions); they decide nothing.
"""
from fractions import Fraction
from math import gcd

# ---------------------------------------------------------------- ln bounds
def ln_interval(y: Fraction, N: int):
    """Exact rational enclosure of ln((1+y)/(1-y)) using N series terms."""
    partial = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1)
                  for k in range(N))
    tail_upper = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail_upper   # tail > 0, so partial is a lower bound

ln2_lo, ln2_hi = ln_interval(Fraction(1, 3), 40)   # (1+1/3)/(1-1/3) = 2
ln3_lo, ln3_hi = ln_interval(Fraction(1, 2), 70)   # (1+1/2)/(1-1/2) = 3

# alpha = log2(3) = ln3/ln2 ; eps = 1/(3 ln2 2^71)
alpha_lo = ln3_lo / ln2_hi
alpha_hi = ln3_hi / ln2_lo
eps_lo = Fraction(1, 3 * 2**71) / ln2_hi
eps_hi = Fraction(1, 3 * 2**71) / ln2_lo

# ------------------------------------------------------------- the fractions
p21, q21 = 10439860591, 6586818670
p22, q22 = 103768467013, 65470613321
ps, qs = p21 + p22, q21 + q22
assert (ps, qs) == (114208327604, 72057431991)
f21, f22, s = Fraction(p21, q21), Fraction(p22, q22), Fraction(ps, qs)

print("=== exact integer checks ===")
print("gcd(p21,q21) =", gcd(p21, q21), " gcd(p22,q22) =", gcd(p22, q22),
      " gcd(ps,qs) =", gcd(ps, qs))
print("p21*q22 - p22*q21 =", p21 * q22 - p22 * q21)
print("ps*q22  - p22*qs  =", ps * q22 - p22 * qs)
print("p21*qs  - ps*q21  =", p21 * qs - ps * q21)
print("q22+qs =", q22 + qs, " qs+q21 =", qs + q21)

print("\n=== interval widths (exact fractions, shown as floats) ===")
print("ln2 width  =", float(ln2_hi - ln2_lo))
print("ln3 width  =", float(ln3_hi - ln3_lo))
print("alpha width=", float(alpha_hi - alpha_lo))
print("eps width  =", float(eps_hi - eps_lo))

print("\n=== the four required inequalities (exact rational decisions) ===")
checks = [
    ("p22/q22 < alpha",        f22 < alpha_lo,      alpha_lo - f22),
    ("alpha < s",              alpha_hi < s,        s - alpha_hi),
    ("s < alpha + eps",        s < alpha_lo + eps_lo, alpha_lo + eps_lo - s),
    ("alpha + eps < p21/q21",  alpha_hi + eps_hi < f21, f21 - alpha_hi - eps_hi),
]
for name, ok, margin in checks:
    print(f"{name:24s} {'TRUE ' if ok else 'FALSE'}  margin > {float(margin):.6e}"
          f"   (exact margin numerator sign: {margin.numerator > 0})")
    assert ok

# ------------------------------------------------- sharpening epsilon: pairs
# For a cycle x_1..x_m (cyclic), X = x_min, S = sum 1/x_i.
# Pair (x_i, x_{i+1}): if a_i = 1 then x_{i+1} = (3x_i+1)/2 > 3X/2;
# if a_i >= 2 then x_{i+1} <= (3x_i+1)/4 and x_{i+1} >= X give
# x_i >= (4X-1)/3.  Hence every pair sum <= 1/X + 3/(4X-1), and pairs
# with a_i = 1 have sum < 5/(3X).  Also n1 := #{a_i = 1} satisfies
# A >= 2m - n1 and A/m < alpha + eps, so n1/m > 2 - alpha - eps.
# With X > 2^71 the correction 3/(4X-1) - 3/(4X) is < 3/(4*2^71*(4*2^71-1)).
# Result: S/m <= c/X with c as below, so A/m - alpha < c * eps
# (using X > 2^71 and ln(1+t) < t).  All bounds below are exact rationals.
X = 2**71  # lower bound for x_min is X (in fact x_min > X); using X only
           # makes the correction term larger, i.e. the bound weaker/safer.
pair_hi = 1 + Fraction(3 * X, 4 * X - 1)      # pair sum * X, a_i >= 2 case:
                                              # X*(1/X + 3/(4X-1)) ~ 7/4
pair_lo_case = Fraction(5, 3)                  # pair sum * X, a_i = 1 case (strict)
frac1_lo = 2 - alpha_hi - eps_hi               # lower bound on n1/m
# coefficient c: 2S/m <= [frac1 * 5/3 + (1-frac1) * pair_hi] / X
c_bound = (frac1_lo * pair_lo_case + (1 - frac1_lo) * pair_hi) / 2
c_simple = pair_hi / 2                          # without using n1 (the 7/8 bound)

print("\n=== sharpened epsilon constant (pairing argument) ===")
print("c (pairs only, ~7/8)      =", float(c_simple))
print("c (pairs + n1 proportion) =", float(c_bound))
print("eps            ~", float(eps_hi))
print("c*eps          ~", float(c_bound * eps_hi))
# Is s still below alpha + c*eps?  (If yes, s is not excluded and the
# bound on m does not improve.)  Exact check with lower bounds:
still = s < alpha_lo + c_bound * eps_lo
print("s < alpha + c*eps (exact)?", still,
      " margin >", float(alpha_lo + c_bound * eps_lo - s))
# What factor would be needed to exclude s?  c* = (s - alpha)/eps.
c_star_lo = (s - alpha_hi) / eps_hi
c_star_hi = (s - alpha_lo) / eps_lo
print("needed factor c* = (s-alpha)/eps in "
      f"({float(c_star_lo):.6f}, {float(c_star_hi):.6f})")

# ln(1+t) sharpening: ln(1+t) <= t - t^2/2 + t^3/3 for t >= 0
# (integrate 1/(1+u) <= 1-u+u^2).  t = 1/(3x_i) < 1/(3*2^71), so the
# relative gain over ln(1+t) < t is < t/2 < 1/(6*2^71).
print("\nln(1+t) sharpening: relative gain < 1/(6*2^71) =",
      float(Fraction(1, 6 * 2**71)),
      " absolute gain in eps <", float(eps_hi / (6 * 2**71)))

# ------------------------------------------- display-only decimal values
from mpmath import mp, mpf
mp.dps = 40
def dec(fr): return mp.nstr(mpf(fr.numerator) / mpf(fr.denominator), 25)
print("\n=== decimal display (from exact fractions; decides nothing) ===")
print("alpha in [", dec(alpha_lo), ",", dec(alpha_hi), "]")
print("eps   in [", dec(eps_lo), ",", dec(eps_hi), "]")
print("s - alpha ~", mp.nstr(mpf(ps) / qs - mpf(alpha_lo.numerator) / alpha_lo.denominator, 6))
print("alpha - p22/q22 ~", mp.nstr(mpf(alpha_lo.numerator) / alpha_lo.denominator - mpf(p22) / q22, 6))
print("p21/q21 - alpha ~", mp.nstr(mpf(p21) / q21 - mpf(alpha_hi.numerator) / alpha_hi.denominator, 6))
print("\nALL EXACT CHECKS PASSED")

# ---------------- independent cross-check: mpmath interval arithmetic ----
# (Cross-check only; the exact-rational enclosure above is the proof.)
from mpmath import iv
iv.dps = 50
alpha_iv = iv.log(3) / iv.log(2)
eps_iv = 1 / (3 * iv.log(2) * iv.mpf(2) ** 71)
def iv_frac(fr):
    return iv.mpf([fr.numerator, fr.numerator]) / iv.mpf([fr.denominator,
                                                          fr.denominator])
print("\n=== mpmath iv cross-check (50 digits) ===")
print("alpha_iv =", alpha_iv)
print("eps_iv   =", eps_iv)
print("p22/q22 < alpha_iv.a :", bool(iv_frac(f22).b < alpha_iv.a))
print("alpha_iv.b < s       :", bool(alpha_iv.b < iv_frac(s).a))
print("s < (alpha+eps).a    :", bool(iv_frac(s).b < (alpha_iv + eps_iv).a))
print("(alpha+eps).b < p21/q21:", bool((alpha_iv + eps_iv).b < iv_frac(f21).a))

# ------------- exploration (NOT a proof): how small could c get? --------
# Idealised dynamics r_{i+1} = r_i * 3/2^{a_i}, r_i >= 1 after scaling
# min r_i = 1.  For periodic a-patterns with A = round(m*alpha) (so the
# product 3^m/2^A is near 1, as a cycle requires), maximise the average
# reciprocal (min r) * mean(1/r_i).  This estimates the floor for any
# bound of the form S/m <= c/x_min proved from local dynamics alone.
import itertools, math
def pattern_ratio(pat):
    r, rs = 1.0, []
    for a in pat:
        rs.append(r); r *= 3.0 / 2 ** a
    return min(rs) * sum(1.0 / x for x in rs) / len(rs)
print("\n=== pattern exploration (floating point, heuristic only) ===")
print("pattern [1,2,1,2,2] ratio =", pattern_ratio([1, 2, 1, 2, 2]),
      " exact limit 319/405 =", 319 / 405)
for m in range(3, 19):
    A_target = round(m * math.log2(3))
    best = (0.0, None)
    for pat in itertools.product((1, 2), repeat=m):
        if sum(pat) != A_target:
            continue
        v = pattern_ratio(pat)
        if v > best[0]:
            best = (v, pat)
    print(f"m={m:2d} A={A_target:2d} best ratio {best[0]:.6f} pattern {best[1]}")
best3 = (0.0, None)
for m in range(3, 13):
    A_target = round(m * math.log2(3))
    for pat in itertools.product((1, 2, 3), repeat=m):
        if sum(pat) != A_target:
            continue
        v = pattern_ratio(pat)
        if v > best3[0]:
            best3 = (v, pat)
print("best a in {1,2,3}, m<=12, A=round(m*alpha): ratio", best3[0],
      "pattern", best3[1])
