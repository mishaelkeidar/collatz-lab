#!/usr/bin/env python3
"""Numeric feasibility checks for connecting PaperInputs93 to Composition93.

Exact rational arithmetic where it matters; floats only for orientation
(bootstrap level margins at m=92 vs m=91).  No claim is proved by floats:
the Lean module PaperComposition93.lean carries the formal statements.
"""
import math
from fractions import Fraction as F

PLATEAU = 205632218873398596256

# 1. E-margin: S <= c / 2^71 and K >= plateau give
#    E = S / (3 K ln 2) <= c / (2^71 * 3 * plateau * 69/100).
#    Largest c with E <= 1/10^41:
c_max = F(3 * PLATEAU * 69, 100) * F(2**71, 10**41)
print(f"max S coefficient c (S <= c/2^71) for E <= 1e-41: {float(c_max):.6f}")
assert c_max > 10  # plenty of slack over the paper's 3.1875

# 2. Counting thresholds at m=92: e * countingG(317/200, 92, r) <= plateau.
D = F(317, 200)

def geom(n):
    return sum(D**j for j in range(n))

def counting_g(m, r):
    return geom(m - r + 1) + (r - 1)

print("m=92 counting thresholds (r, max e):")
thresholds = {}
for r in range(1, 8):
    e_max = PLATEAU / counting_g(92, r)
    thresholds[r] = e_max
    print(f"  r={r}: e_max={float(e_max):.4f}")
# r=2..6 thresholds used for the S bound (r=1 superseded by hmin > 2^71):
for r, e in [(2, 75), (3, 119), (4, 189), (5, 300), (6, 476)]:
    assert e * counting_g(92, r) <= PLATEAU, (r, e)
    print(f"  exact check: {e} * countingG(317/200,92,{r}) <= plateau  OK")

# Layer cake: smallest block T < 3/2^71 (hmin), then at most r-1 blocks
# below 2^e_r, so S <= 3/2^71 + a75 + a119 + a189 + a300 + 87*a476
# with a_e = 3/(2^e - 1).  Coefficient of 1/2^71:
def a(e):
    return F(3, 2**e - 1)

s_coeff = 3 + (a(75) + a(119) + a(189) + a(300) + 87 * a(476)) * 2**71
print(f"S coefficient bound: {float(s_coeff):.9f}  (paper: 3.1875, max allowed ~10.05)")
assert s_coeff < F(319, 100)
assert s_coeff < c_max

# 3. Bootstrap levels of plateauK0_le_of_opening (m=91 certificates)
#    re-evaluated at m=92: E0 bound and Farey gap ratio (floats, orientation).
levels = [
    # h, E0, Klo, pR, qR
    (41, 75, 700000000000, 8348503535763010, 5267319278509397),
    (60, 98, 5750934602875680, 206745572560704147, 130441933147714940),
    (69, 108, 397560349370386783, 630118245525664765, 397560349370386783),
    (75, 79, 4640282259296926456, 7354673373747273033, 4640282259296926456),
    (79, 74, 27444133206411171953, 43497921996957973433, 27444133206411171953),
    (81, 83, 77692117359936589403, 123139092617126647266, 77692117359936589403),
]
# Farey gaps pR/qR - delta are far below float resolution; use the exact
# rational gap to the delta upper bound p/q (p/q - delta ~ 6e-43, negligible
# at these scales except possibly the last level, where it only helps).
P_Q = F(325919355854421968365, 205632218873398596256)
for m in (91, 92):
    print(f"bootstrap levels at m={m}:")
    for h, e0, klo, pr, qr in levels:
        e0_bound = (200 / 317) ** (h - 1) * (klo / m)
        s_bound = ((97 * (m - h) + 73) / 54) / 2.0**71 + 3.0 / 2.0 ** (e0 - 1)
        err = s_bound / (3 * klo * 0.69)
        gap = float(F(pr, qr) - P_Q)
        print(
            f"  h={h}: E0+1={e0 + 1} <= {e0_bound:.2f} ? {e0 + 1 <= e0_bound}"
            f"   err/gap={err / gap:.4f}"
        )

# At m=92 the E0 bound fails by <1 at every level with the m=91 E0;
# lowering E0 by 1 doubles the negligible term 3/2^(E0-1), which is a
# tiny fraction of Sbound (segment term dominates), so err/gap stays < 1.
print("bootstrap levels at m=92 with E0 lowered by 1:")
for h, e0, klo, pr, qr in levels:
    e = e0 - 1
    e0_bound = (200 / 317) ** (h - 1) * (klo / 92)
    s_bound = ((97 * (92 - h) + 73) / 54) / 2.0**71 + 3.0 / 2.0 ** (e - 1)
    err = s_bound / (3 * klo * 0.69)
    gap = float(F(pr, qr) - P_Q)
    print(
        f"  h={h}: E0+1={e + 1} <= {e0_bound:.2f} ? {e + 1 <= e0_bound}"
        f"   err/gap={err / gap:.4f}"
    )
    assert e + 1 <= e0_bound
    assert err / gap < 0.95

print("ALL CHECKS PASSED")
