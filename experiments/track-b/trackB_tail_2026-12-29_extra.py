#!/usr/bin/env python3
"""
Track B extra, 2026-12-29: tail of the n-stage (run + terminating step)
density model.

One stage of an odd start x:  t = L(x) = v2(x+1)-1,  s = a_t-1 >= 1,
y = value after the run and terminating step.  In 2-adic density
(t, s) are independent with P(t) = 2^-(t+1), P(s) = 2^-s
(reports/track-b/trackB_2026-12-29_am.md).  Put

    U = t+1  (accelerated steps in the stage),   xi = s - beta*U,
    beta = log2(3/2),

so the stage multiplier ignoring the +C term is 3^U / 2^(U+s) = 2^-xi.
After n stages, with M = sum U_i, D = sum s_i, A = M + D,

    P_n := Prob(S_n < 0),   S_n = sum xi_i = A - M*log2(3),

is the density-model probability of not being below the start
(2^A < 3^M).  The companion note proves this equals the natural
density among odd starts of {y_n >= x} (the +C term contributes
density zero for fixed n).

Computations:
  1. Cramer constants: f(k) = E[2^(-k xi)] in closed form, its
     minimiser k0 in (0,1), rho = f(k0), tilted variance, and the
     Bahadur-Rao prefactor C with P_n ~ C rho^n / sqrt(n).
     Note f(0) = f(1) = 1: k=1 is the Lundberg/martingale root
     E[multiplier] = 1, NOT the endpoint decay rate; rho = min f is.
  2. Exact P_n for n = 1..100.  M and D are independent sums of n
     i.i.d. Geometric(1/2) variables on {1,2,...} (negative binomial),
     so P_n = sum_m P(M=m) P(D <= dmax(m)) with dmax the largest d
     with 2^(m+d) < 3^m (exact integer comparison), P(D<=d) via the
     binomial identity P(D<=d) = P(Bin(d,1/2) >= n).  Truncation tail
     P(M > m_max) is computed and asserted negligible.
  3. Empirical: (a) all odd starts <= 10^7, n <= 20 (actual dynamics,
     numpy); (b) 500,000 random odd 256-bit starts, n <= 50 (actual
     dynamics, exact big integers).  (a) is expected to undercount
     for larger n: a bounded range cannot represent the residue
     classes mod 2^(A+1) with A ~ 4.15 n that dominate P_n.
"""
import math
import random
import time
from fractions import Fraction
from math import comb

import mpmath as mp
import numpy as np
from scipy.special import bdtr

mp.mp.dps = 50
LN2 = mp.log(2)
BETA = mp.log(mp.mpf(3) / 2) / LN2          # log2(3/2)


# ----------------------------------------------------------------------
# 1. Cramer function f(k) = E[2^(-k xi)], xi = s - beta U,
#    U, s i.i.d. Geometric(1/2) on {1,2,...}, independent.
#    E[2^(-k s)]        = 1 / (2^(k+1) - 1)
#    E[(3/2)^(k U)]     = (3/2)^k / (2 - (3/2)^k),   k < log_{3/2}(2)
# ----------------------------------------------------------------------
def f(k):
    return (mp.mpf(1) / (mp.mpf(2) ** (k + 1) - 1)
            * (mp.mpf(3) / 2) ** k / (2 - (mp.mpf(3) / 2) ** k))


def logf_deriv(k):
    r = (mp.mpf(3) / 2) ** k
    return (-(LN2 * 2 ** (k + 1)) / (2 ** (k + 1) - 1)
            + mp.log(mp.mpf(3) / 2)
            + mp.log(mp.mpf(3) / 2) * r / (2 - r))


print("=== Cramer constants (50-digit mpmath) ===")
print(f"beta = log2(3/2)        = {mp.nstr(BETA, 20)}")
print(f"E[xi] = 2 - 2 beta      = {mp.nstr(2 - 2 * BETA, 20)}")
print(f"Var(xi) = 2 + 2 beta^2  = {mp.nstr(2 + 2 * BETA**2, 20)}")
print(f"f(0) = {mp.nstr(f(0), 20)}   f(1) = {mp.nstr(f(1), 20)}"
      "   (E[multiplier] = 1 exactly: 1/(4-1) * (3/2)/(1/2) = 1)")
print(f"(log f)'(0) = 2 log(3/4) = {mp.nstr(logf_deriv(0), 20)}"
      f"   check {mp.nstr(2 * mp.log(mp.mpf(3) / 4), 20)}")
print(f"(log f)'(1) = {mp.nstr(logf_deriv(1), 20)}  (>0, so min is in (0,1))")
assert abs(f(1) - 1) < mp.mpf(10) ** -40
assert logf_deriv(0) < 0 < logf_deriv(1)

# Bisection for the unique minimiser k0 (log f is convex: it is a
# log-mgf; derivative strictly increasing since Var_tilted(xi) > 0).
lo, hi = mp.mpf(0), mp.mpf(1)
for _ in range(200):
    mid = (lo + hi) / 2
    if logf_deriv(mid) < 0:
        lo = mid
    else:
        hi = mid
k0 = (lo + hi) / 2
rho = f(k0)
print(f"k0 (minimiser)          = {mp.nstr(k0, 20)}")
print(f"rho = f(k0)             = {mp.nstr(rho, 20)}")
print(f"log rho                 = {mp.nstr(mp.log(rho), 20)}")
print(f"k_max = log_{{3/2}}(2)    = {mp.nstr(mp.log(2) / mp.log(mp.mpf(3) / 2), 20)}"
      "  (f -> infinity at k_max)")

# Tilted law Q: weight 2^(-k0 xi) / rho.  U, s stay independent
# geometric (support >= 1) with ratios r_U = (3/2)^k0 / 2,
# r_s = 2^-(k0+1).  Mean of xi under Q is 0 by construction of k0.
r_U = (mp.mpf(3) / 2) ** k0 / 2
r_s = 2 ** (-(k0 + 1))
mean_U_Q = 1 / (1 - r_U)
mean_s_Q = 1 / (1 - r_s)
var_U_Q = r_U / (1 - r_U) ** 2
var_s_Q = r_s / (1 - r_s) ** 2
var_star = var_s_Q + BETA**2 * var_U_Q
print(f"tilted E_Q[U] = {mp.nstr(mean_U_Q, 15)}  (untilted 2)")
print(f"tilted E_Q[s] = {mp.nstr(mean_s_Q, 15)}  (untilted 2)")
print(f"tilted E_Q[xi] = {mp.nstr(mean_s_Q - BETA * mean_U_Q, 5)}  (~0)")
print(f"tilted Var_Q(xi) = sigma_*^2 = {mp.nstr(var_star, 20)}")
assert abs(mean_s_Q - BETA * mean_U_Q) < mp.mpf(10) ** -35
C_BR = 1 / (k0 * LN2 * mp.sqrt(2 * mp.pi * var_star))
print(f"Bahadur-Rao prefactor C = 1/(k0 ln2 sqrt(2 pi sigma_*^2))"
      f" = {mp.nstr(C_BR, 20)}")

rho_f, C_f = float(rho), float(C_BR)
beta_f = float(BETA)


# ----------------------------------------------------------------------
# 2. Exact P_n via independent negative binomials M, D.
#    P(M=m) = C(m-1,n-1) 2^-m (m>=n); same for D; independent.
#    P_n = Prob(D < beta M) = Prob(2^(M+D) < 3^M).
# ----------------------------------------------------------------------
def dmax_exact(m):
    """Largest d with 2^(m+d) < 3^m, by float guess + exact correction."""
    d = int(math.floor(beta_f * m))
    while (1 << (m + d + 1)) < 3 ** m:
        d += 1
    while (1 << (m + d)) >= 3 ** m:
        d -= 1
    return d


def P_n_exact(n):
    """Return (P_n, truncation tail bound P(M > m_max))."""
    m_max = max(400, 16 * n)
    tail = float(bdtr(n - 1, m_max, 0.5))   # P(Bin(m_max,1/2) <= n-1)
    total = 0.0
    pm = 2.0 ** -n                            # P(M=n)
    for m in range(n, m_max + 1):
        if m > n:
            pm *= (m - 1) / (m - n) * 0.5     # NB recurrence
        d = dmax_exact(m)
        if d >= n:
            # P(D<=d) = P(Bin(d,1/2) >= n) = 1 - bdtr(n-1, d, 1/2)
            total += pm * float(1.0 - bdtr(n - 1, d, 0.5))
    return total, tail


# Cross-check: exact rational double sum for n <= 3 (m, d <= 300;
# omitted mass < 2^-250), and the journal's n=1..10 values.
for n in (1, 2, 3):
    tot = Fraction(0)
    for m in range(n, 301):
        pm = Fraction(comb(m - 1, n - 1), 2 ** m)
        for d in range(n, 301):
            if (1 << (m + d)) < 3 ** m:
                tot += pm * Fraction(comb(d - 1, n - 1), 2 ** d)
    p, tail = P_n_exact(n)
    assert abs(float(tot) - p) < 1e-13, (n, float(tot), p)
print("\nrational double-sum cross-check passed for n=1,2,3")

journal = [0.2863, 0.1979, 0.1676, 0.1400, 0.1131,
           0.0920, 0.0741, 0.0615, 0.0517, 0.0430]
P = {}
print("\n=== Exact P_n (density model), n=1..100 ===")
print("  n        P_n            P_{n}/P_{n-1}  P_n/(C rho^n/sqrt(n))"
      "   log(P_n)/n   rho^n (Chernoff bd)")
prev = None
for n in range(1, 101):
    p, tail = P_n_exact(n)
    assert tail < 1e-14 * p, (n, tail, p)   # truncation negligible
    P[n] = p
    if n <= 10:
        assert abs(p - journal[n - 1]) < 5e-5, (n, p)
    if n <= 10 or n in (12, 15, 20, 25, 30, 35, 40, 45, 50, 60, 70, 80, 90, 100):
        ratio = p / prev if prev else float('nan')
        br = p / (C_f * rho_f ** n / math.sqrt(n))
        print(f"{n:4d}  {p:.10e}   {ratio:.6f}        {br:.6f}"
              f"          {math.log(p) / n:.6f}   {rho_f ** n:.6e}")
        assert p <= rho_f ** n * (1 + 1e-12)   # Chernoff bound
    prev = p
print("journal n=1..10 values reproduced; P_n <= rho^n verified n<=100")
print(f"P_100 = {P[100]:.6e};  effective per-stage factor P_100^(1/100)"
      f" = {P[100] ** 0.01:.6f} (rho = {rho_f:.6f})")

# ----------------------------------------------------------------------
# 3a. Empirical: all odd starts <= 10^7, actual dynamics, n <= 20.
#     Accelerated steps vectorised with numpy; a stage ends at the
#     first step with a = v2(3y+1) >= 2.  Overflow of uint64 checked.
# ----------------------------------------------------------------------
DEB = 0x03F566ED27179461
MASK64 = (1 << 64) - 1
_tz_table = np.zeros(64, dtype=np.int64)
for _i in range(64):
    _tz_table[(((1 << _i) * DEB) & MASK64) >> 58] = _i


def tz64(w):
    low = w & (~w + np.uint64(1))
    return _tz_table[((low * np.uint64(DEB)) >> np.uint64(58)).astype(np.int64)]


for _i in range(63):
    assert tz64(np.array([np.uint64(3) << np.uint64(_i)], dtype=np.uint64))[0] == _i


def empirical_range(hi, nmax, chunk=1_000_000):
    counts = np.zeros(nmax + 1, dtype=np.int64)
    total = 0
    overflow = 0
    for base in range(1, hi + 1, 2 * chunk):
        x = np.arange(base, min(hi + 1, base + 2 * chunk), 2, dtype=np.uint64)
        y = x.copy()
        for n in range(1, nmax + 1):
            active = np.ones(len(x), dtype=bool)
            while active.any():
                idx = np.flatnonzero(active)
                yy = y[idx]
                overflow += int(np.sum(yy > np.uint64(MASK64 // 3)))
                w = np.uint64(3) * yy + np.uint64(1)
                a = tz64(w)
                y[idx] = w >> a.astype(np.uint64)
                active[idx[a >= 2]] = False
            counts[n] += int(np.sum(y >= x))
        total += len(x)
    return counts, total, overflow


print("\n=== Empirical: odd starts <= 10^7 (actual y_n >= x) ===")
t0 = time.time()
counts, total, overflow = empirical_range(10_000_000, 20)
print(f"({time.time() - t0:.1f}s, total={total:,}, uint64 overflow={overflow})")
assert overflow == 0
assert counts[1] == 1_431_370 and counts[2] == 989_733  # incl. x=1; cf. run2run
print("  n   empirical      model P_n     emp/model")
for n in range(1, 21):
    emp = counts[n] / total
    print(f"{n:4d}  {emp:.8f}   {P[n]:.8f}   {emp / P[n]:.4f}")

# ----------------------------------------------------------------------
# 3b. Empirical: random odd 256-bit starts, actual dynamics, n <= 50.
#     256 bits >> A ~ 4.15 n for n <= 50, so the residue classes
#     dominating P_n are represented; +C is negligible at this size
#     but is included exactly (big-integer stage formula).
# ----------------------------------------------------------------------
print("\n=== Empirical: 500,000 random odd 256-bit starts (seed 20261229) ===")
rng = random.Random(20261229)
N_RAND, NMAX_RAND = 500_000, 50
starts = [rng.getrandbits(256) | (1 << 255) | 1 for _ in range(N_RAND)]
POW3 = [3 ** i for i in range(1024)]
rcounts = [0] * (NMAX_RAND + 1)
t0 = time.time()
for x in starts:
    y = x
    for n in range(1, NMAX_RAND + 1):
        yp1 = y + 1
        t = (yp1 & -yp1).bit_length() - 2        # t = v2(y+1)-1
        u = yp1 >> (t + 1)
        w = POW3[t + 1] * u - 1
        s = (w & -w).bit_length() - 1            # s = v2(3^(t+1) u - 1)
        y = w >> s
        if y >= x:
            rcounts[n] += 1
print(f"({time.time() - t0:.1f}s)")
print("  n   count   empirical      model P_n     emp/model    z")
for n in (1, 2, 3, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50):
    emp = rcounts[n] / N_RAND
    exp_ct = N_RAND * P[n]
    z = (rcounts[n] - exp_ct) / math.sqrt(exp_ct * (1 - P[n]))
    print(f"{n:4d}  {rcounts[n]:6d}  {emp:.8f}   {P[n]:.8f}"
          f"   {emp / P[n]:.4f}    {z:+.2f}")
print("\nAll assertions passed.")
