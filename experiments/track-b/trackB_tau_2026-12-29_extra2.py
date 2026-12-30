#!/usr/bin/env python3
"""
Track B extra2 (29 Dec 2026): exact tail of the stage stopping time tau,
and comparison with the uncovered-residue fraction u_k.

Stage model (density model, proved exact for fixed n in previous session):
  one stage: U = t+1 ~ Geometric(1/2) on {1,2,...} accelerated steps,
             s ~ Geometric(1/2) on {1,2,...}, independent,
             xi = s - beta*U,  beta = log2(3/2).
  S_n = xi_1+...+xi_n,  P_n = Prob(S_n < 0),
  tau = first stage k with S_k > 0  (first stage ending below the start;
        S_k = 0 has probability 0 since beta is irrational).
  Prob(tau > n) = Prob(S_1<0, ..., S_n<0).

Prediction derived in reports/track-b/trackB_2026-12-29_extra2.md (tilting at kappa0 +
Vatutin-Wachtel conditioned local limit + Spitzer/Wiener-Hopf identity):
  Prob(tau > n) ~ C_tau * rho^n * n^{-3/2},
  C_tau = C_BR * exp( sum_{n>=1} P_n / (n rho^n) ),
where rho = min_kappa E[2^{-kappa xi}] and C_BR is the Bahadur-Rao
constant for P_n ~ C_BR rho^n / sqrt(n).

This script checks that by exact DP over (M, D) = (total accelerated
steps, total divisions), with killing when D - beta*M >= 0, and also
computes the uncovered-residue fraction u_k exactly via the accelerated
walk W_i = A_i - i*log2(3) (see md file for the equivalence
u_k = (1/2) Prob(T >= ceil(k/log2(3))), T = first i with W_i > 0).

DP transition: adding a stage (U,s) with Prob 2^{-U} 2^{-s} is a separable
geometric convolution.  For F = distribution over (m,d) after k stages,
  H[m][d] = sum_{j<m} F[j][d] 2^{-(m-j)}  satisfies
  H[m] = H[m-1]/2 + F[m-1]/2,
and similarly in d.  scipy.signal.lfilter implements this IIR filter.
All DP entries are nonnegative; there is no cancellation.  The only
approximation is truncation of the m-grid (d-grid is exact given m-grid,
since surviving states have d < beta*m); a grid-doubling check is included.
"""

import math
import numpy as np
from scipy.signal import lfilter
from scipy.special import gammaln, betainc

BETA = math.log2(1.5)
L = math.log2(3.0)
LN2 = math.log(2.0)


# ---------------------------------------------------------------- stage tilt
def f_stage(kappa):
    return (1.5**kappa / (2.0 - 1.5**kappa)) / (2.0 ** (kappa + 1) - 1.0)


def dlogf_stage(kappa):
    u = 1.5**kappa
    v = 2.0 ** (kappa + 1)
    return (math.log(1.5) + u * math.log(1.5) / (2.0 - u)
            - v * LN2 / (v - 1.0))


lo, hi = 1e-9, 0.999999
assert dlogf_stage(lo) < 0 < dlogf_stage(hi)
for _ in range(200):
    mid = 0.5 * (lo + hi)
    if dlogf_stage(mid) < 0:
        lo = mid
    else:
        hi = mid
KAPPA0 = 0.5 * (lo + hi)
RHO = f_stage(KAPPA0)
A_TILT = KAPPA0 * LN2

# Tilted (Q) stage law: U, s independent geometric with ratios rU, rs.
rU = 1.5**KAPPA0 / 2.0
rs = 2.0 ** (-(KAPPA0 + 1))
E_U_Q = 1.0 / (1.0 - rU)
E_S_Q = 1.0 / (1.0 - rs)
VAR_XI_Q = rs / (1 - rs) ** 2 + BETA**2 * rU / (1 - rU) ** 2
C_BR = 1.0 / (A_TILT * math.sqrt(2 * math.pi * VAR_XI_Q))

print(f"kappa0 = {KAPPA0:.12f}   rho = {RHO:.12f}   log rho = {math.log(RHO):.12f}")
print(f"E_Q[U] = {E_U_Q:.6f}  E_Q[s] = {E_S_Q:.6f}  "
      f"E_Q[xi] = {E_S_Q - BETA * E_U_Q:.2e}  Var_Q(xi) = {VAR_XI_Q:.9f}")
print(f"a = kappa0*ln2 = {A_TILT:.9f}   C_BR = {C_BR:.9f}")
assert abs(f_stage(0.0) - 1) < 1e-14 and abs(f_stage(1.0) - 1) < 1e-14
assert abs(KAPPA0 - 0.5242050692) < 1e-9
assert abs(RHO - 0.8637442812) < 1e-9
assert abs(C_BR - 0.7286899556) < 1e-9


# ---------------------------------------------------------------- P_n exact
def p_n(n):
    """P_n = Prob(S_n<0) via M, D iid negative-binomial (sum of n geometrics).

    P_n = sum_m Prob(M=m) Prob(D <= d_max(m)), d_max = ceil(beta*m)-1
    (largest d with d < beta*m).  Prob(D<=d) = Prob(Bin(d,1/2) >= n)
    = I_{1/2}(n, d-n+1).  m is truncated at 6n+100; the omitted mass is
    <= Prob(M > 6n), utterly negligible for every n used here.
    """
    m = np.arange(n, 6 * n + 101, dtype=float)
    log_pm = (gammaln(m) - gammaln(n) - gammaln(m - n + 1)
              - m * LN2)
    d = np.ceil(BETA * m).astype(int) - 1
    cdf = np.zeros_like(m)
    mask = d >= n
    cdf[mask] = betainc(n, d[mask] - n + 1, 0.5)
    return float(np.sum(np.exp(log_pm) * cdf))


# journal values from reports/track-b/trackB_2026-12-29_extra.md
for n, val in [(1, 0.28627450), (2, 0.19794722), (10, 0.04300280),
               (50, 6.3892e-5), (100, 3.0652e-8)]:
    got = p_n(n)
    assert abs(got / val - 1) < 2e-4, (n, got, val)
print("P_n matches journal values (n=1,2,10,50,100)")

# Series for C_tau: sum_{n>=1} P_n/(n rho^n), terms ~ C_BR n^{-3/2}.
N_SERIES = 2000
terms = np.array([p_n(n) / (n * RHO**n) for n in range(1, N_SERIES + 1)])
# Tail: sum_{n>N} C_BR n^{-3/2} (1+o(1)); Euler-Maclaurin for the pure power.
tail = C_BR * (2.0 / math.sqrt(N_SERIES) - 0.5 * N_SERIES**-1.5)
series = terms.sum() + tail
C_TAU = C_BR * math.exp(series)
print(f"sum_{{n<=2000}} P_n/(n rho^n) = {terms.sum():.9f}   "
      f"tail estimate = {tail:.9f}")
print(f"series total = {series:.9f}   exp(series) = {math.exp(series):.9f}")
print(f"C_tau predicted = {C_TAU:.9f}")
print(f"  (ratio P_n/(C_BR rho^n/sqrt(n)) at n=2000: "
      f"{p_n(2000) / (C_BR * RHO**2000 / math.sqrt(2000)):.6f}, "
      f"so tail uncertainty in exponent is <~1e-3)")


# ---------------------------------------------------------------- DP for tau
def dp_tau(nmax, mmax):
    """Exact Prob(tau>n) for n=1..nmax by DP over (M,D) with killing."""
    dmax = int(BETA * mmax) + 2
    F = np.zeros((mmax + 1, dmax + 1))
    F[0, 0] = 1.0
    mm = np.arange(mmax + 1)[:, None]
    dd = np.arange(dmax + 1)[None, :]
    allowed = dd < BETA * mm          # S = D - beta*M < 0
    out = np.empty(nmax)
    for stage in range(nmax):
        H = lfilter([0.0, 0.5], [1.0, -0.5], F, axis=0)   # add U
        G = lfilter([0.0, 0.5], [1.0, -0.5], H, axis=1)   # add s
        G[~allowed] = 0.0                                  # kill S>=0
        F = G
        out[stage] = F.sum()
    return out


# grid-truncation check at n=300
tau_small_grid = dp_tau(300, 1200)
tau_big_grid = dp_tau(300, 1600)
rel = abs(tau_small_grid[-1] / tau_big_grid[-1] - 1)
print(f"grid check n=300: mmax=1200 vs 1600 relative diff = {rel:.3e}")
assert rel < 1e-9

tau = dp_tau(600, 2000)
assert abs(tau[0] - p_n(1)) < 1e-12          # tau>1 iff S_1<0
assert tau[1] < p_n(2)                        # barrier strictly matters
print("\n n   Prob(tau>n)        R_n=Prob*n^{3/2}/rho^n   Prob(tau>n)/P_n * n")
for n in [1, 2, 3, 5, 10, 20, 30, 50, 75, 100, 150, 200, 300, 400, 500, 600]:
    ratio = tau[n - 1] / p_n(n) * n if n <= 100 else float("nan")
    print(f"{n:4d}  {tau[n-1]:.10e}   {tau[n-1] * n**1.5 / RHO**n:.6f}"
          f"                {ratio:.4f}")
print(f"C_tau predicted = {C_TAU:.6f};  R_600 = {tau[599] * 600**1.5 / RHO**600:.6f}")
for lo_n in [100, 200, 300]:
    ns = np.arange(lo_n, 601, dtype=float)
    R = tau[lo_n - 1:] * ns**1.5 / RHO**ns
    quad = np.polyfit(1.0 / np.sqrt(ns), R, 2)
    print(f"quadratic fit R_n vs 1/sqrt(n), n>={lo_n}: intercept = {quad[2]:.6f}")


# ------------------------------------------------- accelerated walk / u_k
# zeta = a - L, a ~ Geometric(1/2); f_acc(kappa) = E[2^{-kappa zeta}]
#      = 3^kappa / (2^{kappa+1} - 1).  Minimum where
# ln3 = t ln2/(t-1), t = 2^{kappa+1}.
t_acc = math.log(3.0) / (math.log(3.0) - LN2)
KAPPA_ACC = math.log2(t_acc) - 1.0
RHO_ACC = 3.0**KAPPA_ACC / (2.0 ** (KAPPA_ACC + 1) - 1.0)
R_BIT = RHO_ACC ** (1.0 / L)
r_acc = 2.0 ** (-(KAPPA_ACC + 1))            # tilted geometric ratio for a
var_acc_q = r_acc / (1 - r_acc) ** 2
c_br_acc = 1.0 / (KAPPA_ACC * LN2 * math.sqrt(2 * math.pi * var_acc_q))
print(f"\naccelerated walk: kappa* = {KAPPA_ACC:.9f}  rho_acc = {RHO_ACC:.9f}  "
      f"log rho_acc = {math.log(RHO_ACC):.9f}")
print(f"per-bit rate r_bit = rho_acc^(1/log2 3) = {R_BIT:.9f}  "
      f"log r_bit = {math.log(R_BIT):.9f}")
print(f"naive stage conversion rho^(1/E_Q[U+s]) = "
      f"{RHO ** (1.0 / (E_U_Q + E_S_Q)):.9f}  "
      f"(log = {math.log(RHO) / (E_U_Q + E_S_Q):.9f})")
print(f"E_Qacc[a] = {1.0/(1.0-r_acc):.9f} (= log2 3 = {L:.9f}), "
      f"Var_Qacc(zeta) = {var_acc_q:.9f}, C_BR,acc = {c_br_acc:.9f}")


def dp_acc(imax):
    """Prob(T>i), i=0..imax, T = first i with W_i = A_i - iL > 0."""
    dmax = int(imax * L) + 2
    dist = np.zeros(dmax + 1)
    dist[0] = 1.0
    d = np.arange(dmax + 1)
    out = np.empty(imax + 1)
    out[0] = 1.0
    for i in range(1, imax + 1):
        G = lfilter([0.0, 0.5], [1.0, -0.5], dist)  # add a ~ Geom(1/2)
        G[d > i * L] = 0.0                            # kill W_i > 0
        dist = G
        out[i] = dist.sum()
    return out


acc = dp_acc(5000)
print("\n i   Prob(T>i)          R_i=Prob*i^{3/2}/rho_acc^i")
for i in [10, 20, 50, 100, 200, 400, 800, 1600, 3200, 5000]:
    print(f"{i:5d}  {acc[i]:.10e}   {acc[i] * i**1.5 / RHO_ACC**i:.6f}")
for lo_i, hi_i in [(1000, 2000), (2000, 3000), (4000, 5000)]:
    R = [acc[i] * i**1.5 / RHO_ACC**i for i in range(lo_i, hi_i)]
    print(f"mean R_i for i in [{lo_i},{hi_i}): {np.mean(R):.6f} "
          f"(min {min(R):.4f}, max {max(R):.4f}; lattice oscillation in "
          f"{{i log2 3}})")

# theta-averaged lattice constant via the same Spitzer series:
# Prob(W_n<0) = Prob(A_n <= ceil(nL)-1), A_n negative-binomial.
n_arr = np.arange(1, 5001, dtype=float)
d_arr = np.ceil(n_arr * L).astype(int) - 1
p_w = betainc(n_arr, d_arr - n_arr + 1, 0.5)
terms_acc = p_w / (n_arr * RHO_ACC**n_arr)
tail_acc = c_br_acc * (2.0 / math.sqrt(5000) - 0.5 * 5000**-1.5)
c_acc_avg = c_br_acc * math.exp(terms_acc.sum() + tail_acc)
print(f"theta-averaged C_acc (Spitzer series, approx) = {c_acc_avg:.6f}")


def u_k(k):
    """Uncovered fraction among all residues mod 2^k (experiments/residue_descent.py)."""
    need = math.ceil(k / L - 1e-12)
    return 0.5 * acc[need - 1]


print("\n k    u_k                u_k*2^k (k<=16)   u_k*k^{3/2}/r_bit^k")
for k in [2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 32, 64, 128, 256, 512, 1024]:
    uk = u_k(k)
    cnt = f"{uk * 2**k:.1f}" if k <= 16 else "-"
    print(f"{k:5d}  {uk:.10e}   {cnt:>8s}          "
          f"{uk * k**1.5 / R_BIT**k:.6f}")
# journal counts: mod 4: 1, mod 32: 4, mod 256: 19, mod 2^16: 2114
for k, cnt in [(2, 1), (5, 4), (8, 19), (16, 2114)]:
    assert abs(u_k(k) * 2**k - cnt) < 1e-6, (k, u_k(k) * 2**k, cnt)
print("u_k reproduces journal counts 1, 4, 19, 2114 at k=2,5,8,16")
print(f"apparent per-bit ratio u_16/u_8 ^(1/8) = "
      f"{(u_k(16) / u_k(8)) ** (1/8):.6f}  (asymptotic r_bit = {R_BIT:.6f}; "
      f"k^{{-3/2}} prefactor + slow convergence)")

print("\nALL CHECKS PASSED")
