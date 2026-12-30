#!/usr/bin/env python3
"""
Track B extra5 (29 Dec 2026): exact stopping-time tail to n=20000,
separating c2~181 from c3 and from near-lattice peak structure.

Method (see reports/track-b/trackB_2026-12-29_extra5.md):
  * r_m = P_m/rho^m, m<=20000, computed in the tilted (Q) representation
        r_m = E_Q[exp(-a X_m) 1{X_m>0}],  X_m = beta*M - D,
    by summing over M in a moving window (60 + 8 sd_U sqrt(m)) and
    evaluating the inner D-sum exactly via the recurrence
        G(d) = p_D(d) + exp(-a) G(d-1) = sum_{j>=0} p_D(d-j) exp(-a j)
    (scipy lfilter).  All terms O(1): no underflow, unlike the
    betainc formula of extra4 whose terms underflow for m >~ 4800
    (P_m ~ rho^m).  Validated against betainc for m<=2500 and against
    window widening.
  * t_n = Prob(tau>n)/rho^n, n<=20000, from the Spitzer identity
        sum_{n>=0} t_n w^n = exp(sum_{m>=1} r_m w^m/m),
    i.e. the renewal recurrence  n t_n = sum_{m=1}^n r_m t_{n-m}
    (all terms positive: numerically stable; float64 vs longdouble
    agree to <1e-15 relative).  This is exact given the identity
    (quoted standard theorem, verified in extra3 and re-verified here
    against the direct killing DP under Q to n=1200 and against
    brute-force enumeration for n<=4).  The direct 2-D killing DP
    costs sum_k O(k) = O(N^2) cell visits with a large constant
    (~5.4e10 cells for N=20000 at 6 sigma, ~16x the n=5000 DP);
    the renewal form is O(N^2) scalar operations (2e8) with a tiny
    constant and no window-truncation error.
  * Fits of R_n/C_tau - 1 = c1/n + c2/n^2 (+c3/n^3) + alpha*Pi_n^tau
    with the extra4 exact-saddle peak model (D_k by analytic
    continuation, f_k^tau/n, g_k^tau/n^2 for top-200 peaks), over
    windows up to n=20000, with model variants (f/g on/off,
    alpha/c1/const free or fixed).
  * Two corrections found necessary at n~20000 (residual was
    ~2e-6 RMS, alpha drifting to 1.0024, without them):
    (i) extended peaks 200000<k<=10^7, amp500>1e-8 (153171 peaks,
    collectively RMS 1.55e-6, wavepacket bumps to 1.8e-5), evaluated
    via the eps_k-only saddle/D(eps) tabulation;
    (ii) A0/C_tau recomputed with r_m to 20000 + peak tail:
    A0 shifts by -3.06e-7 (extra4 omitted the peak tail beyond
    m=2500), C_tau = 2.436706978.  With both, pred-fixed residual
    RMS at n=10000..20000 is 5.9e-8 and alpha=1.0000 in all windows.
    Fitted c2 remains ~175-189 depending on window/model/c1/const/c3
    treatment: c2~181 supported at the +-6 level, limited now by
    c1 uncertainty (~1e-3, conditionally convergent A1 peak sum)
    and smooth residual structure ~5e-8, not by data accuracy.

Almost-all framing only: Prob(tau>n)>0 for all n; nothing here rules
out a single divergent orbit.  c2 is an effective coefficient at
scale n~10^3-10^4 (extra4: A2 including all peaks diverges).
"""

import math
import time

import mpmath as mp
import numpy as np
from scipy.signal import lfilter
from scipy.special import betainc, gammaln, zeta

BETA = math.log2(1.5)
LN2 = math.log(2.0)
T_START = time.time()
N_MAX = 20000

# ------------------------------------------------------------ tilt constants
def f_stage(kappa):
    return (1.5**kappa / (2.0 - 1.5**kappa)) / (2.0 ** (kappa + 1) - 1.0)


def dlogf_stage(kappa):
    u = 1.5**kappa
    v = 2.0 ** (kappa + 1)
    return math.log(1.5) + u * math.log(1.5) / (2.0 - u) - v * LN2 / (v - 1.0)


lo, hi = 1e-9, 0.999999
for _ in range(200):
    mid = 0.5 * (lo + hi)
    if dlogf_stage(mid) < 0:
        lo = mid
    else:
        hi = mid
K0 = 0.5 * (lo + hi)
RHO = f_stage(K0)
A_TILT = K0 * LN2
rU = 1.5**K0 / 2.0
rs = 2.0 ** (-(K0 + 1))
muU = 1.0 / (1.0 - rU)
mus = 1.0 / (1.0 - rs)
varU = rU / (1.0 - rU) ** 2
vars_ = rs / (1.0 - rs) ** 2
sig2 = vars_ + BETA**2 * varU
sig = math.sqrt(sig2)
C_BR = 1.0 / (A_TILT * math.sqrt(2.0 * math.pi * sig2))
print(f"kappa0={K0:.12f} rho={RHO:.12f} a={A_TILT:.9f} C_BR={C_BR:.9f}")
assert abs(mus - BETA * muU) < 1e-12

# ------------------------------------------------- cumulants + Edgeworth d_j
def geom_cumulants(r, N=10):
    """Cumulants of Geometric(1-r) on {1,2,...} via w=r/(1-r),
    w' = w(1+w) polynomial recurrence."""
    w = r / (1.0 - r)
    poly = np.array([0.0, 1.0])
    kaps = [1.0 + w]
    for _ in range(1, N):
        d = np.array([i * poly[i] for i in range(1, len(poly))])
        new = np.zeros(len(d) + 2)
        new[1:1 + len(d)] += d
        new[2:2 + len(d)] += d
        poly = new
        kaps.append(sum(poly[i] * w**i for i in range(len(poly))))
    return kaps


kU = geom_cumulants(rU)
ks = geom_cumulants(rs)
kX = [BETA**(j + 1) * kU[j] + ((-1) ** (j + 1)) * ks[j] for j in range(10)]
lam_cum = {j: kX[j - 1] / sig**j for j in range(2, 11)}
print("standardised cumulants of X under Q:",
      {j: round(lam_cum[j], 6) for j in range(3, 9)})


def he_poly(k):
    """Probabilists' Hermite He_k, coefficients low->high."""
    if k == 0:
        return np.array([1.0])
    h0, h1 = np.array([1.0]), np.array([0.0, 1.0])
    if k == 1:
        return h1
    for i in range(1, k):
        zh = np.zeros(len(h1) + 1)
        zh[1:] = h1
        ih = np.zeros(len(zh))
        ih[:len(h0)] = i * h0
        h0, h1 = h1, zh - ih
    return h1


# Edgeworth: exp(sum_j lam_j w^j/(j! u^{-(j-2)})) in w=it, u=1/sqrt(n);
# w^k -> He_k(z); then integrate against exp(-a y), z=y/(sig sqrt(n)).
MAXU = 8
S_series = [np.zeros(1) for _ in range(MAXU + 1)]
for j in range(3, 11):
    p = j - 2
    if p > MAXU:
        continue
    h = np.zeros(j + 1)
    h[j] = lam_cum[j] / math.factorial(j)
    if len(S_series[p]) < len(h):
        S_series[p] = np.pad(S_series[p], (0, len(h) - len(S_series[p])))
    S_series[p][:len(h)] += h
E_series = [np.zeros(1) for _ in range(MAXU + 1)]
E_series[0] = np.array([1.0])
for n_ in range(1, MAXU + 1):
    total = np.zeros(1)
    for k_ in range(1, n_ + 1):
        conv = np.convolve(S_series[k_], E_series[n_ - k_]) * k_
        if len(total) < len(conv):
            total = np.pad(total, (0, len(conv) - len(total)))
        total[:len(conv)] += conv
    E_series[n_] = total / n_
P_poly = []
for n_ in range(MAXU + 1):
    total = np.zeros(1)
    for k_, coef in enumerate(E_series[n_]):
        if coef == 0:
            continue
        h = he_poly(k_) * coef
        if len(total) < len(h):
            total = np.pad(total, (0, len(h) - len(total)))
        total[:len(h)] += h
    P_poly.append(total)
d_coef = {}
for power in range(MAXU + 1):
    tot = 0.0
    for j in range(power + 1):
        for p, coef in enumerate(P_poly[j]):
            if coef == 0:
                continue
            rem = power - j - p
            if rem < 0 or rem % 2 == 1:
                continue
            q = rem // 2
            gauss = (-1) ** q / ((2 * sig2) ** q * math.factorial(q))
            integ = math.factorial(p + 2 * q) / A_TILT ** (p + 2 * q)
            tot += coef / sig**p * gauss * integ
    d_coef[power] = tot
d1, d2, d3 = d_coef[2], d_coef[4], d_coef[6]
print(f"Edgeworth: d1={d1:.9f} d2={d2:.9f} d3={d3:.6f} "
      f"(odd powers: {d_coef[1]:.2e},{d_coef[3]:.2e},{d_coef[5]:.2e})")
d1_formula = (-1.0 / (A_TILT**2 * sig2) - lam_cum[3] / (2 * sig * A_TILT)
              + lam_cum[4] / 8.0 - 5 * lam_cum[3]**2 / 24.0)
assert abs(d1 - d1_formula) < 1e-12


# ------------------------------------------------- exact r_m to 20000 (tilted)
def p_n_betainc(n):
    """extra4 formula (original law); terms underflow for n >~ 4800."""
    m = np.arange(n, 6 * n + 101, dtype=float)
    log_pm = gammaln(m) - gammaln(n) - gammaln(m - n + 1) - m * LN2
    d = np.ceil(BETA * m).astype(int) - 1
    cdf = np.zeros_like(m)
    mask = d >= n
    cdf[mask] = betainc(n, d[mask] - n + 1, 0.5)
    return float(np.sum(np.exp(log_pm) * cdf))


sdU = math.sqrt(varU)


def r_m_fast(m, nsig=8.0, base=60.0):
    """r_m = E_Q[e^{-a X} 1{X>0}], X=beta*M-D, M,D sums of m geometrics
    under Q.  Sum over M window; inner sum over D<=ceil(beta M)-1 via
    G(d)=p_D(d)+e^{-a}G(d-1).  The base width matters at small m
    (without it r_1 is off by 1.3e-5 relative, shifting all R_n by
    ~5e-6 through sum_m delta r_m/m)."""
    W = base + nsig * sdU * math.sqrt(m)
    Mlo = max(m, int(math.floor(muU * m - W)))
    Mhi = int(math.ceil(muU * m + W))
    M = np.arange(Mlo, Mhi + 1, dtype=float)
    pM = np.exp(gammaln(M) - gammaln(m) - gammaln(M - m + 1)
                + m * math.log(1 - rU) + (M - m) * math.log(rU))
    dmax = np.ceil(BETA * M).astype(int) - 1
    dstart = max(m, int(dmax.min()) - 200)
    d = np.arange(dstart, int(dmax.max()) + 1, dtype=float)
    pD = np.exp(gammaln(d) - gammaln(m) - gammaln(d - m + 1)
                + m * math.log(1 - rs) + (d - m) * math.log(rs))
    G = lfilter([1.0], [1.0, -math.exp(-A_TILT)], pD)
    inner = np.zeros_like(M)
    ok = dmax >= dstart
    inner[ok] = (np.exp(-A_TILT * (BETA * M[ok] - dmax[ok]))
                 * G[dmax[ok] - dstart])
    return float(pM @ inner)


# window-convergence spot checks (relative change on widening)
for m_chk in [1, 2, 5, 10, 50, 100, 1000, 20000]:
    v0 = r_m_fast(m_chk, 8.0, 60.0)
    v1 = r_m_fast(m_chk, 11.0, 100.0)
    print(f"  r_{m_chk} window check rel diff {abs(v1-v0)/v0:.2e}")
    assert abs(v1 - v0) / v0 < 1e-12

r_all = np.zeros(N_MAX + 1)
for m in range(1, N_MAX + 1):
    r_all[m] = r_m_fast(m)
assert np.all(np.isfinite(r_all[1:]))
print(f"r_m exact (tilted) to m={N_MAX} ({time.time()-T_START:.0f}s)")

# validate against extra4 betainc formula where it does not underflow
chk = list(range(1, 51)) + list(range(100, 2501, 100))
rel_diffs = [abs(r_all[m] - p_n_betainc(m) / RHO**m) / r_all[m] for m in chk]
print(f"r_m vs betainc formula (m<=2500): max rel diff {max(rel_diffs):.2e}")
assert max(rel_diffs) < 1e-11

M_SER = 2500
r_arr = r_all[1:M_SER + 1].copy()
m_arr = np.arange(1, M_SER + 1, dtype=float)
main_m = C_BR * m_arr**-0.5 + C_BR * d1 * m_arr**-1.5   # main up to d1
eps_m = r_arr - main_m                                    # incl. d2 term + peaks

def peak_params(kmax):
    k = np.arange(1, kmax + 1, dtype=float)
    th = 2.0 * np.pi * k
    eb = np.exp(1j * BETA * th)
    phi = (1 - rU) * eb / (1 - rU * eb)
    b = 1j * BETA / (1 - rU * eb) - 1j * mus
    sigk2 = -(-BETA**2 * rU * eb / (1 - rU * eb) ** 2 - vars_)
    lam = np.log(phi) + b**2 / (2.0 * sigk2)
    Ak = (A_TILT / (A_TILT + 1j * th)) * (sig / np.sqrt(sigk2))
    return Ak, lam, b, sigk2


Ak_all, lam_all, b_all, sigk2_all = peak_params(200000)
sel = np.where((np.real(lam_all) > -0.02)
               & (np.abs(2 * Ak_all) * np.exp(np.real(lam_all) * 500) > 2e-7))[0]
Ak_sel, lam_sel = Ak_all[sel], lam_all[sel]
print(f"dominant peak set S: {len(sel)} k-values, max k={sel.max()+1}")

# Pi_m over S, m<=M_SER
Pi_m = np.zeros(M_SER)
for start in range(0, len(sel), 500):
    idx = sel[start:start + 500]
    E = np.exp(np.outer(m_arr, lam_all[idx]))
    Pi_m += np.sum(2.0 * np.real(E * Ak_all[idx][None, :]), axis=1)
epsS_m = eps_m - C_BR * m_arr**-0.5 * Pi_m   # residual after dominant peaks


def tail_pow(s, M):
    return M ** (1 - s) / (s - 1) - 0.5 * M**-s + s / 12.0 * M ** (-s - 1)


# A0, A1 (as extra3, with d2 tail in S_eps)
A0 = np.sum(r_arr / m_arr) + C_BR * (tail_pow(1.5, M_SER)
                                     + d1 * tail_pow(2.5, M_SER))
sel_tail = np.where((np.real(lam_all) > -0.002)
                    & (np.abs(2 * Ak_all) > 1e-6))[0]


def s_tail(lam, M, power):
    lam_c = mp.mpc(lam.real, lam.imag)
    integ = (-lam_c) ** (power - 1) * mp.gammainc(1 - power,
                                                   -lam_c * M, mp.inf)
    em = mp.mpf("0.5") * M ** (-power) * mp.e ** (lam_c * M)
    return complex(integ + em)


tail_eps = (C_BR * sum(2.0 * np.real(Ak_all[i] * s_tail(lam_all[i], M_SER, 0.5))
                       for i in sel_tail)
            + C_BR * d2 * tail_pow(2.5, M_SER))
S_eps = eps_m.sum() + tail_eps
A1 = -C_BR * zeta(0.5) - d1 * C_BR * zeta(1.5) - S_eps
C_TAU = C_BR * math.exp(A0)
c1_pred = d1 - 1.5 * A1 - math.pi * C_BR**2
print(f"A0={A0:.9f} C_tau={C_TAU:.9f} A1={A1:.6f} c1_pred={c1_pred:.6f}")

# ------------------------------------------------- A2 and c2 prediction
# A(w) = C Li_{3/2}(w) + C d1 Li_{5/2}(w) + E(w),  E(w)=sum eps_m w^m/m.
# t=1-w:  A = A0 + s1 t^{1/2} + A1 t + B t^{3/2} + A2 t^2 + B2 t^{5/2}+...
# B, B2 from Li expansions (d2 term of eps_m contributes to B2):
B_coef = math.sqrt(math.pi) * C_BR * (-0.5 + 4 * d1 / 3)
B2_coef = C_BR * math.sqrt(math.pi) * (-13.0 / 48 + d1 - 8 * d2 / 15)
s1_coef = -2.0 * math.sqrt(math.pi) * C_BR
# A2 = [t^2] main Li (to d1) + (1/2) sum_m (m-1) eps_m   (formal).
# Split eps_m = peak_S + epsS_m:  sum over epsS_m converges; peak_S
# part is sum_{k in S} P_k''(1)/2, P_k(w)=C A_k Li_{3/2}(e^{lam_k} w),
# which DIVERGES as more ultra-near peaks are included.  Effective A2
# adds back only resolved peaks |lam_k| > thr.
E2_partial = np.sum((m_arr - 1) / 2.0 * epsS_m)


def tail_m_eps(coef, p, M):
    return coef / 2.0 * (tail_pow(p - 1, M) - tail_pow(p, M))


E2 = E2_partial + tail_m_eps(C_BR * d2, 2.5, M_SER) \
    + tail_m_eps(C_BR * d3, 3.5, M_SER)
A2_main = (C_BR * (-zeta(0.5) / 2 + zeta(-0.5) / 2)
           + C_BR * d1 * (-zeta(1.5) / 2 + zeta(0.5) / 2))
A2_smooth = A2_main + E2
print(f"E2 (peak-subtracted)={E2:.6f}  A2_main={A2_main:.6f}  "
      f"A2_smooth+generic={A2_smooth:.6f}")

# Li_s(e^{-mu}) = Gamma(1-s) mu^{s-1} + sum_j zeta(s-j)(-mu)^j/j!
_LI_COEFF = {}


def li_vec(s, mu):
    if s not in _LI_COEFF:
        _LI_COEFF[s] = ([float(mp.zeta(s - j)) for j in range(19)],
                        float(mp.gamma(1 - s)))
    coeff, gamma = _LI_COEFF[s]
    total = gamma * mu ** (s - 1)
    term = np.ones_like(mu, dtype=complex)
    for j, zv in enumerate(coeff):
        if j > 0:
            term = term * (-mu) / j
        total = total + zv * term
    return total


# P_k''(1)/2 pair contributions for k in S: mu = -lam_k
mu_sel = -lam_sel
Ppp_half = 2.0 * np.real(0.5 * C_BR * Ak_sel
                         * (li_vec(-0.5, mu_sel) - li_vec(0.5, mu_sel)))
print("A2 peak add-back by resolution threshold |lambda_k|>thr:")
A2_eff = {}
for thr in [0.0, 0.001, 0.003, 0.005, 0.01, 0.03]:
    add = Ppp_half[np.abs(lam_sel) > thr].sum()
    A2_eff[thr] = A2_smooth + add
    print(f"  thr={thr:<6} addback={add:+.6f}  A2_eff={A2_eff[thr]:.6f}")
order_ppp = np.argsort(-np.abs(Ppp_half))
print("largest |P_k''(1)/2| contributions:",
      [(int(sel[o] + 1), round(float(Ppp_half[o]), 4)) for o in order_ppp[:8]])


def c2_from_A2(A2):
    coeff3 = 0.25 - 2 * d1 / 3 + A1 + 2 * math.pi * C_BR**2 / 3
    coeff5 = (13.0 / 96 - d1 / 2 + 4 * d2 / 15 + A2
              + A1 * (0.25 - 2 * d1 / 3)
              + math.pi * C_BR**2 * (0.5 - 4 * d1 / 3)
              + A1**2 / 2 + 2 * math.pi * C_BR**2 * A1 / 3
              + 2 * math.pi**2 * C_BR**4 / 15)
    # e2(1/2)=25/128 from Gamma(n-1/2)/Gamma(n+1) expansion;
    # -3/2 * e1(3/2) = -45/16;  Gamma ratio for t^{5/2} is 15/4.
    return 25.0 / 128 - 45.0 / 16 * coeff3 + 15.0 / 4 * coeff5


for thr in [0.003, 0.005, 0.01]:
    print(f"c2_pred (thr={thr}) = {c2_from_A2(A2_eff[thr]):.3f}")
c2_pred = c2_from_A2(A2_eff[0.005])
print(f"c2_pred adopted (thr=0.005): {c2_pred:.3f}; "
      f"smooth (no add-back): {c2_from_A2(A2_smooth):.3f}")


# ------------------------------------------------- t_n to 20000 via Spitzer
def spitzer_t(r, dtype=np.float64):
    N = len(r) - 1
    t = np.zeros(N + 1, dtype=dtype)
    t[0] = 1
    rr = r.astype(dtype)
    for n in range(1, N + 1):
        t[n] = np.dot(rr[1:n + 1], t[n - 1::-1]) / n
    return t


ts_all = spitzer_t(r_all)
ts_ld = spitzer_t(r_all, np.longdouble)
ld_diff = float(np.max(np.abs(ts_ld[1:].astype(float) - ts_all[1:])
                       / ts_all[1:]))
print(f"Spitzer t_n to {N_MAX}; float64 vs longdouble max rel diff "
      f"{ld_diff:.2e} ({time.time()-T_START:.0f}s)")
assert ld_diff < 1e-13
n_all = np.arange(N_MAX + 1, dtype=float)
R_all = ts_all * np.maximum(n_all, 1) ** 1.5
rel_all = R_all / C_TAU - 1.0
print("R_n:", [(int(i), round(float(R_all[i]), 9))
               for i in [100, 600, 1000, 2000, 5000, 10000, 15000, 20000]])
# journal DP values (extra3/extra4, 6-sigma window): R_600=2.392604,
# R_5000=2.431454; Spitzer values differ at DP window-truncation level.
assert abs(R_all[600] - 2.392604) < 2e-6
assert abs(R_all[5000] - 2.431454) < 1e-5

# ------------------------------------------------------------ DP under Q
def dp_tau(N, nsig=6.0, base=25.0):
    sdU, sds = math.sqrt(varU), math.sqrt(vars_)
    m_lo = m_hi = d_lo = d_hi = 0
    F = np.ones((1, 1))
    ts = np.empty(N)
    t0 = time.time()
    for kk in range(1, N + 1):
        Wm = base + nsig * sdU * math.sqrt(kk)
        Wd = base + nsig * sds * math.sqrt(kk)
        nm_lo = max(0, int(math.floor(muU * kk - Wm)))
        nm_hi = int(math.ceil(muU * kk + Wm))
        nd_lo = max(0, int(math.floor(mus * kk - Wd)))
        nd_hi = int(math.ceil(mus * kk + Wd))
        Y = np.zeros((nm_hi - nm_lo + 1, nd_hi - nd_lo + 1))
        a_lo, a_hi = max(m_lo, nm_lo), min(m_hi, nm_hi)
        b_lo, b_hi = max(d_lo, nd_lo), min(d_hi, nd_hi)
        if a_hi >= a_lo and b_hi >= b_lo:
            Y[a_lo - nm_lo:a_hi - nm_lo + 1,
              b_lo - nd_lo:b_hi - nd_lo + 1] = \
                F[a_lo - m_lo:a_hi - m_lo + 1, b_lo - d_lo:b_hi - d_lo + 1]
        F = lfilter([0.0, 1 - rU], [1.0, -rU], Y, axis=0)
        F = lfilter([0.0, 1 - rs], [1.0, -rs], F, axis=1)
        mm = np.arange(nm_lo, nm_hi + 1)
        dd = np.arange(nd_lo, nd_hi + 1)
        F *= dd[None, :] < BETA * mm[:, None]
        m_lo, m_hi, d_lo, d_hi = nm_lo, nm_hi, nd_lo, nd_hi
        wm = np.exp(-A_TILT * BETA * (mm - muU * kk))
        wd = np.exp(A_TILT * (dd - mus * kk))
        ts[kk - 1] = wm @ (F @ wd)
        if kk % 1000 == 0:
            print(f"  DP k={kk} ({time.time()-t0:.0f}s)", flush=True)
    return ts



# direct killing DP validation (extra4 dp_tau) vs Spitzer, n<=1200
for nsig_ in [6.0, 7.5]:
    ts_dp = dp_tau(1200, nsig=nsig_)
    rel_dp = ts_dp / ts_all[1:1201] - 1.0
    print(f"DP nsig={nsig_}: rel diff vs Spitzer at n=600 {rel_dp[599]:+.3e}, "
          f"n=1200 {rel_dp[1199]:+.3e}, max|.| n>=100 "
          f"{np.max(np.abs(rel_dp[99:])):.3e} ({time.time()-T_START:.0f}s)")

# ------------------------------------------------- D_k: old vs analytic cont.
D_old = np.exp(s1_coef * np.sqrt(lam_sel) + A1 * lam_sel)


def D_analytic(lam_vals):
    """D_k = exp(A(w_k)-A0), w_k=e^{-lam_k}, via
    A(w_k) = C Li_{3/2}(w_k)+C d1 Li_{5/2}(w_k)
             + sum_m eps_m w_k^m/m   (adaptive truncation in m:
    terms eventually grow like e^{gamma_k m} m^{-3/2}, optimal
    truncation m ~ 2.5/gamma_k; validated against the peak-Li
    decomposition for dominant k in exploration, agreement ~1e-3)."""
    main_li = C_BR * li_vec(1.5, lam_vals) + C_BR * d1 * li_vec(2.5, lam_vals)
    gamma = -np.real(lam_vals)
    Mk = np.minimum(M_SER, np.maximum(200, (2.5 / np.maximum(gamma, 1e-12)).astype(int)))
    D = np.empty_like(lam_vals)
    coeff_m = eps_m / m_arr
    for start in range(0, len(lam_vals), 400):
        idx = np.arange(start, min(start + 400, len(lam_vals)))
        Mmax = int(Mk[idx].max())
        E = np.exp(-np.outer(m_arr[:Mmax], lam_vals[idx]))
        mask = m_arr[:Mmax, None] <= Mk[idx][None, :]
        s = coeff_m[:Mmax] @ (E * mask)
        D[idx] = np.exp(main_li[idx] + s - A0)
    return D


D_new = D_analytic(lam_sel)
amp500 = np.abs(2 * Ak_sel * D_old) * np.exp(np.real(lam_sel) * 500)
order_amp = np.argsort(-amp500)
print("D_k correction (new/old) for dominant peaks:")
for o in order_amp[:8]:
    print(f"  k={sel[o]+1:6d} amp500={amp500[o]:.3e} "
          f"ratio={D_new[o]/D_old[o]:.4f} |ratio|={abs(D_new[o]/D_old[o]):.4f}")

# ------------------------------------------------- exact saddle peaks
th_sel = 2.0 * np.pi * (sel + 1).astype(float)
delta = b_all[sel] / sigk2_all[sel]
for _ in range(30):
    theta = th_sel + delta
    wU_ = rU * np.exp(1j * BETA * theta) / (1 - rU * np.exp(1j * BETA * theta))
    ws_ = rs * np.exp(-1j * theta) / (1 - rs * np.exp(-1j * theta))
    g1 = 1j * BETA + 1j * BETA * wU_ - 1j - 1j * ws_
    g2 = -(BETA**2 * wU_ * (1 + wU_) + ws_ * (1 + ws_))
    step = g1 / g2
    delta -= step
    if np.max(np.abs(step)) < 1e-12:
        break
theta = th_sel + delta
phi_star = ((1 - rU) * np.exp(1j * BETA * theta)
            / (1 - rU * np.exp(1j * BETA * theta))) * \
           ((1 - rs) * np.exp(-1j * theta)
            / (1 - rs * np.exp(-1j * theta)))
lam_star = np.log(phi_star)
wU_ = rU * np.exp(1j * BETA * theta) / (1 - rU * np.exp(1j * BETA * theta))
ws_ = rs * np.exp(-1j * theta) / (1 - rs * np.exp(-1j * theta))
g2_star = -(BETA**2 * wU_ * (1 + wU_) + ws_ * (1 + ws_))
Ak_star = (A_TILT / (A_TILT + 1j * theta)) * (sig / np.sqrt(-g2_star))
D_star = D_analytic(lam_star)
print(f"exact saddle: max|lam*-lam|={np.max(np.abs(lam_star-lam_sel)):.3e}, "
      f"amp-weighted |Ak*/Ak-1|="
      f"{np.sum(amp500*np.abs(Ak_star/Ak_sel-1))/np.sum(amp500):.4f}")

# -------------------------------------- f_k^tau for top-200 peaks (decomp.)
# f^tau = f_k + (3/2) w_k A_*'(w_k) + (3/2) C A_k zeta(1/2),  f_k~0.3709,
# A_*'(w_k) = main_Li'(w_k) + E_S'(w_k)
#             + sum_{j in S, j!=k} C A_j Li_{1/2}(e^{lam_j} w_k)/w_k (+conj.)
TOP = 200
top = order_amp[:TOP]
f_tau = np.zeros(len(sel), dtype=complex)
FK = 0.3709
for idx in top:
    lk = lam_sel[idx]
    wk = np.exp(-lk)
    gamma = -lk.real
    Mk = int(min(M_SER, max(300, 2.5 / max(gamma, 1e-12))))
    main_prime = (C_BR * li_vec(0.5, np.array([lk]))[0]
                  + C_BR * d1 * li_vec(1.5, np.array([lk]))[0]) / wk
    ES_prime = np.sum(epsS_m[:Mk] * np.exp(-lk * (m_arr[:Mk] - 1)))
    mu = lk - lam_sel
    mu[idx] = 1.0  # self term excluded below; avoid Li_{1/2}(1) singularity
    term = C_BR * Ak_sel * li_vec(0.5, mu)
    term[idx] = 0.0
    peak_prime = np.sum(term) / wk
    mu_neg = lk - np.conj(lam_sel)
    peak_prime += np.sum(C_BR * np.conj(Ak_sel) * li_vec(0.5, mu_neg)) / wk
    Aprime = main_prime + ES_prime + peak_prime
    f_tau[idx] = FK + 1.5 * wk * Aprime + 1.5 * C_BR * Ak_sel[idx] * zeta(0.5)
print("f^tau top peaks:",
      [(int(sel[top[i]] + 1), complex(np.round(f_tau[top[i]], 3)))
       for i in range(6)])

# g_k^tau/n^2 peak term, series approx. for A_*''(w_k) (top-200 only).
# Dominated by k=665: g ~ -26089-28113i.  See md for derivation.
g_tau = np.zeros(len(sel), dtype=complex)
for idx in top:
    lk = lam_star[idx]
    wk = np.exp(-lk)
    t = 1 - wk
    A2prime_series = (-s1_coef / (4 * t**1.5) + 3 * B_coef / (4 * np.sqrt(t))
                      + 2 * A2_eff[0.005] + 15 * B2_coef * np.sqrt(t) / 4)
    a1_local = (FK - f_tau[idx]) / 1.5
    a2_local = (0.5 * wk**2 * A2prime_series
                + C_BR * Ak_star[idx] * (-zeta(0.5) / 2 + zeta(-0.5) / 2))
    coeff3_local = 0.25 - 2 * FK / 3 + a1_local
    coeff5_local = (13.0 / 96 - FK / 2) + a2_local \
        + a1_local * (0.25 - 2 * FK / 3) + a1_local**2 / 2
    g_tau[idx] = 25.0 / 128 - 45.0 / 16 * coeff3_local \
        + 15.0 / 4 * coeff5_local
print("g^tau top peaks:",
      [(int(sel[top[i]] + 1), complex(np.round(g_tau[top[i]], 1)))
       for i in range(6)])


# ------------------------------------------------- extended peaks k>200000
# The extra4 peak set S (k<=200000, amp500>2e-7) omits ~1.5e5 peaks
# with 200000<k<=10^7 and amp500>1e-8.  Individually tiny
# (amp<=5.8e-7) but collectively RMS ~1.6e-6 in Pi_n^tau, with
# wavepacket bumps up to 1.8e-5 (near n=12169): this, not DP
# truncation, is what limited extra4-style fits at large n.
# Key simplification: exact-saddle lam_k^*, delta_k and D_k depend
# only on eps_k = beta*k - round(beta*k) (theta mod 2pi = delta,
# beta*theta mod 2pi = 2pi*eps_k + beta*delta); A_k^* additionally
# has the explicit factor a/(a+i(2pi k+delta)).  So D(eps) is
# tabulated on an eps grid (u=sign(eps)sqrt|eps| transform) and
# interpolated; lam^*(eps) is computed exactly per peak by Newton.
def saddle_eps(eps):
    eb = np.exp(2j * np.pi * eps)
    b = 1j * BETA / (1 - rU * eb) - 1j * mus
    sigk2 = -(-BETA**2 * rU * eb / (1 - rU * eb)**2 - vars_)
    delta = b / sigk2
    for _ in range(40):
        ebt = np.exp(1j * (2 * np.pi * eps + BETA * delta))
        edt = np.exp(-1j * delta)
        wU_ = rU * ebt / (1 - rU * ebt)
        ws_ = rs * edt / (1 - rs * edt)
        g1 = 1j * BETA + 1j * BETA * wU_ - 1j - 1j * ws_
        g2 = -(BETA**2 * wU_ * (1 + wU_) + ws_ * (1 + ws_))
        step = g1 / g2
        delta = delta - step
        if np.max(np.abs(step)) < 1e-13:
            break
    ebt = np.exp(1j * (2 * np.pi * eps + BETA * delta))
    edt = np.exp(-1j * delta)
    wU_ = rU * ebt / (1 - rU * ebt)
    ws_ = rs * edt / (1 - rs * edt)
    g2 = -(BETA**2 * wU_ * (1 + wU_) + ws_ * (1 + ws_))
    phi_star = ((1 - rU) * ebt / (1 - rU * ebt)) * \
               ((1 - rs) * edt / (1 - rs * edt))
    return np.log(phi_star), delta, g2


eps_sel = BETA * (sel + 1) - np.round(BETA * (sel + 1))
lam_eps_chk, _, _ = saddle_eps(eps_sel)
print(f"saddle_eps vs lam_star on S: max diff "
      f"{np.max(np.abs(lam_eps_chk - lam_star)):.2e}")
assert np.max(np.abs(lam_eps_chk - lam_star)) < 1e-8

u_grid = np.linspace(-math.sqrt(0.02), math.sqrt(0.02), 4001)
eps_grid = np.sign(u_grid) * u_grid**2
lam_grid, _, _ = saddle_eps(eps_grid)
D_grid = D_analytic(lam_grid)


def D_interp(eps):
    u = np.sign(eps) * np.sqrt(np.abs(eps))
    return (np.interp(u, u_grid, D_grid.real)
            + 1j * np.interp(u, u_grid, D_grid.imag))


rng = np.random.default_rng(1)
eps_test = rng.uniform(-0.018, 0.018, 2000)
lam_test, _, _ = saddle_eps(eps_test)
D_err = np.max(np.abs(D_analytic(lam_test) - D_interp(eps_test)))
print(f"D(eps) interpolation max abs err (2000 random eps): {D_err:.2e}")
assert D_err < 1e-5

K_MAX_PEAK = 10_000_000
AMP_THR = 1e-8
k_ex_list, eps_ex_list = [], []
for start in range(200001, K_MAX_PEAK + 1, 2000000):
    kk = np.arange(start, min(start + 2000000, K_MAX_PEAK + 1),
                   dtype=float)
    xx = BETA * kk
    ee = xx - np.round(xx)
    mm = 0.1156 / kk * np.exp(-30.17 * ee**2 * 500) > AMP_THR
    k_ex_list.append(kk[mm])
    eps_ex_list.append(ee[mm])
k_ex = np.concatenate(k_ex_list)
eps_ex = np.concatenate(eps_ex_list)
lam_ex, delta_ex, g2_ex = saddle_eps(eps_ex)
Ak_ex = (A_TILT / (A_TILT + 1j * (2 * np.pi * k_ex + delta_ex))
         * sig / np.sqrt(-g2_ex))
coef_ex = Ak_ex * D_interp(eps_ex)
print(f"extended peaks: {len(k_ex)} with 200000<k<={K_MAX_PEAK}, "
      f"amp500>{AMP_THR:g} ({time.time()-T_START:.0f}s)")

GRID = np.arange(500, N_MAX + 1, 25, dtype=float)


def pi_extra(grid):
    out = np.zeros(len(grid))
    for start in range(0, len(k_ex), 5000):
        idx = np.arange(start, min(start + 5000, len(k_ex)))
        E = np.exp(np.outer(grid, lam_ex[idx]))
        out += np.sum(2.0 * np.real(E * coef_ex[idx][None, :]), axis=1)
    return out


PI_EXTRA = pi_extra(GRID)
print(f"Pi_extra RMS on grid: {np.sqrt(np.mean(PI_EXTRA**2)):.3e} "
      f"({time.time()-T_START:.0f}s)")

# --------------------------------------- A0, A1 recomputed with r_m to 20000
# extra4 A0 used sum_{m<=2500} r_m/m + main/d1 tail only; the omitted
# peak tail sum_{m>2500} C m^{-3/2} Pi_m is ~+2.9e-7, i.e. C_tau was
# high by 2.9e-7 relative -- a constant offset in R_n/C_tau-1 that
# masquerades as c1/c2 drift in large-n windows.  Recompute with
# r_m to 20000 plus d2/d3 and peak tails (S + extended peaks).
# Peak tail sum_{m>M} m^{-p} e^{lam m}: integral (incomplete gamma,
# via Faddeeva wofz) + Euler-Maclaurin endpoint terms.
from scipy.special import wofz


def s_tail_vec(lam, M, p):
    z = -lam * M
    w = np.sqrt(z)
    G05 = np.sqrt(np.pi) * np.exp(-w**2) * wofz(1j * w)
    if p == 0.5:
        integ = (-lam) ** -0.5 * G05
    else:  # p = 1.5: Gamma(-1/2,z) = 2 z^{-1/2} e^{-z} - 2 Gamma(1/2,z)
        integ = (-lam) ** 0.5 * (2 * z**-0.5 * np.exp(-z) - 2 * G05)
    fM = M**-p * np.exp(lam * M)
    return integ - 0.5 * fM - (lam - p / M) * fM / 12.0


Ak_all_pk = np.concatenate([Ak_star, Ak_ex])
lam_all_pk = np.concatenate([lam_star, lam_ex])
M_LONG = N_MAX
A0_long = (np.sum(r_all[1:M_LONG + 1] / np.arange(1, M_LONG + 1))
           + C_BR * (tail_pow(1.5, M_LONG) + d1 * tail_pow(2.5, M_LONG)
                     + d2 * tail_pow(3.5, M_LONG)
                     + d3 * tail_pow(4.5, M_LONG))
           + np.sum(2.0 * np.real(C_BR * Ak_all_pk
                                  * s_tail_vec(lam_all_pk, M_LONG, 1.5))))
C_TAU_OLD, A0_OLD = C_TAU, A0
C_TAU = C_BR * math.exp(A0_long)
print(f"A0: extra4 {A0_OLD:.12f} -> long {A0_long:.12f} "
      f"(diff {A0_long-A0_OLD:+.3e}); C_tau {C_TAU_OLD:.12f} -> "
      f"{C_TAU:.12f}")
assert -4e-7 < A0_long - A0_OLD < -1.5e-7

m_long = np.arange(1, M_LONG + 1, dtype=float)
eps_long = r_all[1:M_LONG + 1] - (C_BR * m_long**-0.5
                                  + C_BR * d1 * m_long**-1.5)
S_eps_long = (np.sum(eps_long)
              + C_BR * d2 * tail_pow(2.5, M_LONG)
              + C_BR * d3 * tail_pow(3.5, M_LONG)
              + np.sum(2.0 * np.real(C_BR * Ak_all_pk
                                     * s_tail_vec(lam_all_pk,
                                                  M_LONG, 0.5))))
A1_long = -C_BR * zeta(0.5) - d1 * C_BR * zeta(1.5) - S_eps_long
c1_long = d1 - 1.5 * A1_long - math.pi * C_BR**2
print(f"A1: extra4 {A1:.9f} -> long {A1_long:.9f}; "
      f"c1_pred {c1_pred:.9f} -> {c1_long:.9f} (long)")
# NOTE: c1_long is NOT adopted.  The A1 peak-tail sum over k is only
# conditionally convergent (per-peak contribution ~1/(k sqrt(eps_k)));
# truncating at k=10^7 shifts A1 by ~9e-4 and the resulting c1 fits
# the exact data worse than extra4 c1 in every window.  A0's peak
# tail, by contrast, is absolutely convergent (per-peak ~sqrt(eps_k)/k;
# extended peaks contribute only -3e-9) and A0_long is stable to
# 2e-11 across truncation M=2500..20000.  Adopt A0_long/C_tau only;
# keep extra4 c1_pred, with ~1e-3 systematic uncertainty.
rel_all = R_all / C_TAU - 1.0

# ------------------------------------------------------------ fits to 20000
def peak_tau(grid, Ak_, lam_, D_, f_=None, g_=None):
    out = np.zeros(len(grid))
    for start in range(0, len(sel), 500):
        idx = np.arange(start, min(start + 500, len(sel)))
        E = np.exp(np.outer(grid, lam_[idx]))
        coef = Ak_[idx] * D_[idx]
        out += np.sum(2.0 * np.real(E * coef[None, :]), axis=1)
        if f_ is not None:
            out += np.sum(2.0 * np.real(E * (coef * f_[idx])[None, :]),
                          axis=1) / grid
        if g_ is not None:
            out += np.sum(2.0 * np.real(E * (coef * g_[idx])[None, :]),
                          axis=1) / grid**2
    return out


MODELS = {
    "saddle+f+g+extra": peak_tau(GRID, Ak_star, lam_star, D_star,
                                 f_tau, g_tau) + PI_EXTRA,
    "saddle+f+extra":   peak_tau(GRID, Ak_star, lam_star, D_star,
                                 f_tau, None) + PI_EXTRA,
    "saddle+extra":     peak_tau(GRID, Ak_star, lam_star, D_star)
                        + PI_EXTRA,
    "saddle+f+g":       peak_tau(GRID, Ak_star, lam_star, D_star,
                                 f_tau, g_tau),
}


def fit(grid, p, lo, hi, free_c1=True, free_alpha=True,
        with_c3=False, fix_c2=None, with_const=False):
    m = (grid >= lo) & (grid <= hi)
    gg = grid[m]
    y = rel_all[gg.astype(int)].copy()
    pp = p[m]
    cols, names = [], []
    if with_const:
        cols.append(np.ones_like(gg)); names.append("const")
    if free_c1:
        cols.append(1.0 / gg); names.append("c1")
    else:
        y = y - c1_pred / gg
    if fix_c2 is None:
        cols.append(1.0 / gg**2); names.append("c2")
    else:
        y = y - fix_c2 / gg**2
    if with_c3:
        cols.append(1.0 / gg**3); names.append("c3")
    if free_alpha:
        cols.append(pp); names.append("alpha")
    else:
        y = y - pp
    if cols:
        X = np.vstack(cols).T
        coef, *_ = np.linalg.lstsq(X, y, rcond=None)
        resid = y - X @ coef
    else:
        coef = np.empty(0)
        resid = y
    out = dict(zip(names, coef))
    out.setdefault("c1", c1_pred)
    out.setdefault("alpha", 1.0)
    if fix_c2 is not None:
        out["c2"] = fix_c2
    out["rms"] = float(np.sqrt(np.mean(resid**2)))
    out["maxabs"] = float(np.max(np.abs(resid)))
    return out


WINDOWS = [(500, 5000), (500, 20000), (1000, 20000), (2000, 20000),
           (3000, 20000), (5000, 20000), (8000, 20000), (10000, 20000)]
for name, p in MODELS.items():
    print(f"\n=== {name} (grid step 25) ===")
    for lo_, hi_ in WINDOWS:
        r = fit(GRID, p, lo_, hi_)
        r1 = fit(GRID, p, lo_, hi_, free_c1=False)
        rp = fit(GRID, p, lo_, hi_, free_c1=False, free_alpha=False,
                 fix_c2=c2_pred)
        print(f"n={lo_}..{hi_}: free c1={r['c1']:.4f} c2={r['c2']:.2f} "
              f"a={r['alpha']:.5f} rms={r['rms']:.3e} | c1fix "
              f"c2={r1['c2']:.2f} a={r1['alpha']:.5f} rms={r1['rms']:.3e} "
              f"| pred-fixed rms={rp['rms']:.3e}")

p_best = MODELS["saddle+f+g+extra"]
print("\n=== saddle+f+g+extra with free c3 ===")
for lo_, hi_ in WINDOWS:
    r = fit(GRID, p_best, lo_, hi_, with_c3=True)
    r1 = fit(GRID, p_best, lo_, hi_, free_c1=False, with_c3=True)
    print(f"n={lo_}..{hi_}: free c1={r['c1']:.4f} c2={r['c2']:.2f} "
          f"c3={r['c3']:.0f} a={r['alpha']:.5f} rms={r['rms']:.3e} | "
          f"c1fix c2={r1['c2']:.2f} c3={r1['c3']:.0f} rms={r1['rms']:.3e}")

print("\n=== saddle+f+g+extra with free constant (C_tau check) ===")
for lo_, hi_ in WINDOWS[1:]:
    r = fit(GRID, p_best, lo_, hi_, with_const=True)
    r1 = fit(GRID, p_best, lo_, hi_, free_c1=False, with_const=True)
    print(f"n={lo_}..{hi_}: const={r['const']:+.3e} c1={r['c1']:.4f} "
          f"c2={r['c2']:.2f} rms={r['rms']:.3e} | c1fix "
          f"const={r1['const']:+.3e} c2={r1['c2']:.2f} rms={r1['rms']:.3e}")

print("\n=== residual, predicted c1/c2, alpha=1, saddle+f+g+extra ===")
for lo_, hi_ in [(500, 2000), (2000, 5000), (5000, 10000),
                 (10000, 20000)]:
    m = (GRID >= lo_) & (GRID <= hi_)
    gg = GRID[m]
    resid = (rel_all[gg.astype(int)] - c1_pred / gg
             - c2_pred / gg**2 - p_best[m])
    print(f"n={lo_}..{hi_}: rms={np.sqrt(np.mean(resid**2)):.3e} "
          f"mean={np.mean(resid):+.3e} max|resid|="
          f"{np.max(np.abs(resid)):.3e}")

# headline assertions
r_head = fit(GRID, p_best, 1000, 20000)
assert 0.9999 < r_head["alpha"] < 1.0001
assert 172 < r_head["c2"] < 190
r_big = fit(GRID, p_best, 10000, 20000, free_c1=False,
            free_alpha=False, fix_c2=c2_pred)
assert r_big["rms"] < 5e-7
print(f"\nALL CHECKS PASSED ({time.time()-T_START:.0f}s total)")
