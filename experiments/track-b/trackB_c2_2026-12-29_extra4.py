#!/usr/bin/env python3
"""
Track B extra4 (29 Dec 2026): the c2 coefficient in the tau tail, and
the unexplained peak-amplitude factor alpha=1.025 from extra3.

Stage model as before: xi = s - beta*U, beta=log2(3/2), U,s iid
Geometric(1/2) on {1,2,...}; S_n=sum xi, P_n=Prob(S_n<0),
tau=min{k:S_k>0}.  Tilt at kappa0, rho=f(kappa0), Q tilted law,
X=-S (mean 0 under Q), a=kappa0*ln2, C=C_BR.
  r_n = P_n/rho^n,  t_n = Prob(tau>n)/rho^n,  R_n = t_n n^{3/2}.
  R_n/C_tau - 1 = c1/n + Pi_n^tau + c2/n^2 + ...   (formal)

Findings checked here (see reports/track-b/trackB_2026-12-29_extra4.md):
  * Edgeworth main peak: r_n = C/sqrt(n) (1 + d1/n + d2/n^2 + ...),
    d1=-3.477405, d2=+35.338871, d3=-603.47 (asymptotic, divergent).
  * Spitzer singularity expansion one order further gives, formally,
        c2 = e2(1/2) - (45/16)(coeff3/s1) + (15/4)(coeff5/s1)
           ~= 181,
    with A2 (the t^2 coefficient of A(w)=sum r_m w^m/m, t=1-w)
    computed from exact r_m (m<=2500) after subtracting the dominant
    near-lattice peaks, plus the resolved-peak Taylor add-back.
    Caveat: A2 including ALL peaks diverges (k=190537 alone would
    contribute -73.07 to A2, from the partial quotient 55 in beta's
    continued fraction); c2 is an effective/scale-dependent
    coefficient, not a clean constant.  See md file.
  * alpha=1.025 was an artifact of truncating
        D_k = exp(A(w_k)-A0) ~= exp(s1 sqrt(lambda_k) + A1 lambda_k).
    Evaluating D_k by analytic continuation (exact r_m sum) gives
    |D_53^new/D_53^old|=1.027 etc.; fitted alpha becomes 1.0006 and
    fit RMS drops 2.10e-5 -> 8.4e-6 (n=500..5000).
  * Exact-saddle peak parameters (A_k^*,lambda_k^*) and the peak
    correction factor (1+f_k^tau/n) further drop RMS to 6.9e-7 with
    alpha=1.0000, c1=-10.5995 (predicted -10.6000).
  * Fitted c2 depends on peak second-order terms: without the
    g_k^tau/n^2 peak term (dominated by k=665, g~-26089-28113i)
    c2_fit~172; including it (series approx.) free fit gives
    c2=180.9 on n=500..5000, supporting the predicted ~181 at the
    +-5 level, not better.

DP: exact DP under Q with killing, moving window, to n=5000
(same as extra3; ~110 s).  Total runtime ~2.5 min.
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

# ------------------------------------------------------------ exact r_m, peaks
def p_n(n):
    m = np.arange(n, 6 * n + 101, dtype=float)
    log_pm = gammaln(m) - gammaln(n) - gammaln(m - n + 1) - m * LN2
    d = np.ceil(BETA * m).astype(int) - 1
    cdf = np.zeros_like(m)
    mask = d >= n
    cdf[mask] = betainc(n, d[mask] - n + 1, 0.5)
    return float(np.sum(np.exp(log_pm) * cdf))


M_SER = 2500
r_arr = np.array([p_n(m) / RHO**m for m in range(1, M_SER + 1)])
m_arr = np.arange(1, M_SER + 1, dtype=float)
main_m = C_BR * m_arr**-0.5 + C_BR * d1 * m_arr**-1.5   # main up to d1
eps_m = r_arr - main_m                                    # incl. d2 term + peaks
print(f"r_m exact to m={M_SER} ({time.time()-T_START:.0f}s)")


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


ts = dp_tau(5000)
n_arr = np.arange(1, 5001, dtype=float)
R_arr = ts * n_arr**1.5
rel = R_arr / C_TAU - 1.0
print("R_n:", [(int(i), round(float(R_arr[i - 1]), 6))
               for i in [600, 1000, 2000, 5000]])
assert abs(R_arr[599] - 2.3926) < 1e-3
assert abs(R_arr[4999] - 2.431454) < 1e-5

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

# ------------------------------------------------------------ fits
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


def fit_line(label, grid, p):
    y = rel[grid.astype(int) - 1]
    cols = np.vstack([1 / grid, 1 / grid**2, p]).T
    coef, _, _, _ = np.linalg.lstsq(cols, y, rcond=None)
    resid = y - cols @ coef
    cols2 = np.vstack([1 / grid**2, p]).T
    coef2, _, _, _ = np.linalg.lstsq(cols2, y - c1_pred / grid, rcond=None)
    resid2 = y - c1_pred / grid - cols2 @ coef2
    resid3 = y - c1_pred / grid - p - c2_pred / grid**2
    print(f"{label}: free c1={coef[0]:.4f} c2={coef[1]:.2f} "
          f"alpha={coef[2]:.4f} rms={np.sqrt(np.mean(resid**2)):.3e} | "
          f"c1fix c2={coef2[0]:.2f} alpha={coef2[1]:.4f} "
          f"rms={np.sqrt(np.mean(resid2**2)):.3e} | "
          f"c1,alpha,c2_pred fixed rms={np.sqrt(np.mean(resid3**2)):.3e}")
    return coef


models = [
    ("old D (extra3)      ", Ak_sel, lam_sel, D_old, None, None),
    ("new D analytic cont.", Ak_sel, lam_sel, D_new, None, None),
    ("exact saddle        ", Ak_star, lam_star, D_star, None, None),
    ("saddle + f^tau/n    ", Ak_star, lam_star, D_star, f_tau, None),
    ("saddle + f/n + g/n^2", Ak_star, lam_star, D_star, f_tau, g_tau),
]
results = {}
for lo_, hi_ in [(500, 5000), (1000, 5000)]:
    grid = np.arange(lo_, hi_ + 1, 5, dtype=float)
    print(f"\nfits R_n/C_tau-1, n={lo_}..{hi_} step 5:")
    for name, Ak_, lam_, D_, f_, g_ in models:
        p = peak_tau(grid, Ak_, lam_, D_, f_, g_)
        results[(lo_, name.strip())] = fit_line(name, grid, p)

# headline assertions (loose, against exploration values)
assert abs(results[(500, "old D (extra3)")][2] - 1.025) < 0.005
assert abs(results[(500, "new D analytic cont.")][2] - 1.0) < 0.005
assert abs(results[(500, "saddle + f^tau/n")][2] - 1.0) < 0.005
assert 175 < c2_pred < 190
print(f"\nALL CHECKS PASSED ({time.time()-T_START:.0f}s total)")
