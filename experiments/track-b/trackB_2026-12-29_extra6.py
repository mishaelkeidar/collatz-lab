#!/usr/bin/env python3
"""
Track B extra6 (29 Dec 2026): A1/c1 by Abel summation.

Question: A1 in A(w)=sum_m r_m w^m/m = A0 + s1 sqrt(t) + A1 t + ...,
t=1-w, enters c1 = d1 - (3/2) A1 - pi C_BR^2.  Formally
A1 = -C zeta(1/2) - d1 C zeta(3/2) - sum_m eps_m, but sum_m eps_m
(peak part ~ sign(eps_k)/(k sqrt|eps_k|) per peak pair) converges
only conditionally: ordinary partial sums to m=1e5 and Cesaro means
imply A1~3.6361-3.6364, extra4's truncated peak tail gave
A1=3.636321, extra5's long method 3.637210 -- a ~1e-3 spread in c1.

Method here: the singularity expansion is an asymptotic expansion as
w -> 1- inside the disc, i.e. Abel summation in m:
    F(mu) = [A(e^{-mu}) - A0 - s1 sqrt(mu)]/mu
          = A1 + B' sqrt(mu) + a1 mu + B2' mu^{3/2} + a2 mu^2 + ...
            + sum_k Delta_k(mu)/mu,
where B'=C d1 Gamma(-3/2), B2'=C d2 Gamma(-5/2) (known, formal
Edgeworth/singularity algebra of extra3/4) and Delta_k is the
deviation of peak k's contribution C A_k Li_{3/2}(e^{lam_k-mu})
(+ f_k, h_k saddle corrections) from its allocated constant+linear
terms.  A(e^{-mu}) is computed from exact r_m (m<=100000, tilted
representation of extra5) + smooth tail; no peak model enters it.
Subtracting Delta_k for a finite peak set P (|eps_k|<0.03, k<=1e7,
exact saddle) is pure acceleration: Delta_k(mu)/mu -> 0 as mu->0
for finite P, so the Abel limit is unchanged, but the remaining
function is polynomial-like in mu to ~1e-7, so extrapolation
mu->0 is sharp.  Ultra peaks k>1e7 with |eps_k|<2e-5 (k<=2e8,
eps_k recomputed in mpmath) are subtracted as well; omitting them
biases the intercept by their allocation sum ~+2e-5, which is also
exactly the bias of extra5's long method (omitted ultra peak tail).

Result: A1 = 3.63723 +- 0.00002 (systematic, from numerical
stability across peak cutoffs / mu ranges / fit orders; NOT a
rigorous bound), c1 = -10.60140 +- 0.00003, vs extra4
c1=-10.600038.  Refitting the exact R_n data (n<=20000, Spitzer
renewal, extra5) with c1 fixed to the new value: c2 fitted moves
up in high windows (206.7 in 10000..20000 with extra5's Pi model),
but adding the previously omitted f^tau/n peak correction for
S-rest + extended peaks (approx. via A_*' expansion) brings free
c1 to -10.6008, c2(c1_new)=187.1 in the high window and
182.4 in 3000..20000, and pred-fixed (c1_new, c2=181.226) RMS
4.0e-8 in 10000..20000 -- i.e. c2~181 remains supported at the
+-6 level once Pi systematics are included; c1 uncertainty is no
longer the limiting factor, Pi-model (f^tau/g^tau) systematics are.

Almost-all framing only: Prob(tau>n)>0 for all n; nothing here
rules out a single divergent orbit.  Spitzer identity quoted
(extra3), singularity/Edgeworth algebra formal (extra3/4).
"""

import math
import time

import mpmath as mp
import numpy as np
from scipy.signal import lfilter
from scipy.special import gammaln, wofz, zeta

BETA = math.log2(1.5)
LN2 = math.log(2.0)
T_START = time.time()
N_R = 100000          # exact r_m to here (Abel sums)
N_TAU = 20000         # exact R_n to here (Spitzer renewal)


def log(msg):
    print(f"[{time.time()-T_START:6.1f}s] {msg}", flush=True)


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
a = A_TILT
rU = 1.5**K0 / 2.0
rs = 2.0 ** (-(K0 + 1))
muU = 1.0 / (1.0 - rU)
mus = 1.0 / (1.0 - rs)
varU = rU / (1.0 - rU) ** 2
vars_ = rs / (1.0 - rs) ** 2
sig2 = vars_ + BETA**2 * varU
sig = math.sqrt(sig2)
C_BR = 1.0 / (A_TILT * math.sqrt(2.0 * math.pi * sig2))
C = C_BR
log(f"kappa0={K0:.12f} rho={RHO:.12f} a={a:.9f} C_BR={C:.9f}")
assert abs(mus - BETA * muU) < 1e-12

# ------------------------------------------------- cumulants + Edgeworth d_j
# (extra5 code; d1 checked against closed form, f_k/h_k below against d1/d2)
def geom_cumulants(r, N=10):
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


kU_cum = geom_cumulants(rU)
ks_cum = geom_cumulants(rs)
kX = [BETA**(j + 1) * kU_cum[j] + ((-1) ** (j + 1)) * ks_cum[j]
      for j in range(10)]
lam_cum = {j: kX[j - 1] / sig**j for j in range(2, 11)}


def he_poly(k):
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
log(f"Edgeworth d1={d1:.9f} d2={d2:.9f} d3={d3:.6f}")
d1_formula = (-1.0 / (A_TILT**2 * sig2) - lam_cum[3] / (2 * sig * A_TILT)
              + lam_cum[4] / 8.0 - 5 * lam_cum[3]**2 / 24.0)
assert abs(d1 - d1_formula) < 1e-12
assert abs(d1 + 3.477405036) < 1e-9 and abs(d2 - 35.338870685) < 1e-9

s1_coef = -2.0 * math.sqrt(math.pi) * C
B_coef = math.sqrt(math.pi) * C * (-0.5 + 4 * d1 / 3)
B2_coef = C * math.sqrt(math.pi) * (-13.0 / 48 + d1 - 8 * d2 / 15)
# mu-expansion singular coefficients: A(e^-mu) = A0 + s1 sqrt(mu)
#   + A1 mu + B' mu^{3/2} + a1 mu^2 + B2' mu^{5/2} + ... with
# B' = C d1 Gamma(-3/2), B2' = C d2 Gamma(-5/2), B3' = C d3 Gamma(-7/2)
Bp = C * d1 * float(mp.gamma(-1.5))
B2p = C * d2 * float(mp.gamma(-2.5))
B3p = C * d3 * float(mp.gamma(-3.5))
assert abs(Bp - (B_coef - s1_coef / 4)) < 1e-12
log(f"s1={s1_coef:.6f} B'={Bp:.6f} B2'={B2p:.6f} B3'={B3p:.3f}")

# ------------------------------------------------- exact r_m (tilted, extra5)
sdU = math.sqrt(varU)


def r_m_fast(m, nsig=8.0, base=60.0):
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


for m_chk in [1, 100, 20000, 100000]:
    v0, v1 = r_m_fast(m_chk, 8.0, 60.0), r_m_fast(m_chk, 11.0, 100.0)
    assert abs(v1 - v0) / v0 < 1e-12, (m_chk, v0, v1)
r_all = np.zeros(N_R + 1)
for m in range(1, N_R + 1):
    r_all[m] = r_m_fast(m)
assert np.all(np.isfinite(r_all[1:]))
log(f"r_m exact to m={N_R}")

# ------------------------------------------------- peak machinery
_LI = {}


def li_vec(s, mu):
    """Li_s(e^-mu) = Gamma(1-s) mu^{s-1} + sum_j zeta(s-j)(-mu)^j/j!"""
    if s not in _LI:
        _LI[s] = ([float(mp.zeta(s - j)) for j in range(25)],
                  float(mp.gamma(1 - s)))
    coeff, gam = _LI[s]
    total = gam * mu ** (s - 1)
    term = np.ones_like(mu, dtype=complex)
    for j, zv in enumerate(coeff):
        if j > 0:
            term = term * (-mu) / j
        total = total + zv * term
    return total


def saddle_eps(eps):
    """Exact saddle lam^*(eps), delta(eps), g''(eps), wU, ws.
    lam^*/delta depend only on eps_k = beta k - round(beta k) (extra5)."""
    eb = np.exp(2j * np.pi * eps)
    b = 1j * BETA / (1 - rU * eb) - 1j * mus
    sigk2 = -(-BETA**2 * rU * eb / (1 - rU * eb) ** 2 - vars_)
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
    phi = ((1 - rU) * ebt / (1 - rU * ebt)) * ((1 - rs) * edt / (1 - rs * edt))
    return np.log(phi), delta, g2, wU_, ws_


def _poly_derivs(w, c):
    """w' = c w(1+w): return w',...,w'''''."""
    P = np.array([0., 1., 1.], dtype=complex)
    out = []
    for j in range(1, 6):
        out.append(c**j * sum(P[i] * w**i for i in range(len(P))))
        dP = np.array([i * P[i] for i in range(1, len(P))], dtype=complex)
        new = np.zeros(len(dP) + 2, dtype=complex)
        new[1:1 + len(dP)] += dP
        new[2:2 + len(dP)] += dP
        P = new
    return out


def fk_hk(theta, wU_, ws_):
    """Saddle (Laplace) coefficients f_k, h_k in peak contribution
    C m^-1/2 A_k e^{lam_k m} (1 + f_k/m + h_k/m^2 + ...) to r_m.
    At theta=0: f=d1, h=d2 (asserted below)."""
    dU = _poly_derivs(wU_, 1j * BETA)
    dS = _poly_derivs(ws_, -1j)
    g = {j: 1j * BETA * dU[j - 2] - 1j * dS[j - 2] for j in range(2, 7)}
    sigk2 = -g[2]
    c3, c4, c5, c6 = g[3], g[4], g[5], g[6]
    den = a + 1j * theta
    h1, h2, h3, h4 = -1j / den, -2 / den**2, 6j / den**3, 24 / den**4
    f = (c4 / (8 * sigk2**2) + 5 * c3**2 / (24 * sigk2**3)
         + h1 * c3 / (2 * sigk2**2) + h2 / (2 * sigk2))

    def mul(p, q):
        r = {}
        for i, ci in p.items():
            for j, cj in q.items():
                r[i + j] = r.get(i + j, 0) + ci * cj
        return r

    def add(*ps):
        r = {}
        for p in ps:
            for i, ci in p.items():
                r[i] = r.get(i, 0) + ci
        return r

    def scal(p, s):
        return {i: ci * s for i, ci in p.items()}

    A1p, A2p, A3p, A4p = {3: c3 / 6}, {4: c4 / 24}, {5: c5 / 120}, {6: c6 / 720}
    B1p, B2p_, B3p_, B4p = {1: h1}, {2: h2 / 2}, {3: h3 / 6}, {4: h4 / 24}
    expr = add(A4p, mul(A1p, A3p), scal(mul(A2p, A2p), 0.5),
               scal(mul(mul(A1p, A1p), A2p), 0.5),
               scal(mul(mul(A1p, A1p), mul(A1p, A1p)), 1 / 24),
               mul(B1p, add(A3p, mul(A1p, A2p),
                            scal(mul(mul(A1p, A1p), A1p), 1 / 6))),
               mul(B2p_, add(A2p, scal(mul(A1p, A1p), 0.5))),
               mul(B3p_, A1p), B4p)
    h = np.zeros_like(theta, dtype=complex)
    for p, coef in expr.items():
        if p % 2:
            continue
        mom = 1.0
        for q in range(1, p, 2):
            mom *= q
        h += coef * mom / sigk2 ** (p // 2)
    return f, h


f0, h0 = fk_hk(np.array([0j]), np.array([rU / (1 - rU) + 0j]),
               np.array([rs / (1 - rs) + 0j]))
assert abs(f0[0] - d1) < 1e-12 and abs(h0[0] - d2) < 1e-12
log(f"f_k/h_k saddle formulas validated at k=0: f0=d1, h0=d2")


def build_peaks(k_list, eps_list):
    lam, delta, g2, wU_, ws_ = saddle_eps(eps_list)
    theta = 2 * np.pi * k_list + delta
    Ak = (a / (a + 1j * theta)) * (sig / np.sqrt(-g2))
    fk, hk = fk_hk(theta, wU_, ws_)
    return lam, Ak, fk, hk


def tail_pow(s, M):
    return M ** (1 - s) / (s - 1) - 0.5 * M**-s + s / 12.0 * M ** (-s - 1)


def s_tail_vec(lam, M, p):
    """sum_{m>M} m^-p e^{lam m}: incomplete-gamma integral + EM endpoint."""
    z = -lam * M
    w = np.sqrt(z)
    G05 = np.sqrt(np.pi) * np.exp(-w**2) * wofz(1j * w)
    if p == 0.5:
        integ = (-lam) ** -0.5 * G05
    elif p == 1.5:
        integ = (-lam) ** 0.5 * (2 * z**-0.5 * np.exp(-z) - 2 * G05)
    elif p == 2.5:
        Gm12 = 2 * z**-0.5 * np.exp(-z) - 2 * G05
        integ = (-lam) ** 1.5 * ((Gm12 - z**-1.5 * np.exp(-z)) / (-1.5))
    fM = M**-p * np.exp(lam * M)
    return integ - 0.5 * fM - (lam - p / M) * fM / 12.0


# ------------------------------------------------- S peaks, A0/A1/A2 (extra4/5)
M_SER = 2500
m_ser = np.arange(1, M_SER + 1, dtype=float)
eps_m = r_all[1:M_SER + 1] - (C * m_ser**-0.5 + C * d1 * m_ser**-1.5)


def peak_params_gauss(kmax):
    k = np.arange(1, kmax + 1, dtype=float)
    th = 2 * np.pi * k
    eb = np.exp(1j * BETA * th)
    phi = (1 - rU) * eb / (1 - rU * eb)
    b = 1j * BETA / (1 - rU * eb) - 1j * mus
    sigk2 = -(-BETA**2 * rU * eb / (1 - rU * eb) ** 2 - vars_)
    lam = np.log(phi) + b**2 / (2 * sigk2)
    Ak = (a / (a + 1j * th)) * (sig / np.sqrt(sigk2))
    return Ak, lam, b, sigk2


Ak_all, lam_all, b_all, sigk2_all = peak_params_gauss(200000)
sel = np.where((np.real(lam_all) > -0.02)
               & (np.abs(2 * Ak_all) * np.exp(np.real(lam_all) * 500) > 2e-7))[0]
k_sel = (sel + 1).astype(float)
eps_sel = BETA * k_sel - np.round(BETA * k_sel)
lam_star, Ak_star, fk_star, hk_star = build_peaks(k_sel, eps_sel)
log(f"S peaks: {len(sel)} (k<={int(k_sel.max())})")

A0_old = np.sum(r_all[1:M_SER + 1] / m_ser) + C * (
    tail_pow(1.5, M_SER) + d1 * tail_pow(2.5, M_SER))
sel_tail = np.where((np.real(lam_all) > -0.002)
                    & (np.abs(2 * Ak_all) > 1e-6))[0]
tail_eps_old = (
    C * np.sum(2 * np.real(Ak_all[sel_tail]
                           * s_tail_vec(lam_all[sel_tail], M_SER, 0.5)))
    + C * d2 * tail_pow(2.5, M_SER))
S_eps_old = eps_m.sum() + tail_eps_old
A1_old = -C * zeta(0.5) - d1 * C * zeta(1.5) - S_eps_old
c1_old = d1 - 1.5 * A1_old - math.pi * C**2
log(f"extra4 method: A1={A1_old:.6f} c1={c1_old:.6f}")

# A2 / c2 prediction (extra4, thr=0.005)
Pi_m = np.zeros(M_SER)
for start in range(0, len(sel), 500):
    idx = sel[start:start + 500]
    E = np.exp(np.outer(m_ser, lam_all[idx]))
    Pi_m += np.sum(2 * np.real(E * Ak_all[idx][None, :]), axis=1)
epsS_m = eps_m - C * m_ser**-0.5 * Pi_m


def tail_m_eps(coef, p, M):
    return coef / 2.0 * (tail_pow(p - 1, M) - tail_pow(p, M))


E2 = (np.sum((m_ser - 1) / 2.0 * epsS_m)
      + tail_m_eps(C * d2, 2.5, M_SER) + tail_m_eps(C * d3, 3.5, M_SER))
A2_main = (C * (-zeta(0.5) / 2 + zeta(-0.5) / 2)
           + C * d1 * (-zeta(1.5) / 2 + zeta(0.5) / 2))
A2_smooth = A2_main + E2
Ppp_half = 2 * np.real(0.5 * C * Ak_all[sel]
                       * (li_vec(-0.5, -lam_all[sel])
                          - li_vec(0.5, -lam_all[sel])))
A2_eff = A2_smooth + Ppp_half[np.abs(lam_all[sel]) > 0.005].sum()


def c2_from_A2(A2, A1):
    coeff3 = 0.25 - 2 * d1 / 3 + A1 + 2 * math.pi * C**2 / 3
    coeff5 = (13.0 / 96 - d1 / 2 + 4 * d2 / 15 + A2
              + A1 * (0.25 - 2 * d1 / 3)
              + math.pi * C**2 * (0.5 - 4 * d1 / 3)
              + A1**2 / 2 + 2 * math.pi * C**2 * A1 / 3
              + 2 * math.pi**2 * C**4 / 15)
    return 25.0 / 128 - 45.0 / 16 * coeff3 + 15.0 / 4 * coeff5


c2_pred = c2_from_A2(A2_eff, A1_old)
log(f"A2_smooth={A2_smooth:.6f} A2_eff(thr.005)={A2_eff:.6f} "
    f"c2_pred={c2_pred:.3f}")


# D_k by analytic continuation (extra4/5)
def D_analytic(lam_vals):
    main_li = C * li_vec(1.5, lam_vals) + C * d1 * li_vec(2.5, lam_vals)
    gamma = -np.real(lam_vals)
    Mk = np.minimum(M_SER, np.maximum(200, (2.5 / np.maximum(gamma, 1e-12)).astype(int)))
    D = np.empty_like(lam_vals)
    coeff_m = eps_m / m_ser
    for start in range(0, len(lam_vals), 400):
        idx = np.arange(start, min(start + 400, len(lam_vals)))
        Mmax = int(Mk[idx].max())
        E = np.exp(-np.outer(m_ser[:Mmax], lam_vals[idx]))
        mask = m_ser[:Mmax, None] <= Mk[idx][None, :]
        s = coeff_m[:Mmax] @ (E * mask)
        D[idx] = np.exp(main_li[idx] + s - A0_old)
    return D


D_star = D_analytic(lam_star)

# f^tau/g^tau for top-200 S peaks (extra4/5 decomposition)
amp500 = np.abs(2 * Ak_star) * np.exp(np.real(lam_star) * 500)
order_amp = np.argsort(-amp500)
top = order_amp[:200]
f_tau = np.zeros(len(sel), dtype=complex)
FK = 0.3709
for idx in top:
    lk = lam_star[idx]
    wk = np.exp(-lk)
    Mk = int(min(M_SER, max(300, 2.5 / max(-lk.real, 1e-12))))
    main_prime = (C * li_vec(0.5, np.array([lk]))[0]
                  + C * d1 * li_vec(1.5, np.array([lk]))[0]) / wk
    ES_prime = np.sum(epsS_m[:Mk] * np.exp(-lk * (m_ser[:Mk] - 1)))
    mu_ = lk - lam_all[sel]
    mu_[idx] = 1.0
    term = C * Ak_all[sel] * li_vec(0.5, mu_)
    term[idx] = 0.0
    peak_prime = np.sum(term) / wk
    peak_prime += np.sum(C * np.conj(Ak_all[sel])
                         * li_vec(0.5, lk - np.conj(lam_all[sel]))) / wk
    Aprime = main_prime + ES_prime + peak_prime
    f_tau[idx] = FK + 1.5 * wk * Aprime + 1.5 * C * Ak_star[idx] * zeta(0.5)
g_tau = np.zeros(len(sel), dtype=complex)
for idx in top:
    lk = lam_star[idx]
    wk = np.exp(-lk)
    t = 1 - wk
    A2prime_series = (-s1_coef / (4 * t**1.5) + 3 * B_coef / (4 * np.sqrt(t))
                      + 2 * A2_eff + 15 * B2_coef * np.sqrt(t) / 4)
    a1_local = (FK - f_tau[idx]) / 1.5
    a2_local = (0.5 * wk**2 * A2prime_series
                + C * Ak_star[idx] * (-zeta(0.5) / 2 + zeta(-0.5) / 2))
    coeff3_local = 0.25 - 2 * FK / 3 + a1_local
    coeff5_local = (13.0 / 96 - FK / 2) + a2_local \
        + a1_local * (0.25 - 2 * FK / 3) + a1_local**2 / 2
    g_tau[idx] = (25.0 / 128 - 45.0 / 16 * coeff3_local
                  + 15.0 / 4 * coeff5_local)
log("f^tau/g^tau top-200 done")

# extended peaks 200000<k<=1e7, amp500>1e-8 (extra5)
u_grid = np.linspace(-math.sqrt(0.02), math.sqrt(0.02), 4001)
eps_grid = np.sign(u_grid) * u_grid**2
lam_grid, _, _, _, _ = saddle_eps(eps_grid)
D_grid = D_analytic(lam_grid)


def D_interp(eps):
    u = np.sign(eps) * np.sqrt(np.abs(eps))
    return (np.interp(u, u_grid, D_grid.real)
            + 1j * np.interp(u, u_grid, D_grid.imag))


k_ex_list, eps_ex_list = [], []
for start in range(200001, 10000001, 2000000):
    kk = np.arange(start, min(start + 2000000, 10000001), dtype=float)
    ee = BETA * kk - np.round(BETA * kk)
    mm = 0.1156 / kk * np.exp(-30.17 * ee**2 * 500) > 1e-8
    k_ex_list.append(kk[mm])
    eps_ex_list.append(ee[mm])
k_ex = np.concatenate(k_ex_list)
eps_ex = np.concatenate(eps_ex_list)
lam_ex, Ak_ex, fk_ex, hk_ex = build_peaks(k_ex, eps_ex)
D_ex = D_interp(eps_ex)
log(f"extended peaks: {len(k_ex)}")

# A0/C_tau and A1 long method (extra5): r_m to 20000 + peak tail S+ext
Ak_all_pk = np.concatenate([Ak_star, Ak_ex])
lam_all_pk = np.concatenate([lam_star, lam_ex])
M_LONG = 20000
m_long = np.arange(1, M_LONG + 1, dtype=float)
A0_long = (np.sum(r_all[1:M_LONG + 1] / m_long)
           + C * (tail_pow(1.5, M_LONG) + d1 * tail_pow(2.5, M_LONG)
                  + d2 * tail_pow(3.5, M_LONG) + d3 * tail_pow(4.5, M_LONG))
           + np.sum(2 * np.real(C * Ak_all_pk
                                * s_tail_vec(lam_all_pk, M_LONG, 1.5))))
C_TAU = C * math.exp(A0_long)
eps_long = r_all[1:M_LONG + 1] - (C * m_long**-0.5 + C * d1 * m_long**-1.5)
S_eps_long = (np.sum(eps_long)
              + C * d2 * tail_pow(2.5, M_LONG) + C * d3 * tail_pow(3.5, M_LONG)
              + np.sum(2 * np.real(C * Ak_all_pk
                                   * s_tail_vec(lam_all_pk, M_LONG, 0.5))))
A1_long = -C * zeta(0.5) - d1 * C * zeta(1.5) - S_eps_long
log(f"A0={A0_long:.12f} C_tau={C_TAU:.12f} A1_long={A1_long:.6f}")
for M_chk in [2500, 5000, 10000, 20000]:
    mm_chk = np.arange(1, M_chk + 1, dtype=float)
    A0_chk = (np.sum(r_all[1:M_chk + 1] / mm_chk)
              + C * (tail_pow(1.5, M_chk) + d1 * tail_pow(2.5, M_chk)
                     + d2 * tail_pow(3.5, M_chk)
                     + d3 * tail_pow(4.5, M_chk))
              + np.sum(2 * np.real(C * Ak_all_pk
                                   * s_tail_vec(lam_all_pk, M_chk, 1.5))))
    print(f"  A0 stability M={M_chk}: {A0_chk:.12f} "
          f"(diff {A0_chk - A0_long:+.2e})")
    assert abs(A0_chk - A0_long) < 5e-10
assert abs(C_TAU - 2.436706978) < 2e-9
assert abs(A1_long - 3.637210) < 2e-6

# ------------------------------------------------- Abel summation for A1
MU_GRID = np.concatenate([[5e-5, 7e-5], np.logspace(-4, -2.3, 21)])
m_all = np.arange(1, N_R + 1, dtype=float)


def smooth_tail_A(mu, Muse):
    tot = mp.mpf(0)
    for coef, p in [(C, 1.5), (C * d1, 2.5), (C * d2, 3.5), (C * d3, 4.5)]:
        integ = coef * mp.power(mu, p - 1) * mp.gammainc(1 - p, mu * Muse, mp.inf)
        fM = coef * Muse**-p * math.exp(-mu * Muse)
        tot += integ - 0.5 * fM - fM * (-p / Muse - mu) / 12
    return float(tot)


def F_raw(mu, Muse=N_R, A0use=None):
    if A0use is None:
        A0use = A0_long
    mm = np.arange(1, Muse + 1, dtype=float)
    A_val = np.sum(r_all[1:Muse + 1] * np.exp(-mu * mm) / mm) \
        + smooth_tail_A(mu, Muse)
    return (A_val - A0use - s1_coef * math.sqrt(mu)) / mu


Fraw = np.array([F_raw(mu) for mu in MU_GRID])


class PeakSet:
    """Finite peak set with precomputed Li at nu0=-lam for Delta(mu)."""

    def __init__(self, k_list, eps_list):
        self.k = k_list
        self.eps = eps_list
        self.lam, self.Ak, self.fk, self.hk = build_peaks(k_list, eps_list)
        nu0 = -self.lam
        self.Li05_0 = li_vec(0.5, nu0)
        self.Li15_0 = li_vec(1.5, nu0)
        self.Li25_0 = li_vec(2.5, nu0)
        self.Li35_0 = li_vec(3.5, nu0)

    def delta_over_mu(self, mu, use_f=True, use_h=True):
        nu = mu - self.lam
        bracket = li_vec(1.5, nu) - self.Li15_0 + mu * self.Li05_0
        if use_f:
            bracket = bracket + self.fk * (
                li_vec(2.5, nu) - self.Li25_0 + mu * self.Li15_0)
        if use_h:
            bracket = bracket + self.hk * (
                li_vec(3.5, nu) - self.Li35_0 + mu * self.Li25_0)
        return np.sum(2 * np.real(C * self.Ak * bracket)) / mu

    def allocation(self):
        """A1 allocation sum -sum pair C Ak[Li1/2 + f Li3/2 + h Li5/2]."""
        return -np.sum(2 * np.real(
            C * self.Ak * (self.Li05_0 + self.fk * self.Li15_0
                           + self.hk * self.Li25_0)))


def fit_abel(Fsub, lo, hi, deg=2):
    mm = MU_GRID[(MU_GRID >= lo) & (MU_GRID <= hi)]
    yy = Fsub[(MU_GRID >= lo) & (MU_GRID <= hi)]
    y = yy - Bp * np.sqrt(mm) - B2p * mm**1.5 - B3p * mm**2.5
    X = np.vstack([np.ones_like(mm)] + [mm**j for j in range(1, deg + 1)]).T
    coef, *_ = np.linalg.lstsq(X, y, rcond=None)
    resid = y - X @ coef
    return coef[0], float(np.sqrt(np.mean(resid**2))), coef


# ordinary / Cesaro m-sums for contrast (conditional convergence)
const_eps = -C * float(mp.zeta(0.5)) - d1 * C * float(mp.zeta(1.5))
eps_all = r_all[1:] - (C * m_all**-0.5 + C * d1 * m_all**-1.5)
print("\nordinary m-sum implied A1 (sum eps_m truncated + smooth tail):")
for MM in [2500, 20000, 100000]:
    tail = C * d2 * tail_pow(2.5, MM) + C * d3 * tail_pow(3.5, MM)
    print(f"  M={MM}: A1~{const_eps - (eps_all[:MM].sum() + tail):.6f}")
S_cum = np.cumsum(eps_all)
print(f"  Cesaro mean S[20000,100000] implied A1~"
      f"{const_eps - np.mean(S_cum[19999:100000]):.6f} (no tail corr)")
print(f"raw Abel (no peak subtraction) fit intercept: "
      f"{fit_abel(Fraw, 5e-5, 0.002, 2)[0]:.6f} "
      f"rms={fit_abel(Fraw, 5e-5, 0.002, 2)[1]:.2e}")

# P peaks |eps|<0.03, k<=1e7
ks, epss = [], []
for start in range(1, 10000001, 2000000):
    kk = np.arange(start, min(start + 2000000, 10000001), dtype=float)
    ee = BETA * kk - np.round(BETA * kk)
    mm = np.abs(ee) < 0.03
    ks.append(kk[mm])
    epss.append(ee[mm])
P = PeakSet(np.concatenate(ks), np.concatenate(epss))
log(f"P peaks |eps|<0.03 k<=1e7: {len(P.k)} allocation={P.allocation():.6f}")
dP = np.array([P.delta_over_mu(mu) for mu in MU_GRID])
Fsub = Fraw - dP
print("\nAbel + P-peak deviation subtraction:")
for lo, hi, deg in [(5e-5, 0.001, 2), (5e-5, 0.002, 2),
                    (1e-4, 0.005, 3), (2e-4, 0.005, 2)]:
    a1i, rms, coef = fit_abel(Fsub, lo, hi, deg)
    print(f"  mu {lo:g}..{hi:g} deg{deg}: A1={a1i:.6f} rms={rms:.2e} "
          f"a1coef={coef[1]:.3f}")
A1_base, rms_base, _ = fit_abel(Fsub, 5e-5, 0.002, 2)
assert rms_base < 1e-6 and abs(A1_base - A1_long) < 3e-5

# ultra peaks k>1e7, |eps|<2e-5, k<=2e8; eps in mpmath (float64 eps
# error ~1e-8 at k~1e8 is comparable to eps itself for these peaks)
mp.mp.dps = 50
beta_mp = mp.log(mp.mpf(3) / 2) / mp.log(2)
ks, epss = [], []
for start in range(10000001, 200000001, 5000000):
    kk = np.arange(start, min(start + 5000000, 200000001), dtype=float)
    ee = BETA * kk - np.round(BETA * kk)
    mm = (np.abs(ee) < 2e-5) & (ee != 0)
    ks.append(kk[mm])
k_ultra = np.concatenate(ks)
eps_ultra = np.array([float(beta_mp * int(k) - mp.nint(beta_mp * int(k)))
                      for k in k_ultra])
U = PeakSet(k_ultra, eps_ultra)
alloc_ultra = U.allocation()
dU = np.array([U.delta_over_mu(mu) for mu in MU_GRID])
FsubU = Fsub - dU
log(f"ultra peaks k in (1e7,2e8], |eps|<2e-5: {len(k_ultra)} "
    f"allocation sum={alloc_ultra:.6e}")
print("Abel + P + ultra deviation subtraction:")
fits_U = []
for lo, hi, deg in [(5e-5, 0.001, 2), (5e-5, 0.002, 2),
                    (1e-4, 0.005, 3), (2e-4, 0.005, 2)]:
    a1i, rms, coef = fit_abel(FsubU, lo, hi, deg)
    fits_U.append(a1i)
    print(f"  mu {lo:g}..{hi:g} deg{deg}: A1={a1i:.6f} rms={rms:.2e}")
A1_new = fits_U[1]
# ultra peak tail correction to extra5 long method (same bias)
T_ultra = np.sum(2 * np.real(C * U.Ak * s_tail_vec(U.lam, M_LONG, 0.5)))
print(f"ultra tail T (m>20000)={T_ultra:.6e}; A1_long corrected="
      f"{A1_long - T_ultra:.6f}")
assert abs(A1_new - (A1_long - T_ultra)) < 3e-5
# sensitivity: A0 perturbation, M truncation
for dA0 in [-1e-9, 1e-9]:
    Fpert = np.array([F_raw(mu, A0use=A0_long + dA0) for mu in MU_GRID]) - dP - dU
    print(f"  A0{dA0:+.0e}: A1={fit_abel(Fpert, 5e-5, 0.002, 2)[0]:.6f} "
          f"rms={fit_abel(Fpert, 5e-5, 0.002, 2)[1]:.2e}")
F_M20k = np.array([F_raw(mu, Muse=20000) for mu in MU_GRID]) - dP - dU
print(f"  M=20000 (mu>=2e-4 fit): A1={fit_abel(F_M20k, 2e-4, 0.002, 2)[0]:.6f}")

A1_err = 0.00002
c1_new = d1 - 1.5 * A1_new - math.pi * C**2
print(f"\nA1 = {A1_new:.6f} +- {A1_err:.6f} (systematic, numerical stability)")
print(f"c1 = d1 - 1.5*A1 - pi*C^2 = {c1_new:.6f} +- {1.5*A1_err:.6f}")
print(f"extra4 c1={c1_old:.6f} (diff {c1_new-c1_old:+.6f}); "
      f"c2_pred recomputed with A1_new: {c2_from_A2(A2_eff, A1_new):.3f}")
assert 3.63720 < A1_new < 3.63726
assert -10.60145 < c1_new < -10.60135

# ------------------------------------------------- R_n exact + Pi model + fits
t_n = np.zeros(N_TAU + 1)
t_n[0] = 1.0
for n in range(1, N_TAU + 1):
    t_n[n] = np.dot(r_all[1:n + 1], t_n[n - 1::-1]) / n
n_arr = np.arange(N_TAU + 1, dtype=float)
R_all = t_n * np.maximum(n_arr, 1) ** 1.5
rel_all = R_all / C_TAU - 1.0
log(f"R_20000={R_all[20000]:.9f} R_10000={R_all[10000]:.9f}")
assert abs(R_all[20000] - 2.435440943) < 1e-8

GRID = np.arange(500, N_TAU + 1, 25, dtype=float)


def pi_peaks(grid, Ak, lam, D, f_=None, g_=None):
    out = np.zeros(len(grid))
    for start in range(0, len(Ak), 5000):
        idx = np.arange(start, min(start + 5000, len(Ak)))
        E = np.exp(np.outer(grid, lam[idx]))
        coef = Ak[idx] * D[idx]
        out += np.sum(2 * np.real(E * coef[None, :]), axis=1)
        if f_ is not None:
            out += np.sum(2 * np.real(E * (coef * f_[idx])[None, :]),
                          axis=1) / grid
        if g_ is not None:
            out += np.sum(2 * np.real(E * (coef * g_[idx])[None, :]),
                          axis=1) / grid**2
    return out


p_best = (pi_peaks(GRID, Ak_star, lam_star, D_star, f_tau, g_tau)
          + pi_peaks(GRID, Ak_ex, lam_ex, D_ex))
log("Pi_best (extra5 saddle+f+g+extra) done")


def ftau_approx2(lam, Ak):
    """f^tau approx via A_*'(w_k) ~ -s1/(2 sqrt(lam_k)) - A1
    - (3/2) B sqrt(lam_k) (regular-part expansion at w_k)."""
    Aprime = -s1_coef / (2 * np.sqrt(lam)) - A1_new - 1.5 * B_coef * np.sqrt(lam)
    return FK + 1.5 * Aprime + 1.5 * C * Ak * zeta(0.5)


mask_rest = np.abs(f_tau) == 0
pi_ftau_add = (
    pi_peaks(GRID, Ak_star[mask_rest], lam_star[mask_rest],
             D_star[mask_rest],
             f_=ftau_approx2(lam_star[mask_rest], Ak_star[mask_rest]))
    - pi_peaks(GRID, Ak_star[mask_rest], lam_star[mask_rest],
               D_star[mask_rest])
    + pi_peaks(GRID, Ak_ex, lam_ex, D_ex,
               f_=ftau_approx2(lam_ex, Ak_ex))
    - pi_peaks(GRID, Ak_ex, lam_ex, D_ex))
p_improved = p_best + pi_ftau_add
log(f"f^tau S-rest+ext addition: rms={np.sqrt(np.mean(pi_ftau_add**2)):.3e} "
    f"mean(n>=10000)={np.mean(pi_ftau_add[GRID >= 10000]):.3e}")


def fit_R(p, lo, hi, c1fix=None, free_alpha=True, fix_c2=None,
          with_const=False):
    m = (GRID >= lo) & (GRID <= hi)
    gg = GRID[m]
    y = rel_all[gg.astype(int)].copy()
    pp = p[m]
    cols, names = [], []
    if with_const:
        cols.append(np.ones_like(gg))
        names.append('const')
    if c1fix is None:
        cols.append(1 / gg)
        names.append('c1')
    else:
        y = y - c1fix / gg
    if fix_c2 is None:
        cols.append(1 / gg**2)
        names.append('c2')
    else:
        y = y - fix_c2 / gg**2
    if free_alpha:
        cols.append(pp)
        names.append('alpha')
    else:
        y = y - pp
    if cols:
        X = np.vstack(cols).T
        coef, *_ = np.linalg.lstsq(X, y, rcond=None)
        resid = y - X @ coef
    else:
        coef, resid = np.array([]), y
    out = dict(zip(names, coef))
    out['rms'] = float(np.sqrt(np.mean(resid**2)))
    return out


WINDOWS = [(500, 5000), (1000, 20000), (3000, 20000), (10000, 20000)]
for label, p in [("extra5 Pi (saddle+f+g+extra)", p_best),
                 ("Pi + f^tau S-rest/ext (approx)", p_improved)]:
    print(f"\n=== R_n fits, {label} ===")
    print("window        free c1    free c2   rms      "
          "c2(c1_old) rms      c2(c1_new) rms      pred(c1_new,c2) rms")
    for lo, hi in WINDOWS:
        rfree = fit_R(p, lo, hi)
        rold = fit_R(p, lo, hi, c1fix=c1_old)
        rnew = fit_R(p, lo, hi, c1fix=c1_new)
        rpred = fit_R(p, lo, hi, c1fix=c1_new, free_alpha=False,
                      fix_c2=c2_pred)
        print(f"{lo:5d}..{hi:5d}  {rfree['c1']:.4f}  {rfree['c2']:8.2f}  "
              f"{rfree['rms']:.2e}  {rold['c2']:8.2f}  {rold['rms']:.2e}  "
              f"{rnew['c2']:8.2f}  {rnew['rms']:.2e}  {rpred['rms']:.2e}")

r_head = fit_R(p_improved, 10000, 20000, c1fix=c1_new, free_alpha=False,
               fix_c2=c2_pred)
assert r_head['rms'] < 6e-8
r_free_head = fit_R(p_improved, 10000, 20000)
assert abs(r_free_head['c1'] - c1_new) < 0.002
log(f"ALL CHECKS PASSED ({time.time()-T_START:.0f}s total)")
