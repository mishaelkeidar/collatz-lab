#!/usr/bin/env python3
"""
Track B extra7 (29 Dec 2026): consistent f^tau for ALL peaks and
scale-separated g^tau / c2.

State from extra6: Pr(tau>n) ~ C_tau rho^n n^-3/2 (1 + c1/n + Pi_n^tau
+ c2/n^2 + ...), c1 = -10.60140 +- 0.00003 (Abel summation, systematic),
c2 ~ 181.2 predicted (thr=0.005 allocation) supported only at +-6.
Limiting factor was f^tau/g^tau systematics of the near-lattice peak
model Pi_n^tau: f^tau/n was decomposition-based only for the top-200
peaks, approximate (smooth expansion) for S-rest + extended peaks, and
g^tau/n^2 was included only for the top-200 because a generic formula
for the rest double-counts against the smooth c2 (~-365/n^2).

This session:
1. f^tau consistent across ALL peaks.  Formal local-singularity algebra
   (extra3/4, extended here with f_k/h_k zeta terms and the A_k^2 term)
   gives, with A_* the regular part of A(w)=sum r_m w^m/m at the peak
   singularity w_k=e^{-lam_k},
       f_k^tau = f_k + (3/2) w_k A_*'(w_k)
                 + (3/2) C A_k [zeta(1/2)+f_k zeta(3/2)+h_k zeta(5/2)]
                 - pi C^2 A_k^2
               = f_k + (3/2) w_k A'(w_k) - pi C^2 A_k^2   (regularized).
   A'(w_k) is evaluated by the decomposition
       G(lam) = main'(w) + ES'(w) + sum_{j in S} C A_j^g
                Li_{1/2}(e^{lam_j^g-lam})/w + conjugate peaks,
   where ES is eps_m minus S-peak (Gaussian) part, truncated at
   m <= min(2500, max(300, 2.5/gamma_k)) as in extra4-6.
   For S peaks G(lam_k^*) is computed directly for all 4647 peaks
   (self-peak term subtracted exactly; validated against extra6's
   top-200 decomposition to 2e-14).  For extended peaks (153171)
   Delta(eps) = G(lam(eps)) - A'_smoothB(lam(eps)) is tabulated on a
   u=sign(eps)sqrt|eps| grid (8001 points, |eps|<=0.02) and
   interpolated; validated against direct G on 1000 sample extended
   peaks (amp-weighted interp error ~0.003 in A', vs ~0.4-0.5 for the
   extra6 smooth approximation).  G(eps) has narrow spikes at
   eps=eps_j (j in S); excluding near peaks from the grid sum makes
   interpolation worse, not better (checked).
   Result: per-peak f errors of the old approximation are large
   (rms ~2.2), but they cancel in aggregate Pi: S-direct vs approx
   changes Pi by rms 6e-9, extended tabulated vs approx by 3.4e-10.
   f^tau systematics are therefore NOT the limiting factor at the
   1e-8 level.  Ultra peaks (k>1e7, |eps|<2e-5) lead+f and omitted
   extended peaks (amp500 in [1e-9,1e-8]) each contribute ~1e-8 rms
   to Pi; ultra lead+f is included in the final model.

2. g^tau with scale separation.  g_k^tau (same local algebra, A_*''
   from smooth series or direct decomposition H(lam); the two differ
   hugely per peak but change Pi by only 5.4e-8 rms and fits not at
   all) is included for peaks with |lam_k|>thr, paired with
   c2_pred(thr) from A2_eff(thr) (extra4 allocation add-back, A1 Abel).
   Findings: thr>=0.002 excludes k=665 (|lam|=0.00104) and fits badly;
   thr=0.001..0.0002 includes it and fits well (free rms 7.6e-8 /
   4.2e-8 / 2.4e-8 in 1000../3000../10000..20000 at thr=0.0005);
   thr=0 (all peaks) gives a g component with mean equivalent
   c2 = +374 (n>=10000), dominated by unresolved ultra peaks
   (k=190537 alloc2=-73.07 alone), fitted c2 shifts to -183, and
   c2_pred(thr=0)=-87.0 (S allocations only) does not compensate.
   Per peak the dominant g term ~ lam_k^-3/2 and the allocation
   alloc2_k ~ (-lam_k)^-3/2 differ by a phase +-i, so g inclusion
   cannot be compensated by the c2 allocation; unresolved peaks
   (|lam_k| n <~ 1) need a uniform expansion, not lead+f+g+alloc.
   No single fixed thr pairing (g_thr, c2_pred(thr)) is consistent
   across windows: c2_pred(0.005)=181.25 matches local c2 at
   n~1000-3000, c2_pred(0.0005)=187.16 matches n~10000-20000, and
   fitted c2 (c1 fixed Abel) drifts 180.4 -> 182.6 -> 186.8 across
   windows 1000../3000../10000..20000.  A phenomenological step
   allocation threshold thr_eff=5/n (c2_eff(n) from alloc2 add-back
   with |lam_k|>5/n, g fixed at thr=0.0005) improves mid-window
   residual but is not derived; the transition weight W(n|lam_k|)
   remains to be derived from a uniform (convolution/Hankel)
   expansion for small-|lam| peaks.

3. c2 support: as a single number over n<=20000, c2 is supported only
   at the +-6 level around 181 (fitted range 180-187 depending on
   window); scale-resolved, c2_eff(n) rises from ~180 at n~1000 to
   ~187 at n~15000, bracketed by the formal thr predictions.
   c1 free in the final model: -10.6010/-10.6007/-10.6012 in
   1000../3000../10000..20000, consistent with Abel -10.60140.

Almost-all framing only: Prob(tau>n)>0 for all n; nothing here rules
out a single divergent orbit, and there is no proof of Collatz.
Spitzer identity and Bahadur-Rao/conditional local limit are cited
(extra3), not reproved.  Singularity/peak algebra is formal;
uncertainties are systematic-numerical, not rigorous bounds.
Exact data: r_m (tilted representation, extra5) to m=20000 and
R_n by Spitzer renewal to n=20000.
"""

import math
import time
from math import comb

import mpmath as mp
import numpy as np
from scipy.signal import lfilter
from scipy.special import gammaln, wofz, zeta

BETA = math.log2(1.5)
LN2 = math.log(2.0)
T_START = time.time()
N_R = 20000
A1_ABEL = 3.637231          # extra6, systematic +-0.000020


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
C = 1.0 / (A_TILT * math.sqrt(2.0 * math.pi * sig2))
log(f"kappa0={K0:.12f} rho={RHO:.12f} a={a:.9f} C_BR={C:.9f}")
assert abs(mus - BETA * muU) < 1e-12

# ------------------------------------------------- cumulants + Edgeworth d_j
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
assert abs(d1 + 3.477405036) < 1e-9 and abs(d2 - 35.338870685) < 1e-9
s1_coef = -2.0 * math.sqrt(math.pi) * C
B_coef = math.sqrt(math.pi) * C * (-0.5 + 4 * d1 / 3)
B2_coef = C * math.sqrt(math.pi) * (-13.0 / 48 + d1 - 8 * d2 / 15)
C1_NEW = d1 - 1.5 * A1_ABEL - math.pi * C**2
log(f"d1={d1:.9f} d2={d2:.9f} d3={d3:.6f} s1={s1_coef:.6f} "
    f"B={B_coef:.6f} B2={B2_coef:.6f}")
log(f"c1 fixed (Abel A1={A1_ABEL}): c1={C1_NEW:.6f}")
assert abs(C1_NEW + 10.60140) < 5e-6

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


for m_chk in [1, 100, 20000]:
    v0, v1 = r_m_fast(m_chk, 8.0, 60.0), r_m_fast(m_chk, 11.0, 100.0)
    assert abs(v1 - v0) / v0 < 1e-12, (m_chk, v0, v1)
r_all = np.zeros(N_R + 1)
for m in range(1, N_R + 1):
    r_all[m] = r_m_fast(m)
assert np.all(np.isfinite(r_all[1:]))
log(f"r_m exact to m={N_R}")

# ------------------------------------------------- peak machinery (extra5/6)
_LI = {}


def li_vec(s, mu):
    """Li_s(e^-mu) = Gamma(1-s) mu^{s-1} + sum_j zeta(s-j)(-mu)^j/j!"""
    if s not in _LI:
        _LI[s] = ([float(mp.zeta(s - j)) for j in range(25)],
                  float(mp.gamma(1 - s)))
    coeff, gam = _LI[s]
    mu = np.asarray(mu, dtype=complex)
    total = gam * mu ** (s - 1)
    term = np.ones_like(mu)
    for j, zv in enumerate(coeff):
        if j > 0:
            term = term * (-mu) / j
        total = total + zv * term
    return total


def saddle_eps(eps):
    """Exact saddle lam^*(eps), delta(eps), g''(eps), wU, ws.
    lam^*/delta depend only on eps_k = beta k - round(beta k)."""
    eps = np.asarray(eps, dtype=float)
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
    """Saddle (Laplace) coefficients f_k, h_k of peak k in r_m.
    At theta=0: f=d1, h=d2 (asserted)."""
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
    h = np.zeros_like(np.asarray(theta, dtype=complex))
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


def build_peaks(k_list, eps_list):
    lam, delta, g2, wU_, ws_ = saddle_eps(eps_list)
    theta = 2 * np.pi * np.asarray(k_list, dtype=float) + delta
    Ak = (a / (a + 1j * theta)) * (sig / np.sqrt(-g2))
    fk, hk = fk_hk(theta, wU_, ws_)
    return lam, Ak, fk, hk


def tail_pow(s, M):
    return M ** (1 - s) / (s - 1) - 0.5 * M**-s + s / 12.0 * M ** (-s - 1)


def s_tail_vec(lam, M, p):
    z = -lam * M
    w = np.sqrt(z)
    G05 = np.sqrt(np.pi) * np.exp(-w**2) * wofz(1j * w)
    if p == 0.5:
        integ = (-lam) ** -0.5 * G05
    elif p == 1.5:
        integ = (-lam) ** 0.5 * (2 * z**-0.5 * np.exp(-z) - 2 * G05)
    fM = M**-p * np.exp(lam * M)
    return integ - 0.5 * fM - (lam - p / M) * fM / 12.0


# S peaks (extra4/5 selection)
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
    return Ak, lam


Ak_all, lam_all = peak_params_gauss(200000)
sel = np.where((np.real(lam_all) > -0.02)
               & (np.abs(2 * Ak_all) * np.exp(np.real(lam_all) * 500) > 2e-7))[0]
k_sel = (sel + 1).astype(float)
eps_sel = BETA * k_sel - np.round(BETA * k_sel)
lam_star, Ak_star, fk_star, hk_star = build_peaks(k_sel, eps_sel)
Ak_g, lam_g = Ak_all[sel], lam_all[sel]
log(f"S peaks: {len(sel)} k={int(k_sel.min())}..{int(k_sel.max())} "
    f"eps in [{eps_sel.min():.5f},{eps_sel.max():.5f}]")
A0_old = np.sum(r_all[1:M_SER + 1] / m_ser) + C * (
    tail_pow(1.5, M_SER) + d1 * tail_pow(2.5, M_SER))

# epsS_m = eps_m - S-peak (Gaussian) part; A2_smooth / A2_eff(thr)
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
alloc2_S = 2 * np.real(0.5 * C * Ak_g
                       * (li_vec(-0.5, -lam_g) - li_vec(0.5, -lam_g)))


def A2_eff_of_thr(thr):
    return A2_smooth + alloc2_S[np.abs(lam_g) > thr].sum()


def c2_from_A2(A2, A1):
    coeff3 = 0.25 - 2 * d1 / 3 + A1 + 2 * math.pi * C**2 / 3
    coeff5 = (13.0 / 96 - d1 / 2 + 4 * d2 / 15 + A2
              + A1 * (0.25 - 2 * d1 / 3)
              + math.pi * C**2 * (0.5 - 4 * d1 / 3)
              + A1**2 / 2 + 2 * math.pi * C**2 * A1 / 3
              + 2 * math.pi**2 * C**4 / 15)
    return 25.0 / 128 - 45.0 / 16 * coeff3 + 15.0 / 4 * coeff5


def c2_pred_of_thr(thr):
    return c2_from_A2(A2_eff_of_thr(thr), A1_ABEL)


print("\nA2_eff(thr) / c2_pred(thr), A1 Abel:")
for thr in [0.02, 0.01, 0.005, 0.003, 0.002, 0.001, 0.0005, 0.0002, 0.0]:
    print(f"  thr={thr:g}: A2_eff={A2_eff_of_thr(thr):.6f} "
          f"c2_pred={c2_pred_of_thr(thr):.3f}")
print(f"  A2_smooth={A2_smooth:.6f} c2_smooth={c2_from_A2(A2_smooth, A1_ABEL):.3f}")
assert abs(c2_pred_of_thr(0.005) - 181.248) < 0.01
assert abs(c2_pred_of_thr(0.0005) - 187.160) < 0.01


def D_analytic(lam_vals):
    lam_vals = np.asarray(lam_vals)
    main_li = C * li_vec(1.5, lam_vals) + C * d1 * li_vec(2.5, lam_vals)
    gamma = -np.real(lam_vals)
    Mk = np.minimum(M_SER,
                    np.maximum(200, (2.5 / np.maximum(gamma, 1e-12)).astype(int)))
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

# extended peaks 200000<k<=1e7, amp500>1e-8 (extra5); D(eps) tabulated
u_dgrid = np.linspace(-math.sqrt(0.02), math.sqrt(0.02), 4001)
eps_dgrid = np.sign(u_dgrid) * u_dgrid**2
lam_dgrid, _, _, _, _ = saddle_eps(eps_dgrid)
D_dgrid = D_analytic(lam_dgrid)


def D_interp(eps):
    u = np.sign(eps) * np.sqrt(np.abs(eps))
    return (np.interp(u, u_dgrid, D_dgrid.real)
            + 1j * np.interp(u, u_dgrid, D_dgrid.imag))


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
log(f"extended peaks: {len(k_ex)} eps in [{eps_ex.min():.6f},{eps_ex.max():.6f}]")

# A0 / C_tau (extra5/6) and exact R_n by Spitzer renewal (cited identity)
Ak_all_pk = np.concatenate([Ak_star, Ak_ex])
lam_all_pk = np.concatenate([lam_star, lam_ex])
m_long = np.arange(1, N_R + 1, dtype=float)
A0_long = (np.sum(r_all[1:N_R + 1] / m_long)
           + C * (tail_pow(1.5, N_R) + d1 * tail_pow(2.5, N_R)
                  + d2 * tail_pow(3.5, N_R) + d3 * tail_pow(4.5, N_R))
           + np.sum(2 * np.real(C * Ak_all_pk
                                * s_tail_vec(lam_all_pk, N_R, 1.5))))
C_TAU = C * math.exp(A0_long)
log(f"A0={A0_long:.12f} C_tau={C_TAU:.12f}")
assert abs(C_TAU - 2.436706978) < 2e-9
t_n = np.zeros(N_R + 1)
t_n[0] = 1.0
for n in range(1, N_R + 1):
    t_n[n] = np.dot(r_all[1:n + 1], t_n[n - 1::-1]) / n
n_arr = np.arange(N_R + 1, dtype=float)
R_all = t_n * np.maximum(n_arr, 1) ** 1.5
rel_all = R_all / C_TAU - 1.0
log(f"R_20000={R_all[20000]:.9f} R_10000={R_all[10000]:.9f}")
assert abs(R_all[20000] - 2.435440943) < 1e-8
GRID = np.arange(500, N_R + 1, 25, dtype=float)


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


def fit_R(p, lo, hi, c1fix=None, free_alpha=True, fix_c2=None,
          with_const=False, with_c3=False):
    m = (GRID >= lo) & (GRID <= hi)
    gg = GRID[m]
    y = rel_all[gg.astype(int)].copy()
    pp = p[m]
    cols, names = [], []
    if with_const:
        cols.append(np.ones_like(gg)); names.append('const')
    if c1fix is None:
        cols.append(1 / gg); names.append('c1')
    else:
        y = y - c1fix / gg
    if fix_c2 is None:
        cols.append(1 / gg**2); names.append('c2')
    else:
        y = y - fix_c2 / gg**2
    if with_c3:
        cols.append(1 / gg**3); names.append('c3')
    if free_alpha:
        cols.append(pp); names.append('alpha')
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


WINDOWS = [(500, 5000), (1000, 20000), (3000, 20000),
           (5000, 20000), (10000, 20000)]


def report(label, p, c2pred=None):
    print(f"\n=== {label} ===")
    print("window        free c1    free c2   alpha    rms      "
          "c2(c1new) rms      pred rms")
    for lo_, hi_ in WINDOWS:
        rf = fit_R(p, lo_, hi_)
        rn = fit_R(p, lo_, hi_, c1fix=C1_NEW)
        rp = (fit_R(p, lo_, hi_, c1fix=C1_NEW, free_alpha=False,
                    fix_c2=c2pred) if c2pred is not None
              else {'rms': float('nan')})
        print(f"{lo_:5d}..{hi_:5d}  {rf['c1']:.4f}  {rf['c2']:8.2f}  "
              f"{rf['alpha']:.5f}  {rf['rms']:.2e}  {rn['c2']:8.2f}  "
              f"{rn['rms']:.2e}  {rp['rms']:.2e}")


# ------------------------------------------------- G(lam) = A'(w) decomposition
# Peak sum via Li_{1/2}(e^-mu)=sqrt(pi) mu^-1/2 + sum_{p<=J} zeta(1/2-p)
# (-mu)^p/p! ; polynomial part by moments of S peaks.  J=12 gives
# <2e-11 vs mpmath polylog for |mu|<=0.8 (checked in exploration).
J_SER = 12
zeta_half = [float(mp.zeta(0.5 - j)) for j in range(J_SER + 1)]
zeta_mhalf = [float(mp.zeta(-0.5 - j)) for j in range(J_SER + 1)]
Sq = np.array([np.sum(Ak_g * lam_g**q) for q in range(J_SER + 1)])
Sq_conj = np.array([np.sum(np.conj(Ak_g) * np.conj(lam_g)**q)
                    for q in range(J_SER + 1)])


def _poly_moments(lam, Sq_, coeffs):
    out = np.zeros_like(lam)
    for p in range(J_SER + 1):
        s = np.zeros_like(lam)
        for q in range(p + 1):
            s = s + comb(p, q) * lam**(p - q) * (-1)**q * Sq_[q]
        out = out + coeffs[p] * (-1)**p / math.factorial(p) * s
    return out


def G_fast(lam_vals, excl_lam=None, chunk=256):
    """A'(w), w=e^-lam, decomposition main+ES+S peaks+conj (see docstring).
    excl_lam: optionally drop S peaks with |lam-lam_j|<excl_lam from the
    singular sum (spike-regularization test; poly part unchanged, O(A_j))."""
    lam_vals = np.asarray(lam_vals, dtype=complex)
    out = np.empty_like(lam_vals)
    for s in range(0, len(lam_vals), chunk):
        lv = lam_vals[s:s + chunk]
        w = np.exp(-lv)
        main = (C * li_vec(0.5, lv) + C * d1 * li_vec(1.5, lv)) / w
        gamma = -np.real(lv)
        Mk = np.minimum(M_SER, np.maximum(
            300, (2.5 / np.maximum(gamma, 1e-12)).astype(int)))
        Mmax = int(Mk.max())
        E = np.exp(-np.outer(m_ser[:Mmax] - 1, lv))
        mask = m_ser[:Mmax, None] <= Mk[None, :]
        es = epsS_m[:Mmax] @ (E * mask)
        mu = lv[:, None] - lam_g[None, :]
        mu2 = lv[:, None] - np.conj(lam_g)[None, :]
        if excl_lam is None:
            sing = np.sum(Ak_g[None, :] / np.sqrt(mu), axis=1)
            sing2 = np.sum(np.conj(Ak_g)[None, :] / np.sqrt(mu2), axis=1)
        else:
            m1 = np.abs(mu) < excl_lam
            m2 = np.abs(mu2) < excl_lam
            sing = np.sum(np.where(m1, 0, Ak_g[None, :]
                                   / np.sqrt(np.where(m1, 1, mu))), axis=1)
            sing2 = np.sum(np.where(m2, 0, np.conj(Ak_g)[None, :]
                                    / np.sqrt(np.where(m2, 1, mu2))), axis=1)
        pk = C * (math.sqrt(math.pi) * sing
                  + _poly_moments(lv, Sq, zeta_half)) / w
        pk2 = C * (math.sqrt(math.pi) * sing2
                   + _poly_moments(lv, Sq_conj, zeta_half)) / w
        out[s:s + chunk] = main + es + pk + pk2
    return out


def H_fast(lam_vals, chunk=256):
    """A''(w) decomposition, same background as G_fast."""
    lam_vals = np.asarray(lam_vals, dtype=complex)
    out = np.empty_like(lam_vals)
    coeffs_h = [zeta_mhalf[p] - zeta_half[p] for p in range(J_SER + 1)]
    for s in range(0, len(lam_vals), chunk):
        lv = lam_vals[s:s + chunk]
        w = np.exp(-lv)
        main = ((C * li_vec(-0.5, lv) + C * d1 * li_vec(0.5, lv))
                - (C * li_vec(0.5, lv) + C * d1 * li_vec(1.5, lv))) / w**2
        gamma = -np.real(lv)
        Mk = np.minimum(M_SER, np.maximum(
            300, (2.5 / np.maximum(gamma, 1e-12)).astype(int)))
        Mmax = int(Mk.max())
        E = np.exp(-np.outer(m_ser[:Mmax] - 2, lv))
        mask = m_ser[:Mmax, None] <= Mk[None, :]
        es = (epsS_m[:Mmax] * (m_ser[:Mmax] - 1)) @ (E * mask)
        mu = lv[:, None] - lam_g[None, :]
        mu2 = lv[:, None] - np.conj(lam_g)[None, :]
        sing = np.sum(Ak_g[None, :] * (0.5 * math.sqrt(math.pi) / mu**1.5
                                       - math.sqrt(math.pi) / np.sqrt(mu)),
                      axis=1)
        sing2 = np.sum(np.conj(Ak_g)[None, :]
                       * (0.5 * math.sqrt(math.pi) / mu2**1.5
                          - math.sqrt(math.pi) / np.sqrt(mu2)), axis=1)
        pk = C * (sing + _poly_moments(lv, Sq, coeffs_h)) / w**2
        pk2 = C * (sing2 + _poly_moments(lv, Sq_conj, coeffs_h)) / w**2
        out[s:s + chunk] = main + es + pk + pk2
    return out


def Aprime_smoothB(lam):
    """Smooth-expansion A'(w_k): -s1/(2 sqrt t)-A1-(3/2)B sqrt t, t=1-w_k."""
    t = 1 - np.exp(-lam)
    return -s1_coef / (2 * np.sqrt(t)) - A1_ABEL - 1.5 * B_coef * np.sqrt(t)


def Aprime_approx2(lam):
    """extra6 approximation (lam instead of t)."""
    return -s1_coef / (2 * np.sqrt(lam)) - A1_ABEL - 1.5 * B_coef * np.sqrt(lam)


def f_from_Aprime_star(Aprime, lam, Ak, fk, hk):
    w = np.exp(-lam)
    return (fk + 1.5 * w * Aprime
            + 1.5 * C * Ak * (zeta(0.5) + fk * zeta(1.5) + hk * zeta(2.5))
            - math.pi * C**2 * Ak**2)


def f_from_G(G, lam, Ak, fk):
    return fk + 1.5 * np.exp(-lam) * G - math.pi * C**2 * Ak**2


# validate G_fast against extra6 direct decomposition (top-200 formula)
amp500_S = np.abs(2 * Ak_star) * np.exp(np.real(lam_star) * 500)
order_amp = np.argsort(-amp500_S)
top = order_amp[:200]
mask_top = np.zeros(len(sel), bool)
mask_top[top] = True
Aprime_extra6 = {}
for idx in top[:50]:
    lk = lam_star[idx]
    wk = np.exp(-lk)
    Mk = int(min(M_SER, max(300, 2.5 / max(-lk.real, 1e-12))))
    main_prime = (C * li_vec(0.5, np.array([lk]))[0]
                  + C * d1 * li_vec(1.5, np.array([lk]))[0]) / wk
    ES_prime = np.sum(epsS_m[:Mk] * np.exp(-lk * (m_ser[:Mk] - 1)))
    mu_ = lk - lam_g.copy()
    term = C * Ak_g * li_vec(0.5, mu_)
    term[idx] = 0.0
    peak_prime = np.sum(term) / wk
    peak_prime += np.sum(C * np.conj(Ak_g)
                         * li_vec(0.5, lk - np.conj(lam_g))) / wk
    Aprime_extra6[idx] = main_prime + ES_prime + peak_prime
G_S = G_fast(lam_star)
w_S = np.exp(-lam_star)
self_term = C * Ak_g * li_vec(0.5, lam_star - lam_g) / w_S
Aprime_S = G_S - self_term
diff_val = max(abs(Aprime_S[idx] - Aprime_extra6[idx]) for idx in top[:50])
log(f"G_fast validation vs extra6 decomposition (50 peaks): "
    f"max diff {diff_val:.2e}")
assert diff_val < 1e-10
f_S_direct = f_from_Aprime_star(Aprime_S, lam_star, Ak_star, fk_star, hk_star)
f_S_approx = 0.3709 + 1.5 * Aprime_approx2(lam_star) \
    + 1.5 * C * Ak_star * zeta(0.5)
print(f"f_S direct vs extra6-approx: rms diff "
      f"{np.sqrt(np.mean(np.abs(f_S_direct-f_S_approx)**2)):.3f}, "
      f"amp500-weighted {np.sqrt(np.average(np.abs(f_S_direct-f_S_approx)**2, weights=amp500_S)):.3f}")
for kk in [53, 306, 665, 15601, 190537]:
    i = np.where(k_sel == kk)[0][0]
    print(f"  k={kk}: eps={eps_sel[i]:.3e} |lam|={abs(lam_star[i]):.3e} "
          f"amp500={amp500_S[i]:.3e} f_direct={f_S_direct[i]:.4f} "
          f"f_approx={f_S_approx[i]:.4f} alloc2={alloc2_S[i]:.4f}")

# tabulate Delta(eps)=G(lam(eps))-smoothB(lam(eps)) on u grid
def build_Delta_grid(Ngrid, excl_lam=None):
    u = np.linspace(-math.sqrt(0.02), math.sqrt(0.02), Ngrid)
    eps_g = np.sign(u) * u**2
    lam_gg, _, _, _, _ = saddle_eps(eps_g)
    with np.errstate(divide='ignore', invalid='ignore'):
        Delta = G_fast(lam_gg, excl_lam=excl_lam) - Aprime_smoothB(lam_gg)
    mid = Ngrid // 2
    if Ngrid % 2 == 1:
        Delta[mid] = 0.5 * (Delta[mid - 1] + Delta[mid + 1])
    assert np.all(np.isfinite(Delta))
    return u, Delta


def G_interp(eps, lam, u, Delta):
    uu = np.sign(eps) * np.sqrt(np.abs(eps))
    Di = np.interp(uu, u, Delta.real) + 1j * np.interp(uu, u, Delta.imag)
    return Aprime_smoothB(lam) + Di


# sample validation: direct G vs tabulated vs approx2, extended peaks
amp_ex_1000 = np.abs(2 * Ak_ex) * np.exp(np.real(lam_ex) * 1000)
samp_top = np.argsort(-amp_ex_1000)[:500]
rng = np.random.default_rng(2)
samp_rand = rng.choice(len(k_ex), 500, replace=False)
samp = np.concatenate([samp_top, samp_rand])
G_samp_direct = G_fast(lam_ex[samp])
wgt_samp = np.abs(2 * Ak_ex[samp]) * np.exp(np.real(lam_ex[samp]) * 5000)
for Ngrid, excl in [(4001, None), (4001, 5e-4), (8001, None)]:
    u_g, Delta_g = build_Delta_grid(Ngrid, excl)
    err = G_interp(eps_ex[samp], lam_ex[samp], u_g, Delta_g) - G_samp_direct
    print(f"Delta grid N={Ngrid} excl={excl}: interp err rms="
          f"{np.sqrt(np.mean(np.abs(err)**2)):.4f} amp5000-wtd="
          f"{np.sqrt(np.average(np.abs(err)**2, weights=wgt_samp)):.4f} "
          f"max={np.max(np.abs(err)):.3f} | Delta rms="
          f"{np.sqrt(np.mean(np.abs(Delta_g)**2)):.3f} max={np.max(np.abs(Delta_g)):.3f}")
    if Ngrid == 8001:
        u_tab, Delta_tab = u_g, Delta_g
        err_tab = err
err_approx = Aprime_approx2(lam_ex[samp]) - G_samp_direct
print(f"approx2 err on same sample: rms={np.sqrt(np.mean(np.abs(err_approx)**2)):.4f} "
      f"amp5000-wtd={np.sqrt(np.average(np.abs(err_approx)**2, weights=wgt_samp)):.4f}")
assert np.sqrt(np.average(np.abs(err_tab)**2, weights=wgt_samp)) < 0.01
assert (np.sqrt(np.average(np.abs(err_approx)**2, weights=wgt_samp))
        > 10 * np.sqrt(np.average(np.abs(err_tab)**2, weights=wgt_samp)))
log("Delta(eps) tabulation validated")

G_ex_tab = G_interp(eps_ex, lam_ex, u_tab, Delta_tab)
f_ex_tab = f_from_G(G_ex_tab, lam_ex, Ak_ex, fk_ex)
f_ex_approx = 0.3709 + 1.5 * Aprime_approx2(lam_ex) \
    + 1.5 * C * Ak_ex * zeta(0.5)

# ultra peaks k>1e7, |eps|<2e-5, k<=2e8 (extra6 set); eps in mpmath
mp.mp.dps = 50
beta_mp = mp.log(mp.mpf(3) / 2) / mp.log(2)
ks = []
for start in range(10000001, 200000001, 5000000):
    kk = np.arange(start, min(start + 5000000, 200000001), dtype=float)
    ee = BETA * kk - np.round(BETA * kk)
    mm = (np.abs(ee) < 2e-5) & (ee != 0)
    ks.append(kk[mm])
k_ultra = np.concatenate(ks)
eps_ultra = np.array([float(beta_mp * int(k) - mp.nint(beta_mp * int(k)))
                      for k in k_ultra])
lam_u, Ak_u, fk_u, hk_u = build_peaks(k_ultra, eps_ultra)
D_u = D_interp(eps_ultra)
f_u_tab = f_from_G(G_interp(eps_ultra, lam_u, u_tab, Delta_tab),
                   lam_u, Ak_u, fk_u)
log(f"ultra peaks: {len(k_ultra)}")

# ------------------------------------------------- g^tau formulas
def Att_smooth(lam, A2v):
    t = 1 - np.exp(-lam)
    return (-s1_coef / (4 * t**1.5) + 3 * B_coef / (4 * np.sqrt(t))
            + 2 * A2v + 15 * B2_coef * np.sqrt(t) / 4)


def g_from_a1a2(a1, a2, Ak, fk, hk):
    coeff3 = 0.25 - 2 * fk / 3 + a1 + 2 * math.pi * C**2 * Ak**2 / 3
    coeff5 = (13 / 96 - fk / 2 + 4 * hk / 15 + a2
              + a1 * (0.25 - 2 * fk / 3) + a1**2 / 2
              + math.pi * C**2 * Ak**2 * (0.5 - 4 * fk / 3)
              + 2 * math.pi * C**2 * Ak**2 * a1 / 3
              + 2 * math.pi**2 * C**4 * Ak**4 / 15)
    return 25 / 128 - 45 / 16 * coeff3 + 15 / 4 * coeff5


def a1_a2_smoothAtt(lam, Ak, fk, hk, Aprime, A2v):
    w = np.exp(-lam)
    a1 = -w * Aprime - C * Ak * (zeta(0.5) + fk * zeta(1.5)
                                 + hk * zeta(2.5))
    a2 = (0.5 * w**2 * Att_smooth(lam, A2v)
          + C * Ak * ((zeta(-0.5) - zeta(0.5)) / 2
                      + fk * (zeta(0.5) - zeta(1.5)) / 2
                      + hk * (zeta(1.5) - zeta(2.5)) / 2))
    return a1, a2


A2v_ref = A2_eff_of_thr(0.005)
a1_S, a2_S_smooth = a1_a2_smoothAtt(lam_star, Ak_star, fk_star, hk_star,
                                    Aprime_S, A2v_ref)
g_S_smooth = g_from_a1a2(a1_S, a2_S_smooth, Ak_star, fk_star, hk_star)
Aprime_ex_approx = Aprime_approx2(lam_ex) \
    - C * Ak_ex * zeta(0.5) / np.exp(-lam_ex)
a1_ex, a2_ex = a1_a2_smoothAtt(lam_ex, Ak_ex, fk_ex, hk_ex,
                               Aprime_ex_approx, A2v_ref)
g_ex_smooth = g_from_a1a2(a1_ex, a2_ex, Ak_ex, fk_ex, hk_ex)
# direct-H g for S peaks (self term subtracted)
H_S_raw = H_fast(lam_star)
mu_self = lam_star - lam_g
self_H = C * Ak_g * (li_vec(-0.5, mu_self)
                     - li_vec(0.5, mu_self)) / w_S**2
H_S_star = H_S_raw - self_H
a2_S_direct = (0.5 * w_S**2 * H_S_star
               + C * Ak_star * ((zeta(-0.5) - zeta(0.5)) / 2
                                + fk_star * (zeta(0.5) - zeta(1.5)) / 2
                                + hk_star * (zeta(1.5) - zeta(2.5)) / 2))
g_S_directH = g_from_a1a2(a1_S, a2_S_direct, Ak_star, fk_star, hk_star)
print(f"g_S directH vs smoothH: rms diff "
      f"{np.sqrt(np.mean(np.abs(g_S_directH-g_S_smooth)**2)):.1f} "
      f"(per-peak; aggregate Pi diff below)")

# ------------------------------------------------- Pi components
p_lead_S = pi_peaks(GRID, Ak_star, lam_star, D_star)
p_lead_ex = pi_peaks(GRID, Ak_ex, lam_ex, D_ex)
p_f_S_direct = pi_peaks(GRID, Ak_star, lam_star, D_star,
                        f_=f_S_direct) - p_lead_S
p_f_S_approx = pi_peaks(GRID, Ak_star, lam_star, D_star,
                        f_=f_S_approx) - p_lead_S
p_f_ex_tab = pi_peaks(GRID, Ak_ex, lam_ex, D_ex, f_=f_ex_tab) - p_lead_ex
p_f_ex_approx = pi_peaks(GRID, Ak_ex, lam_ex, D_ex,
                         f_=f_ex_approx) - p_lead_ex
p_ultra = pi_peaks(GRID, Ak_u, lam_u, D_u, f_=f_u_tab)
rest = ~mask_top
p_f_rest_direct = (pi_peaks(GRID, Ak_star[rest], lam_star[rest],
                            D_star[rest], f_=f_S_direct[rest])
                   - pi_peaks(GRID, Ak_star[rest], lam_star[rest],
                              D_star[rest]))
p_f_rest_approx = (pi_peaks(GRID, Ak_star[rest], lam_star[rest],
                            D_star[rest], f_=f_S_approx[rest])
                   - pi_peaks(GRID, Ak_star[rest], lam_star[rest],
                              D_star[rest]))
print(f"\nPi f-component differences (rms over grid): "
      f"S all direct-approx {np.sqrt(np.mean((p_f_S_direct-p_f_S_approx)**2)):.3e} "
      f"(dominated by top-200 at low n, already direct in extra6), "
      f"S-rest direct-approx {np.sqrt(np.mean((p_f_rest_direct-p_f_rest_approx)**2)):.3e}, "
      f"ex tab-approx {np.sqrt(np.mean((p_f_ex_tab-p_f_ex_approx)**2)):.3e}, "
      f"ultra lead+f rms {np.sqrt(np.mean(p_ultra**2)):.3e}")
assert np.sqrt(np.mean((p_f_rest_direct - p_f_rest_approx)**2)) < 5e-8
assert np.sqrt(np.mean((p_f_ex_tab - p_f_ex_approx)**2)) < 5e-9
base = p_lead_S + p_lead_ex + p_f_S_direct + p_f_ex_tab + p_ultra
log("Pi base (lead+f all peaks + ultra) done")

# omitted extended peaks amp500 in [1e-9,1e-8]: size check only
k_om_list, eps_om_list = [], []
for start in range(200001, 10000001, 2000000):
    kk = np.arange(start, min(start + 2000000, 10000001), dtype=float)
    ee = BETA * kk - np.round(BETA * kk)
    amp = 0.1156 / kk * np.exp(-30.17 * ee**2 * 500)
    mm = (amp > 1e-9) & (amp <= 1e-8)
    k_om_list.append(kk[mm])
    eps_om_list.append(ee[mm])
k_om = np.concatenate(k_om_list)
eps_om = np.concatenate(eps_om_list)
lam_om, Ak_om, _, _ = build_peaks(k_om, eps_om)
p_om = pi_peaks(GRID, Ak_om, lam_om, D_interp(eps_om))
print(f"omitted ex (amp500 1e-9..1e-8, n={len(k_om)}): Pi lead rms "
      f"{np.sqrt(np.mean(p_om**2)):.3e}")
assert np.sqrt(np.mean(p_om**2)) < 2e-8

# g components binned by |lam| threshold (one pass each S / ex)
THRS = [0.02, 0.01, 0.005, 0.003, 0.002, 0.001, 0.0005, 0.0002, 0.0]


def pi_g_binned(Ak, lam, D, g_):
    alam = np.abs(lam)
    bid = np.sum(alam[:, None] <= np.array(THRS)[None, :], axis=1)
    bin_comp = np.zeros((len(THRS), len(GRID)))
    for start in range(0, len(Ak), 5000):
        idx = np.arange(start, min(start + 5000, len(Ak)))
        E = np.exp(np.outer(GRID, lam[idx]))
        coef = Ak[idx] * D[idx] * g_[idx]
        term = 2 * np.real(E * coef[None, :]) / GRID[:, None]**2
        for b in range(len(THRS)):
            m = bid[idx] == b
            if np.any(m):
                bin_comp[b] += np.sum(term[:, m], axis=1)
    return np.cumsum(bin_comp, axis=0)   # cum[i] = |lam| > THRS[i]


cumS = pi_g_binned(Ak_star, lam_star, D_star, g_S_smooth)
cumE = pi_g_binned(Ak_ex, lam_ex, D_ex, g_ex_smooth)
# binning validation
m_chk = np.abs(lam_star) > 0.001
direct_chk = (pi_peaks(GRID, Ak_star[m_chk], lam_star[m_chk], D_star[m_chk],
                       g_=g_S_smooth[m_chk])
              - pi_peaks(GRID, Ak_star[m_chk], lam_star[m_chk],
                         D_star[m_chk]))
assert np.max(np.abs(cumS[THRS.index(0.001)] - direct_chk)) < 1e-15
log("g binned components done")

print("\ng thr scan (f direct/tab + ultra base; c2_pred paired by thr):")
print("thr      c2pred  gcomp_rms  equivC2>=10k | 1000.. c1free rmsfree "
      "c2(c1n) predrms | 3000.. rmsfree c2(c1n) predrms | "
      "10000.. rmsfree c2(c1n) predrms")
for thr in THRS:
    i = THRS.index(thr)
    pg = cumS[i] + cumE[i]
    p = base + pg
    c2p = c2_pred_of_thr(thr)
    cells = []
    for lo_, hi_ in [(1000, 20000), (3000, 20000), (10000, 20000)]:
        rf = fit_R(p, lo_, hi_)
        rn = fit_R(p, lo_, hi_, c1fix=C1_NEW)
        rp = fit_R(p, lo_, hi_, c1fix=C1_NEW, free_alpha=False, fix_c2=c2p)
        cells.append(f"{rf['c1']:.4f} {rf['rms']:.1e} {rn['c2']:.1f} "
                     f"{rp['rms']:.1e}" if lo_ == 1000 else
                     f"{rf['rms']:.1e} {rn['c2']:.1f} {rp['rms']:.1e}")
    print(f"{thr:<8g} {c2p:7.2f}  {np.sqrt(np.mean(pg**2)):.3e}  "
          f"{np.mean(pg[GRID>=10000]*GRID[GRID>=10000]**2):8.2f}    | "
          + " | ".join(cells))

# alloc2 extended sum and thr=0 accounting
alloc2_ex = 2 * np.real(0.5 * C * Ak_ex
                        * (li_vec(-0.5, -lam_ex) - li_vec(0.5, -lam_ex)))
print("\nalloc2 sums by thr (S / extended):")
for thr in [0.005, 0.001, 0.0005, 0.0002, 0.0]:
    print(f"  thr={thr:g}: S {alloc2_S[np.abs(lam_g)>thr].sum():.4f}  "
          f"ex {alloc2_ex[np.abs(lam_ex)>thr].sum():.4f}")
c2_alloc_all = c2_from_A2(A2_smooth, A1_ABEL) \
    + 3.75 * (alloc2_S.sum() + alloc2_ex.sum())
print(f"c2 if all S+ex alloc2 added back: {c2_alloc_all:.2f} "
      f"(vs c2_pred thr=0 S-only {c2_pred_of_thr(0.0):.2f})")

# final model: g thr=0.0005
p_final = base + cumS[THRS.index(0.0005)] + cumE[THRS.index(0.0005)]
report("FINAL f direct/tab+ultra, g thr=0.0005, pred c2(thr=0.0005)",
       p_final, c2_pred_of_thr(0.0005))
report("FINAL model, pred c2(thr=0.005)=181.25 for comparison",
       p_final, c2_pred_of_thr(0.005))
# direct-H variant
m05 = np.abs(lam_star) > 0.0005
pg_dirH = (pi_peaks(GRID, Ak_star[m05], lam_star[m05], D_star[m05],
                    g_=g_S_directH[m05])
           - pi_peaks(GRID, Ak_star[m05], lam_star[m05], D_star[m05]))
pg_smoH = cumS[THRS.index(0.0005)]
print(f"\nPi gS directH-smoothH (thr=0.0005) rms diff "
      f"{np.sqrt(np.mean((pg_dirH-pg_smoH)**2)):.3e}")
report("FINAL variant g_S direct-H", base + pg_dirH
       + cumE[THRS.index(0.0005)], c2_pred_of_thr(0.0005))

# local c2 drift (c1 fixed Abel, alpha=1)
print("\nlocal c2 (final model, c1 fixed Abel, alpha=1):")
for lo_, hi_ in [(500, 1000), (1000, 2000), (2000, 4000), (3000, 6000),
                 (5000, 10000), (8000, 14000), (10000, 20000),
                 (14000, 20000)]:
    m = (GRID >= lo_) & (GRID <= hi_)
    gg = GRID[m]
    y = rel_all[gg.astype(int)] - C1_NEW / gg - p_final[m]
    c2loc = np.sum(y / gg**2) / np.sum(1 / gg**4)
    resid = y - c2loc / gg**2
    print(f"  {lo_:5d}..{hi_:5d}: c2loc={c2loc:8.2f} "
          f"rms={np.sqrt(np.mean(resid**2)):.2e}")

# const / c3 degeneracy diagnostics
print("\nwindow variants (final model):")
for lo_, hi_ in WINDOWS:
    r0 = fit_R(p_final, lo_, hi_, c1fix=C1_NEW)
    rc = fit_R(p_final, lo_, hi_, c1fix=C1_NEW, with_const=True)
    r3 = fit_R(p_final, lo_, hi_, c1fix=C1_NEW, with_c3=True)
    print(f"  {lo_}..{hi_}: c2={r0['c2']:.2f} rms={r0['rms']:.1e} | "
          f"+const c2={rc['c2']:.2f} const={rc['const']:.2e} "
          f"rms={rc['rms']:.1e} | +c3 c2={r3['c2']:.2f} "
          f"c3={r3['c3']:.0f} rms={r3['rms']:.1e}")

# phenomenological step allocation threshold thr_eff=kappa/n
alam_all = np.concatenate([np.abs(lam_star), np.abs(lam_ex)])
alloc_all = np.concatenate([alloc2_S, alloc2_ex])
c2_smooth_val = c2_from_A2(A2_smooth, A1_ABEL)
y_final = rel_all[GRID.astype(int)] - C1_NEW / GRID - p_final
print("\nstep alloc threshold c2_eff(n)=c2_smooth+3.75*sum alloc2"
      "[|lam|>kappa/n] (g fixed thr=0.0005; phenomenological):")
for kappa in [3, 5, 10, 20]:
    tot = np.zeros(len(GRID))
    for s in range(0, len(alloc_all), 20000):
        idx = np.arange(s, min(s + 20000, len(alloc_all)))
        tot += (np.outer(GRID, alam_all[idx]) > kappa) @ alloc_all[idx]
    c2n = c2_smooth_val + 3.75 * tot
    resid = y_final - c2n / GRID**2
    cells = " ".join(
        f"{lo_}.. rms={np.sqrt(np.mean(resid[(GRID>=lo_)&(GRID<=hi_)]**2)):.2e}"
        for lo_, hi_ in [(1000, 20000), (3000, 20000), (10000, 20000)])
    print(f"  kappa={kappa:g}: c2eff(1000,5000,20000)="
          f"({c2n[20]:.1f},{c2n[180]:.1f},{c2n[-1]:.1f}) {cells}")
for c2v in [181.248, 186.858]:
    resid = y_final - c2v / GRID**2
    cells = " ".join(
        f"{lo_}.. rms={np.sqrt(np.mean(resid[(GRID>=lo_)&(GRID<=hi_)]**2)):.2e}"
        for lo_, hi_ in [(1000, 20000), (3000, 20000), (10000, 20000)])
    print(f"  fixed c2={c2v}: {cells}")

# headline assertions
rf_hi = fit_R(p_final, 10000, 20000)
rn_hi = fit_R(p_final, 10000, 20000, c1fix=C1_NEW)
rn_mid = fit_R(p_final, 3000, 20000, c1fix=C1_NEW)
rn_lo = fit_R(p_final, 1000, 20000, c1fix=C1_NEW)
rp_hi = fit_R(p_final, 10000, 20000, c1fix=C1_NEW, free_alpha=False,
              fix_c2=c2_pred_of_thr(0.0005))
assert abs(rf_hi['c1'] - C1_NEW) < 0.001, rf_hi
assert 186.0 < rn_hi['c2'] < 188.0, rn_hi
assert 181.5 < rn_mid['c2'] < 183.5, rn_mid
assert 179.5 < rn_lo['c2'] < 181.5, rn_lo
assert rp_hi['rms'] < 3.5e-8, rp_hi
pg0 = cumS[THRS.index(0.0)] + cumE[THRS.index(0.0)]
assert np.mean(pg0[GRID >= 10000] * GRID[GRID >= 10000]**2) > 300
log(f"ALL CHECKS PASSED ({time.time()-T_START:.0f}s total)")
