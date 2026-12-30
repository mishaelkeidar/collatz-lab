#!/usr/bin/env python3
"""
Track B, 29 Dec 2026 14:00: Abel summation for A3, testing the sharp
prediction A3_smooth ~= 49.1 (A3_bg(thr=0.005) fitted = 52.48,
alloc3_nonsmall(0.005) = 3.40, c3_bg ~= -4160) from midday2.

Setup inherited from extra6/midday2.  A(w) = sum_m r_m w^m / m,
t = 1 - w,
  A = A0 + s1 t^{1/2} + A1 t + B t^{3/2} + A2 t^2 + B2 t^{5/2}
      + A3 t^3 + B3 t^{7/2} + ...        (formal singularity expansion)
Decomposition (formal): A(w) = S(w) + sum_k P_k(w), S smooth,
P_k(w) = C A_k [Li_{3/2}(e^{lam_k} w) + f_k Li_{5/2} + h_k Li_{7/2}
                + q_k Li_{9/2}]   (peak pair +-k via 2Re),
alloc_j(k) = coefficient of t^j in P_k, so that formally
  A_j^{smooth} = A_j^{total} - sum_k alloc_j(k),
  A_j^{bg}(thr) = A_j^{smooth} + sum_{|lam_k|>thr} alloc_j(k).
alloc_3 sum over all k is violently conditionally convergent
(band 0.001<|lam|<=0.005 alone contributes +640 in midday2), so
A3^{total} is NOT extracted directly.  Instead, as in extra6 for A1,
we use Abel summation in m: w = e^{-mu}, mu -> 0+,
  F(mu) = [A(e^{-mu}) - A0 - s1 sqrt(mu)] / mu
        = A1^{total} + B' sqrt(mu) + a1 mu + B2' mu^{3/2}
          + a2 mu^2 + B3' mu^{5/2} + a3 mu^3 + B4' mu^{7/2} + ...
          + sum_k Delta_k(mu)/mu,
where B_j' = C d_j Gamma(-j-1/2) are known smooth half-power
coefficients (d_j Edgeworth/Laplace at k=0; d4, d5 derived here by
extending the midday2 Laplace enumeration to R=4,5),
Delta_k(mu) = P_k(e^{-mu}) - P_k(1) - alloc_1(k) mu is the peak
deviation from its allocated constant+linear terms, and
  a1 = a1^{smooth} + sum_k (alloc_2 - alloc_1/2)_k,
  a2 = a2^{smooth} + sum_k (alloc_3 - alloc_2 + alloc_1/6)_k,
with mu-expansion smooth coefficients related to t-coefficients by
  a1^{smooth} = A2^{smooth} - A1^{smooth}/2,
  a2^{smooth} = A3^{smooth} - A2^{smooth} + A1^{smooth}/6
(t = mu - mu^2/2 + mu^3/6 - ...).  Subtracting Delta_k(mu)/mu for a
finite peak set P (here |eps_k|<0.03, k<=1e7, plus ultra peaks
k<=1e9, |eps_k|<2e-5, plus Q peaks 1e7<k<=1e8,
2e-5<=|eps_k|<0.003, now including the q_k term that extra6 omitted)
does not change the Abel limit; the remaining function is fitted by
a polynomial in mu (known half powers subtracted), giving a1, a2 up
to the alloc sums of the *remaining* peaks, which are estimated
separately (direct alloc sums over subtracted subsets + G(eps)/k
asymptotics, binned in log|eps|, for the rest up to k=1e9).
Calibration: the same extraction at order mu^1 must reproduce
A2^{smooth} = 13.4573287 (extra6) via a1.  Finally the next
background coefficient c4_bg is estimated from the Abel a3
coefficient (giving A4^{smooth}) to check whether omission of the
c4/n^4 term from the midday2 uniform model (j+l<=7) can bias its
fitted A3_bg.

A(e^{-mu}) is computed from exact r_m (m<=100000, tilted
representation of extra5/6) + smooth tail (d1..d4).  A0 is recomputed
at M=20000/50000/100000 with peak tails (P+U, lead+f+h+q) and
compared with extra6's A0 = 1.207154466883; sensitivity of a2 to A0
is measured explicitly, since -delta_A0/mu in F(mu) is the most
dangerous systematic at this order.

This is numerical evidence with systematic uncertainties estimated
from stability across mu ranges / fit degrees / peak cutoffs /
A0 variants.  It is NOT a rigorous bound.  Almost-all (density)
analysis only: Prob(tau>n) > 0 for all n; nothing here rules out a
single divergent orbit.  Spitzer identity and the singularity /
peak decomposition are formal/cited as in extra3-extra6, midday2.
"""
import math
import os
import time

import mpmath as mp
import numpy as np
from scipy.signal import lfilter
from scipy.special import gammaln, wofz

BETA = math.log2(1.5)
LN2 = math.log(2.0)
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
N_R = 100000


def log(msg):
    print(f"[{time.time()-T0:6.1f}s] {msg}", flush=True)


# ---------------------------------------------------------------- tilt
def f_stage(kappa):
    return (1.5**kappa / (2.0 - 1.5**kappa)) / (2.0**(kappa + 1) - 1.0)


def dlogf_stage(kappa):
    u, v = 1.5**kappa, 2.0**(kappa + 1)
    return (math.log(1.5) + u * math.log(1.5) / (2.0 - u)
            - v * LN2 / (v - 1.0))


lo, hi = 1e-9, 0.999999
for _ in range(200):
    mid = 0.5 * (lo + hi)
    if dlogf_stage(mid) < 0:
        lo = mid
    else:
        hi = mid
K0 = 0.5 * (lo + hi)
a_tilt = K0 * LN2
rU, rs = 1.5**K0 / 2.0, 2.0**(-(K0 + 1))
muU, mus = 1.0 / (1.0 - rU), 1.0 / (1.0 - rs)
varU, vars_ = rU / (1.0 - rU)**2, rs / (1.0 - rs)**2
sig2 = vars_ + BETA**2 * varU
sig = math.sqrt(sig2)
C = 1.0 / (a_tilt * math.sqrt(2.0 * math.pi * sig2))
s1 = -2.0 * math.sqrt(math.pi) * C
log(f"kappa0={K0:.12f} a={a_tilt:.9f} C={C:.9f} s1={s1:.9f}")
assert abs(mus - BETA * muU) < 1e-12
assert abs(C - 0.728689956) < 1e-9


# ------------------------------------------------- saddle + Laplace coeffs
def saddle_eps(eps):
    eps = np.asarray(eps, dtype=float)
    eb = np.exp(2j * np.pi * eps)
    b = 1j * BETA / (1 - rU * eb) - 1j * mus
    sigk2 = -(-BETA**2 * rU * eb / (1 - rU * eb)**2 - vars_)
    delta = b / sigk2
    for _ in range(60):
        ebt = np.exp(1j * (2 * np.pi * eps + BETA * delta))
        edt = np.exp(-1j * delta)
        wU_ = rU * ebt / (1 - rU * ebt)
        ws_ = rs * edt / (1 - rs * edt)
        g1 = 1j * BETA + 1j * BETA * wU_ - 1j - 1j * ws_
        g2 = -(BETA**2 * wU_ * (1 + wU_) + ws_ * (1 + ws_))
        step = g1 / g2
        delta = delta - step
        if np.max(np.abs(step)) < 1e-14:
            break
    ebt = np.exp(1j * (2 * np.pi * eps + BETA * delta))
    edt = np.exp(-1j * delta)
    wU_ = rU * ebt / (1 - rU * ebt)
    ws_ = rs * edt / (1 - rs * edt)
    g2 = -(BETA**2 * wU_ * (1 + wU_) + ws_ * (1 + ws_))
    phi = ((1 - rU) * ebt / (1 - rU * ebt)) * ((1 - rs) * edt / (1 - rs * edt))
    return np.log(phi), delta, g2, wU_, ws_


def _poly_derivs(w, c, jmax=12):
    P = np.array([0., 1., 1.], dtype=complex)
    out = []
    for j in range(1, jmax + 1):
        out.append(c**j * sum(P[i] * w**i for i in range(len(P))))
        dP = np.array([i * P[i] for i in range(1, len(P))], dtype=complex)
        new = np.zeros(len(dP) + 2, dtype=complex)
        new[1:1 + len(dP)] += dP
        new[2:2 + len(dP)] += dP
        P = new
    return out


def laplace_coeffs(theta, wU_, ws_, Rmax=5, inf_theta=False):
    """Coeffs of m^-1..m^-Rmax in peak factor (f,h,q,u,v).

    General Laplace enumeration of midday2, extended from Rmax=3 to
    Rmax=5 (A-factors j<=2Rmax+2, B-factors i<=2Rmax).  At theta=0
    these are the smooth Edgeworth coefficients d1..d5.
    inf_theta=True gives the k->infinity limits f_inf(eps) etc.
    (h_i = 0 for i>=1), used for alloc asymptotics G(eps)/k.
    """
    dU = _poly_derivs(wU_, 1j * BETA)
    dS = _poly_derivs(ws_, -1j)
    g = {j: 1j * BETA * dU[j - 2] - 1j * dS[j - 2]
         for j in range(2, 2 * Rmax + 3)}
    sigk2 = -g[2]
    den = a_tilt + 1j * np.asarray(theta, dtype=complex)
    if inf_theta:
        h = {i: (np.ones_like(den) if i == 0 else np.zeros_like(den))
             for i in range(0, 2 * Rmax + 1)}
    else:
        h = {i: math.factorial(i) * (-1j / den)**i
             for i in range(0, 2 * Rmax + 1)}
    out = []
    for R in range(1, Rmax + 1):
        total = np.zeros_like(den)

        def rec(start, order2, xpow, coeff, mult):
            nonlocal total
            rem2 = 2 * R - order2
            if 0 <= rem2 <= 2 * Rmax:
                i = rem2
                p = xpow + i
                if p % 2 == 0:
                    mom = 1.0
                    for qq in range(1, p, 2):
                        mom *= qq
                    total = total + coeff * (h[i] / math.factorial(i)) \
                        * mom / sigk2**(p // 2)
            for j in range(start, 2 * Rmax + 3):
                o2 = j - 2
                if order2 + o2 > 2 * R:
                    continue
                m_new = mult.get(j, 0) + 1
                mult2 = dict(mult)
                mult2[j] = m_new
                rec(j, order2 + o2, xpow + j,
                    coeff * (g[j] / math.factorial(j)) / m_new, mult2)
        rec(3, 0, 0, np.ones_like(total), {})
        out.append(total)
    return out


d_coefs = [float(x[0].real) for x in laplace_coeffs(
    np.array([0j]), np.array([rU / (1 - rU) + 0j]),
    np.array([rs / (1 - rs) + 0j]), Rmax=5)]
d1, d2, d3, d4, d5 = d_coefs
log(f"d1..d5 = {d1:.9f} {d2:.9f} {d3:.6f} {d4:.3f} {d5:.1f}")
assert abs(d1 + 3.477405036) < 1e-9 and abs(d2 - 35.338870685) < 1e-9
assert abs(d3 + 603.471364) < 1e-6
# Rmax extension does not disturb lower coefficients
chk3 = laplace_coeffs(np.array([3.7j]), np.array([0.4 + 0.2j]),
                      np.array([0.3 - 0.1j]), Rmax=3)
chk5 = laplace_coeffs(np.array([3.7j]), np.array([0.4 + 0.2j]),
                      np.array([0.3 - 0.1j]), Rmax=5)
assert max(abs(chk3[i][0] - chk5[i][0]) for i in range(3)) < 1e-12

Bp = [C * d_coefs[j] * float(mp.gamma(-j - 1.5)) for j in range(5)]
# Bp[j] multiplies mu^{j+1/2} in F(mu): B', B2', B3', B4', B5'
log("half-power coeffs in F: " + " ".join(f"{x:.4f}" for x in Bp))
assert abs(Bp[0] + 5.988413) < 1e-5 and abs(Bp[1] + 24.342721) < 1e-5


# ------------------------------------------------------------------ Li
_LI = {}


def li_vec(s, mu):
    """Li_s(e^-mu) = Gamma(1-s) mu^{s-1} + sum_j zeta(s-j)(-mu)^j/j!"""
    if s not in _LI:
        _LI[s] = ([float(mp.zeta(s - j)) for j in range(25)],
                  float(mp.gamma(1 - s)))
    coeff, gam = _LI[s]
    total = gam * mu**(s - 1)
    term = np.ones_like(mu, dtype=complex)
    for j, zv in enumerate(coeff):
        if j > 0:
            term = term * (-mu) / j
        total = total + zv * term
    return total


for s_ in [-1.5, -0.5, 0.5, 1.5, 3.5, 4.5]:
    for nu_ in [0.001j, 0.01 + 0.2j, -0.005 + 0.4j]:
        v = li_vec(s_, np.array([nu_]))[0]
        ref = complex(mp.polylog(s_, mp.e**(-nu_)))
        assert abs(v - ref) < 1e-6 + 1e-12 * abs(ref), (s_, nu_, v, ref)
log("li_vec validated vs mpmath polylog")


def build_peaks(k_list, eps_list, Rmax=4):
    lam, delta, g2, wU_, ws_ = saddle_eps(eps_list)
    theta = 2 * np.pi * k_list + delta
    Ak = (a_tilt / (a_tilt + 1j * theta)) * (sig / np.sqrt(-g2))
    coeffs = laplace_coeffs(theta, wU_, ws_, Rmax=Rmax)
    return lam, Ak, coeffs  # coeffs = [f,h,q,u] for Rmax=4


def allocs_of(lam, Ak, coeffs, ncoef=3):
    """alloc_1..alloc_4 (pair sums 2Re) for peak terms up to coeffs.

    coeffs=[f,h,q,...]; ncoef=3 uses f,h,q (midday2 bookkeeping),
    ncoef=4 adds u (systematic check).  Formulas from
    D^n Li_s = w^-n theta^{falling n} Li_s, theta Li_s = Li_{s-1},
    alloc_j = (-1)^j P^{(j)}(1)/j!.
    """
    nu = -lam
    L = {s: li_vec(s, nu) for s in
         [-2.5, -1.5, -0.5, 0.5, 1.5, 2.5, 3.5, 4.5, 5.5]}
    terms = [(np.ones_like(Ak), 1.5)] + \
        [(coeffs[i], 2.5 + i) for i in range(ncoef)]
    out = [np.zeros_like(Ak) for _ in range(4)]
    for coef, s in terms:
        out[0] += coef * L[s - 1]
        out[1] += coef * (L[s - 2] - L[s - 1]) / 2
        out[2] += coef * (-(L[s - 3] - 3 * L[s - 2] + 2 * L[s - 1]) / 6)
        out[3] += coef * ((L[s - 4] - 6 * L[s - 3] + 11 * L[s - 2]
                           - 6 * L[s - 1]) / 24)
    signs = [-1, 1, 1, 1]  # alloc1 = -P'(1); alloc2..4 as assembled
    return [2 * np.real(C * Ak * signs[j] * out[j]) for j in range(4)]


# ------------------------------------------------------------- exact r_m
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
    G = lfilter([1.0], [1.0, -math.exp(-a_tilt)], pD)
    inner = np.zeros_like(M)
    ok = dmax >= dstart
    inner[ok] = (np.exp(-a_tilt * (BETA * M[ok] - dmax[ok]))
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


def tail_pow(s, M):
    return M**(1 - s) / (s - 1) - 0.5 * M**-s + s / 12.0 * M**(-s - 1)


def s_tail_vec(lam, M, p):
    """sum_{m>M} m^-p e^{lam m}, p in {0.5,1.5,2.5,3.5,4.5}.

    Integral via J_{0.5} (wofz) + recurrence
    J_{s+1} = (lam J_s + M^-s e^{lam M})/s, plus Euler-Maclaurin
    endpoint -f(M)/2 - f'(M)/12 as in extra6.
    """
    z = -lam * M
    w = np.sqrt(z)
    G05 = np.sqrt(np.pi) * np.exp(-w**2) * wofz(1j * w)
    J = (-lam)**-0.5 * G05  # J_{0.5}
    s = 0.5
    e_lamM = np.exp(lam * M)
    while s < p - 1e-9:
        J = (lam * J + M**-s * e_lamM) / s
        s += 1.0
    fM = M**-p * e_lamM
    return J - 0.5 * fM - (lam - p / M) * fM / 12.0


# validate s_tail vs direct summation at moderate M
for lam_ in [np.array([-0.001 + 0.01j]), np.array([-0.0001 + 0.001j]),
             np.array([-0.01 + 0.2j])]:
    for p_ in [1.5, 2.5, 3.5, 4.5]:
        M_ = 2000
        mm = np.arange(M_ + 1, 400000, dtype=float)
        direct = np.sum(mm**-p_ * np.exp(lam_[0] * mm))
        approx = s_tail_vec(lam_, M_, p_)[0]
        assert abs(direct - approx) < 1e-9 + 1e-6 * abs(direct), \
            (lam_, p_, direct, approx)
log("s_tail_vec validated vs direct sums")


# ------------------------------------------------------------- peak sets
ks, epss = [], []
for start in range(1, 10000001, 2000000):
    kk = np.arange(start, min(start + 2000000, 10000001), dtype=float)
    ee = BETA * kk - np.round(BETA * kk)
    mm = np.abs(ee) < 0.03
    ks.append(kk[mm])
    epss.append(ee[mm])
k_P = np.concatenate(ks)
eps_P = np.concatenate(epss)
lam_P, Ak_P, coeffs_P = build_peaks(k_P, eps_P, Rmax=4)
log(f"P peaks |eps|<0.03 k<=1e7: {len(k_P)}")

mp.mp.dps = 50
beta_mp = mp.log(mp.mpf(3) / 2) / mp.log(2)
ks = []
for start in range(10000001, 200000001, 5000000):
    kk = np.arange(start, min(start + 5000000, 200000001), dtype=float)
    ee = BETA * kk - np.round(BETA * kk)
    mm = (np.abs(ee) < 2e-5) & (ee != 0)
    ks.append(kk[mm])
k_U = np.concatenate(ks)
eps_U = np.array([float(beta_mp * int(k) - mp.nint(beta_mp * int(k)))
                  for k in k_U])
lam_U, Ak_U, coeffs_U = build_peaks(k_U, eps_U, Rmax=4)
log(f"ultra peaks k in (1e7,2e8], |eps|<2e-5: {len(k_U)}")

# ultra extension k in (2e8,1e9], |eps|<2e-5 (eps in mpmath)
ks = []
for start in range(200000001, 1000000001, 10000000):
    kk = np.arange(start, min(start + 10000000, 1000000001), dtype=float)
    ee = BETA * kk - np.round(BETA * kk)
    ks.append(kk[np.abs(ee) < 2.02e-5])
k_Uext0 = np.concatenate(ks)
eps_Uext0 = np.array([float(beta_mp * int(k) - mp.nint(beta_mp * int(k)))
                      for k in k_Uext0])
m_ = np.abs(eps_Uext0) < 2e-5
k_Uext, eps_Uext = k_Uext0[m_], eps_Uext0[m_]
lam_Uext, Ak_Uext, coeffs_Uext = build_peaks(k_Uext, eps_Uext, Rmax=4)
log(f"ultra-ext peaks k in (2e8,1e9], |eps|<2e-5: {len(k_Uext)}")

# Q peaks: remaining peaks with smallest |lam| beyond P/U, subtracted
# exactly via Delta (their Taylor alloc4 sum is huge, Delta(mu) is not)
ks = []
for start in range(10000001, 100000001, 5000000):
    kk = np.arange(start, min(start + 5000000, 100000001), dtype=float)
    ee = BETA * kk - np.round(BETA * kk)
    ks.append(kk[(np.abs(ee) >= 2e-5) & (np.abs(ee) < 0.003)])
k_Q = np.concatenate(ks)
eps_Q = BETA * k_Q - np.round(BETA * k_Q)
lam_Q, Ak_Q, coeffs_Q = build_peaks(k_Q, eps_Q, Rmax=4)
log(f"Q peaks 1e7<k<=1e8, 2e-5<=|eps|<0.003: {len(k_Q)}")

alloc_P = allocs_of(lam_P, Ak_P, coeffs_P, ncoef=3)
alloc_U = allocs_of(lam_U, Ak_U, coeffs_U, ncoef=3)
alloc_Uext = allocs_of(lam_Uext, Ak_Uext, coeffs_Uext, ncoef=3)
alloc_Q = allocs_of(lam_Q, Ak_Q, coeffs_Q, ncoef=3)
for j in range(4):
    print(f"alloc{j+1} sum P={alloc_P[j].sum():+.6f} "
          f"U={alloc_U[j].sum():+.6f} Uext={alloc_Uext[j].sum():+.6f} "
          f"Q={alloc_Q[j].sum():+.6f}")

# cache S+ex subsets of P: reproduce midday2 alloc bookkeeping
cache = np.load(os.path.join(HERE, "..", "..", "trackB_midday_cache.npz"))
k_Sex = np.concatenate([cache["k_sel"], cache["k_ex"]]).astype(int)
pos_in_P = {int(k): i for i, k in enumerate(k_P.astype(int))}
idx_Sex = np.array([pos_in_P[int(k)] for k in k_Sex])
lam_Sex = lam_P[idx_Sex]
for thr in [0.005, 0.002, 0.001, 0.0005]:
    m_ = np.abs(lam_Sex) > thr
    print(f"Sex alloc nonsmall |lam|>{thr:g}: "
          + " ".join(f"alloc{j+1}={alloc_P[j][idx_Sex][m_].sum():+.4f}"
                     for j in range(4))
          + f"  (n={m_.sum()})")
m_small_Sex = np.abs(lam_Sex) <= 0.005
print(f"Sex alloc small |lam|<=0.005: "
      + " ".join(f"alloc{j+1}={alloc_P[j][idx_Sex][m_small_Sex].sum():+.4f}"
                 for j in range(4)))
# P \ Sex nonsmall: bookkeeping offset vs midday2 implied smooth
in_Sex = np.zeros(len(k_P), dtype=bool)
in_Sex[idx_Sex] = True
for thr in [0.005, 0.001]:
    m_ = (~in_Sex) & (np.abs(lam_P) > thr)
    print(f"(P\\Sex) alloc nonsmall |lam|>{thr:g}: "
          + " ".join(f"alloc{j+1}={alloc_P[j][m_].sum():+.4f}"
                     for j in range(4))
          + f"  (n={m_.sum()})")
    m2 = (~in_Sex) & (np.abs(lam_P) <= thr)
    print(f"(P\\Sex) alloc small |lam|<={thr:g}: "
          + " ".join(f"alloc{j+1}={alloc_P[j][m2].sum():+.4f}"
                     for j in range(4))
          + f"  (n={m2.sum()})")


# ------------------------------------------------------------------- A0
def peak_tail_A(M, mu=0.0, ncoef=3):
    """sum_{m>M} peak part of r_m/m * e^{-mu m}, peaks P+U."""
    tot = 0.0
    for lam, Ak, coeffs in [(lam_P, Ak_P, coeffs_P),
                            (lam_U, Ak_U, coeffs_U)]:
        # only peaks with Re(lam) not too negative contribute at M>=20000
        sel = np.real(lam) > -0.002
        lam_s, Ak_s = lam[sel] - mu, Ak[sel]
        terms = [(np.ones_like(Ak_s), 1.5)] + \
            [(coeffs[i][sel], 2.5 + i) for i in range(ncoef)]
        for coef, p in terms:
            tot += np.sum(2 * np.real(
                C * Ak_s * coef * s_tail_vec(lam_s, M, p)))
    return tot


def smooth_tail_A0(M):
    return C * (tail_pow(1.5, M) + d1 * tail_pow(2.5, M)
                + d2 * tail_pow(3.5, M) + d3 * tail_pow(4.5, M)
                + d4 * tail_pow(5.5, M))


A0_REF = 1.207154466883  # extra6
A0_vals = {}
for M_ in [20000, 50000, 100000]:
    mm = np.arange(1, M_ + 1, dtype=float)
    A0_vals[M_] = (np.sum(r_all[1:M_ + 1] / mm) + smooth_tail_A0(M_)
                   + peak_tail_A(M_))
    print(f"A0(M={M_}) = {A0_vals[M_]:.12f} "
          f"(diff vs extra6 {A0_vals[M_] - A0_REF:+.2e})")
A0_USE = A0_vals[100000]
log(f"A0 used = {A0_USE:.12f}")


# ------------------------------------------------------------ F(mu) raw
MU_GRID = np.concatenate([[3e-5, 5e-5, 7e-5],
                          np.logspace(-4, -2, 25)])  # .. 0.01
m_all = np.arange(1, N_R + 1, dtype=float)


def smooth_tail_A(mu, Muse=N_R):
    tot = mp.mpf(0)
    for coef, p in [(C, 1.5), (C * d1, 2.5), (C * d2, 3.5),
                    (C * d3, 4.5), (C * d4, 5.5)]:
        integ = coef * mp.power(mu, p - 1) * \
            mp.gammainc(1 - p, mu * Muse, mp.inf)
        fM = coef * Muse**-p * math.exp(-mu * Muse)
        tot += integ - 0.5 * fM - fM * (-p / Muse - mu) / 12
    return float(tot)


def A_of_mu(mu, peak_tail=False):
    val = np.sum(r_all[1:] * np.exp(-mu * m_all) / m_all) \
        + smooth_tail_A(mu)
    if peak_tail:
        val += peak_tail_A(N_R, mu=mu)
    return val


def F_raw(mu, A0use=None, peak_tail=False):
    if A0use is None:
        A0use = A0_USE
    return (A_of_mu(mu, peak_tail=peak_tail) - A0use
            - s1 * math.sqrt(mu)) / mu


Fraw = np.array([F_raw(mu) for mu in MU_GRID])
Fraw_pt = np.array([F_raw(mu, peak_tail=True) for mu in MU_GRID])
print("peak-tail correction to F(mu) (P+U tail m>100000): "
      f"max|.|={np.max(np.abs(Fraw_pt - Fraw)):.3e} "
      f"at mu={MU_GRID[np.argmax(np.abs(Fraw_pt - Fraw))]:g}")
log("F_raw computed")


# ------------------------------------------------- Delta_k(mu)/mu sums
def delta_over_mu_multi(mu, lam, Ak, coeffs):
    """sum Delta_k(mu)/mu for ncoef=2 (no q), 3 (with q), 4 (with u).

    All three variants in one pass over chunks.
    """
    tots = np.zeros(3)  # cumulative bracket sums for ncoef=2,3,4
    chunk = 100000
    for s_ in range(0, len(lam), chunk):
        idx = slice(s_, min(s_ + chunk, len(lam)))
        nu0 = -lam[idx]
        nu = mu - lam[idx]
        bracket = li_vec(1.5, nu) - li_vec(1.5, nu0) \
            + mu * li_vec(0.5, nu0)
        for i in range(4):
            s_ord = 2.5 + i
            bracket = bracket + coeffs[i][idx] * (
                li_vec(s_ord, nu) - li_vec(s_ord, nu0)
                + mu * li_vec(s_ord - 1, nu0))
            if i >= 1:  # i=1 -> ncoef=2, i=2 -> 3, i=3 -> 4
                tots[i - 1] += np.sum(2 * np.real(C * Ak[idx] * bracket))
    return tots / mu


PEAK_SETS = [("P", lam_P, Ak_P, coeffs_P), ("U", lam_U, Ak_U, coeffs_U),
             ("Uext", lam_Uext, Ak_Uext, coeffs_Uext),
             ("Q", lam_Q, Ak_Q, coeffs_Q)]
Delta = {}  # Delta[name][ncoef-2] = array over MU_GRID
for name, lam, Ak, coeffs in PEAK_SETS:
    arr = np.array([delta_over_mu_multi(mu, lam, Ak, coeffs)
                    for mu in MU_GRID])  # [mu, variant]
    Delta[name] = [arr[:, v] for v in range(3)]
    log(f"Delta sums {name} done")
for name in ["Uext", "Q"]:
    d_ = Delta[name][1]
    print(f"Delta_{name}/mu: mu=1e-4 {np.interp(1e-4, MU_GRID, d_):+.3e} "
          f"mu=1e-3 {np.interp(1e-3, MU_GRID, d_):+.3e} "
          f"mu=5e-3 {np.interp(5e-3, MU_GRID, d_):+.3e}")
# primary: subtract P+U+Uext+Q with q (variant index 1)
d_all_q = sum(Delta[name][1] for name, *_ in PEAK_SETS)
Fsub = Fraw - d_all_q
Fsub_noQU = Fraw - Delta["P"][1] - Delta["U"][1]
Fsub_noq = Fraw - sum(Delta[name][0] for name, *_ in PEAK_SETS)
Fsub_u = Fraw - sum(Delta[name][2] for name, *_ in PEAK_SETS)
Fsub_pt = Fraw_pt - d_all_q
print("peak-tail correction to F at mu=5e-5,1e-4,1e-3: "
      + " ".join(f"{np.interp(mu, MU_GRID, Fraw_pt - Fraw):+.2e}"
                 for mu in [5e-5, 1e-4, 1e-3]))


# ------------------------------------------------------------------ fits
def fit_F(Fsub, lo, hi, deg=3, nhalf=4, free_inv_mu=False):
    """Fit Fsub - sum_{j<nhalf} Bp[j] mu^{j+1/2} by poly deg in mu.

    Returns (coef[0..deg], rms, npts); coef[1]=a1, coef[2]=a2.
    free_inv_mu adds a c/mu term (absorbs A0 error) as first coef.
    """
    m_ = (MU_GRID >= lo) & (MU_GRID <= hi)
    mm, yy = MU_GRID[m_], Fsub[m_].copy()
    for j in range(nhalf):
        yy = yy - Bp[j] * mm**(j + 0.5)
    cols = ([1.0 / mm] if free_inv_mu else []) + \
        [mm**j for j in range(deg + 1)]
    X = np.vstack(cols).T
    coef, *_ = np.linalg.lstsq(X, yy, rcond=None)
    resid = yy - X @ coef
    return coef, float(np.sqrt(np.mean(resid**2))), int(m_.sum())


print("\n=== Abel fits, F - Delta_{P+U+Uext+Q} (with q), half powers "
      "B'..B4' subtracted ===")
fit_rows = []
for lo, hi, deg in [(5e-5, 0.001, 2), (5e-5, 0.002, 2),
                    (5e-5, 0.002, 3), (5e-5, 0.005, 3),
                    (1e-4, 0.005, 3), (2e-4, 0.005, 3),
                    (5e-5, 0.005, 4), (1e-4, 0.01, 4),
                    (2e-4, 0.01, 4), (5e-5, 0.01, 5),
                    (1e-4, 0.002, 3), (3e-5, 0.002, 3)]:
    coef, rms, npts = fit_F(Fsub, lo, hi, deg)
    fit_rows.append((lo, hi, deg, coef, rms))
    print(f"mu {lo:g}..{hi:g} deg{deg} n={npts}: A1={coef[0]:.6f} "
          f"a1={coef[1]:.4f} a2={coef[2]:.4f} "
          + (f"a3={coef[3]:.2f} " if deg >= 3 else "")
          + f"rms={rms:.2e}")

print("\n=== variants (mu 5e-5..0.005 deg3 unless noted) ===")
for name, Fs in [("no-q (extra6 Delta)", Fsub_noq),
                 ("with-u", Fsub_u),
                 ("peak-tail in A(mu)", Fsub_pt),
                 ("P+U only, no Q/Uext", Fsub_noQU),
                 ("no peak subtraction", Fraw)]:
    coef, rms, _ = fit_F(Fs, 5e-5, 0.005, 3)
    print(f"{name:24s}: A1={coef[0]:.6f} a1={coef[1]:.4f} "
          f"a2={coef[2]:.4f} rms={rms:.2e}")
for nhalf in [2, 3, 4, 5]:
    coef, rms, _ = fit_F(Fsub, 5e-5, 0.005, 3, nhalf=nhalf)
    print(f"nhalf={nhalf} (subtract B'..B{nhalf}'){'':10s}: "
          f"A1={coef[0]:.6f} a1={coef[1]:.4f} a2={coef[2]:.4f} "
          f"rms={rms:.2e}")
# A0 sensitivity
for dA0 in [-1e-9, -1e-10, 1e-10, 1e-9]:
    Fs = Fsub - dA0 / MU_GRID
    coef, rms, _ = fit_F(Fs, 5e-5, 0.005, 3)
    print(f"A0{dA0:+.0e}: A1={coef[0]:.6f} a1={coef[1]:.4f} "
          f"a2={coef[2]:.4f} rms={rms:.2e}")
for dA0 in [-1e-11, 1e-11]:
    Fs = Fsub - dA0 / MU_GRID
    coef, rms, _ = fit_F(Fs, 1e-4, 0.005, 3)
    print(f"A0{dA0:+.0e} primary-range: A1={coef[0]:.6f} "
          f"a1={coef[1]:.4f} a2={coef[2]:.4f} rms={rms:.2e}")
Fs_ref = Fsub + (A0_USE - A0_REF) / MU_GRID
coef, rms, _ = fit_F(Fs_ref, 5e-5, 0.005, 3)
print(f"A0=extra6 ref: A1={coef[0]:.6f} a1={coef[1]:.4f} "
      f"a2={coef[2]:.4f} rms={rms:.2e}")
# free 1/mu term
for lo, hi, deg in [(5e-5, 0.005, 3), (5e-5, 0.002, 3),
                    (1e-4, 0.01, 4)]:
    coef, rms, _ = fit_F(Fsub, lo, hi, deg, free_inv_mu=True)
    print(f"free c/mu mu {lo:g}..{hi:g} deg{deg}: c={coef[0]:+.3e} "
          f"A1={coef[1]:.6f} a1={coef[2]:.4f} a2={coef[3]:.4f} "
          f"rms={rms:.2e}")


# --------------------------------------- remaining-peak alloc corrections
# G_j(eps): alloc_j(k,eps) ~ G_j(eps)/k for large k (Ak ~ -i a S(eps)/(2pi k),
# f_k -> f_inf(eps) etc.).  Tabulated on a log|eps| grid; G_j is odd in eps.
N_G = 24000
logeps_grid = np.linspace(math.log10(2e-5), math.log10(0.2), N_G)
eps_pos = 10**logeps_grid
G_by_sign = {}
for sign in [1, -1]:
    lam_g, delta_g, g2_g, wU_g, ws_g = saddle_eps(sign * eps_pos)
    coeffs_g = laplace_coeffs(np.zeros_like(eps_pos, dtype=complex),
                              wU_g, ws_g, Rmax=4, inf_theta=True)
    Ak_g = -1j * a_tilt / (2 * np.pi) * (sig / np.sqrt(-g2_g))
    G_alloc = allocs_of(lam_g, Ak_g, coeffs_g, ncoef=3)
    # saddle Newton fails for some |eps| near 0.2 (alloc negligible there);
    # fill non-finite grid points by interpolation in log|eps|
    for j in range(4):
        finite = np.isfinite(G_alloc[j])
        if not finite.all():
            G_alloc[j] = np.interp(logeps_grid, logeps_grid[finite],
                                   G_alloc[j][finite])
    G_by_sign[sign] = np.array(G_alloc)
    print(f"G tabulation sign={sign:+d}: finite saddle "
          f"{np.isfinite(lam_g).sum()}/{N_G}")
for j in range(4):
    print(f"G{j+1}(eps): " + " ".join(
        f"G({e:g})={np.interp(math.log10(e), logeps_grid, G_by_sign[1][j]):+.5g}"
        for e in [2e-5, 1e-4, 3e-4, 1e-3, 3e-3, 0.01, 0.03, 0.1]))

# Bin remaining peaks by (k-decade, sign, log|eps|) with weight 1/k.
# Remaining = not in P (k<=1e7, |eps|<0.03), not ultra (k>1e7, |eps|<2e-5;
# ultra subtracted exactly up to k=1e9, and excluded here at all k<=1e9).
# eps_k in long double (float64 eps error ~6e-8 at k=1e9 would corrupt
# G3(eps) near eps=2e-5).  Q peaks are a subset of remaining here;
# their exact alloc is subtracted afterwards (they are Delta-subtracted).
beta_ld = np.longdouble(BETA)
dlog = logeps_grid[1] - logeps_grid[0]
weights = {(di, sign): np.zeros(N_G) for di in range(3) for sign in [1, -1]}
KMAX_R = 1000000000
for start in range(1, KMAX_R + 1, 10000000):
    kk = np.arange(start, min(start + 10000000, KMAX_R + 1), dtype=float)
    kld = kk.astype(np.longdouble)
    ee = np.array(beta_ld * kld - np.round(beta_ld * kld), dtype=float)
    ae = np.abs(ee)
    rem = ~(((kk <= 1e7) & (ae < 0.03)) | ((kk > 1e7) & (ae < 2e-5)))
    kk_r, ee_r, ae_r = kk[rem], ee[rem], ae[rem]
    di = np.where(kk_r <= 1e7, 0, np.where(kk_r <= 1e8, 1, 2))
    idx = np.floor((np.log10(ae_r) - logeps_grid[0]) / dlog).astype(int)
    valid = (idx >= 0) & (idx < N_G)
    for d_ in range(3):
        for sign in [1, -1]:
            m_ = valid & (di == d_) & ((ee_r > 0) if sign > 0 else (ee_r < 0))
            if m_.any():
                weights[(d_, sign)] += np.bincount(
                    idx[m_], weights=1.0 / kk_r[m_], minlength=N_G)
log("remaining-peak binning to k=1e9 done")


def R_sums(eps_lo=0.0, eps_hi=1.0, decades=(0, 1, 2)):
    """sum_{remaining, eps_lo<=|eps|<eps_hi} alloc_j approx, j=1..4."""
    m_ = (eps_pos >= eps_lo) & (eps_pos < eps_hi)
    out = np.zeros(4)
    for di in decades:
        for sign in [1, -1]:
            w = weights[(di, sign)][m_]
            for j in range(4):
                out[j] += np.sum(w * G_by_sign[sign][j][m_])
    return out


print("\nremaining alloc sums R_j (G(eps)/k, k<=1e9, ultra excluded):")
R_by_decade = []
for di, lab in enumerate(["k<=1e7", "1e7<k<=1e8", "1e8<k<=1e9"]):
    R_by_decade.append(R_sums(decades=(di,)))
    print(f"  {lab:12s}: " + " ".join(f"R{j+1}={R_by_decade[di][j]:+.6f}"
                                      for j in range(4)))
R_tot = R_sums()
print(f"  {'total':12s}: " + " ".join(f"R{j+1}={R_tot[j]:+.6f}"
                                      for j in range(4)))
for lo_, hi_ in [(2e-5, 1e-4), (1e-4, 3e-4), (3e-4, 1e-3), (1e-3, 3e-3),
                 (3e-3, 0.03), (0.03, 0.2)]:
    Rb = R_sums(lo_, hi_)
    print(f"  eps band {lo_:g}-{hi_:g}: R1={Rb[0]:+.6f} R2={Rb[1]:+.6f} "
          f"R3={Rb[2]:+.6f} R4={Rb[3]:+.3f}")

# exact-vs-G check on remaining peaks with moderate eps
kk = np.arange(100001, 200001, dtype=float)
ee = BETA * kk - np.round(BETA * kk)
sel = (np.abs(ee) >= 0.03) & (np.abs(ee) <= 0.12)
lam_s, Ak_s, coeffs_s = build_peaks(kk[sel], ee[sel], Rmax=4)
alloc_exact = allocs_of(lam_s, Ak_s, coeffs_s, ncoef=3)
for j in range(4):
    g_approx = np.array([
        np.interp(math.log10(abs(e)), logeps_grid,
                  G_by_sign[1 if e > 0 else -1][j]) / k_
        for e, k_ in zip(ee[sel], kk[sel])])
    print(f"alloc{j+1} exact-vs-G/k, k~1.5e5, 0.03<=|eps|<=0.12: "
          f"exact sum={alloc_exact[j].sum():+.6f} "
          f"G sum={g_approx.sum():+.6f}")

# ------------------------------------------------ conversion to A3_smooth
# Primary fit: mu in [1e-4, 0.005], deg3, half powers B'..B4' subtracted.
coef_p, rms_p, _ = fit_F(Fsub, 1e-4, 0.005, 3)
A1_fit, a1_fit, a2_fit, a3_fit = coef_p
print(f"\nprimary fit mu 1e-4..0.005 deg3: A1={A1_fit:.6f} "
      f"a1={a1_fit:.4f} a2={a2_fit:.4f} a3={a3_fit:.2f} rms={rms_p:.2e}")
# remaining alloc after also removing Q (Delta-subtracted exactly)
R_rem = R_tot - np.array([alloc_Q[j].sum() for j in range(4)])
print("R'_j (remaining after P/U/Uext/Q, k<=1e9): "
      + " ".join(f"R'{j+1}={R_rem[j]:+.6f}" for j in range(4)))
alloc1_sub = (alloc_P[0].sum() + alloc_U[0].sum()
              + alloc_Uext[0].sum() + alloc_Q[0].sum())
A1_smooth = A1_fit - alloc1_sub - R_rem[0]
a1_smooth = a1_fit - (R_rem[1] - R_rem[0] / 2)
a2_smooth = a2_fit - (R_rem[2] - R_rem[1] + R_rem[0] / 6)
# NOTE: a3_fit is an *effective* polynomial coefficient over
# mu>=1e-4.  The formal Taylor correction R'4=-91 is NOT subtracted:
# remaining peaks have Taylor radius |lam|<<mu over most of the fit
# range, and their actual Delta(mu)/mu shape is <~1e-7 (cf. Delta_Q),
# so the effective a3 correction is O(few), not R'4.  a3_smooth is
# therefore only estimated to +-10 (fit range/degree spread), which
# suffices for the c4 magnitude estimate below.  (For a1/a2 the
# Taylor corrections are small and effective-vs-Taylor differences
# were checked via Q/Uext shape fits: <~0.02 in a2.)
a3_smooth = a3_fit
A2_KNOWN = 13.4573287  # extra6 A2_smooth
A2_smooth_abel = a1_smooth + A1_smooth / 2
A3_smooth = a2_smooth + A2_KNOWN - A1_smooth / 6
A3_smooth_alt = a2_smooth + A2_smooth_abel - A1_smooth / 6
print(f"A1_smooth={A1_smooth:.6f} a1_smooth={a1_smooth:.4f} "
      f"a2_smooth={a2_smooth:.4f} a3_smooth={a3_smooth:.2f}")
print(f"calibration: A2_smooth Abel={A2_smooth_abel:.6f} vs known "
      f"{A2_KNOWN:.6f} (diff {A2_smooth_abel - A2_KNOWN:+.6f})")
print(f"A3_smooth (Abel, known A2) = {A3_smooth:.4f}")
print(f"A3_smooth (Abel, Abel A2)  = {A3_smooth_alt:.4f}")
print(f"prediction midday2: A3_smooth~=49.08, A3_bg fitted=52.48, "
      f"alloc3_nonsmall(0.005)=3.398")
# A3_bg implied by Abel: A3_smooth + alloc3 nonsmall (all peaks, thr=0.005;
# |lam|>0.005 <=> |eps|>~0.000304 for remaining peaks)
alloc3_ns = (alloc_P[2][idx_Sex][np.abs(lam_Sex) > 0.005].sum()
             + alloc_P[2][(~in_Sex) & (np.abs(lam_P) > 0.005)].sum()
             + R_sums(0.000304, 1.0)[2])
print(f"alloc3 nonsmall all peaks (thr=0.005) = {alloc3_ns:.4f}; "
      f"A3_bg Abel-implied = {A3_smooth + alloc3_ns:.4f} vs fitted 52.48")

# ------------------------------------- c4_bg estimate / fitted-A3b bias
# A4_smooth from a3_smooth: a3_smooth = A4s -3/2 A3s +7/12 A2s -A1s/24
A4_smooth = a3_smooth + 1.5 * A3_smooth - 7 * A2_KNOWN / 12 \
    + A1_smooth / 24
# B4 (t^{9/2} coeff) by mu->t series conversion; validates B,B2,B3
mu_coeff = {1: s1, 2: A1_smooth, 3: Bp[0], 4: a1_smooth, 5: Bp[1],
            6: a2_smooth, 7: Bp[2], 8: a3_smooth, 9: Bp[3], 11: Bp[4]}
N_SER = 12


def _series_pow(base, p):
    u = np.zeros(N_SER)
    u[:N_SER - 2] = base[2:]
    v = u.copy()
    v[0] -= 1
    logu = np.zeros(N_SER)
    term = np.zeros(N_SER)
    term[0] = 1
    for m_ in range(1, N_SER):
        term = np.convolve(term, v)[:N_SER]
        logu += ((-1)**(m_ + 1)) * term / m_
    expl = np.zeros(N_SER)
    term = np.zeros(N_SER)
    term[0] = 1
    for m_ in range(N_SER):
        if m_ > 0:
            term = np.convolve(term, p * logu)[:N_SER] / m_
        expl += term
    out = np.zeros(N_SER)
    shift = int(round(2 * p))
    out[shift:] = expl[:N_SER - shift]
    return out


_base = np.zeros(N_SER)
for i in range(1, 6):
    _base[2 * i] = 1.0 / i
t_coeff = np.zeros(N_SER)
for k_, c_ in mu_coeff.items():
    t_coeff += c_ * _series_pow(_base, k_ / 2)
B_coef = C * math.sqrt(math.pi) * (-0.5 + 4 * d1 / 3)
B2_coef = C * math.sqrt(math.pi) * (-13 / 48 + d1 - 8 * d2 / 15)
B3_coef = C * math.sqrt(math.pi) * (-35 / 192 + 19 * d1 / 24
                                    - 2 * d2 / 3 + 16 * d3 / 105)
print(f"\nt-series conversion check: B {t_coeff[3]:.6f} vs {B_coef:.6f}; "
      f"B2 {t_coeff[5]:.6f} vs {B2_coef:.6f}; "
      f"B3 {t_coeff[7]:.6f} vs {B3_coef:.6f}")
assert abs(t_coeff[3] - B_coef) < 1e-9
assert abs(t_coeff[5] - B2_coef) < 1e-8
assert abs(t_coeff[7] - B3_coef) < 1e-7
B4_coef = t_coeff[9]
print(f"A4_smooth={A4_smooth:.2f} B4={B4_coef:.2f} "
      f"(t-series A4 check {t_coeff[8]:.2f})")


def c_gamma(alpha, j):
    """c_j(alpha) in [w^n](1-w)^alpha ~ n^{-alpha-1}/Gamma(-alpha)
    (1 + c1/n + c2/n^2 + ...), via Bernoulli log-Gamma expansion."""
    # L1..L4 from log Gamma(n-alpha)-logGamma(n+1)+(alpha+1)log n
    a_ = alpha
    L = [a_ * (a_ + 1) / 2,
         a_ * (a_ + 1) * (2 * a_ + 1) / 12,
         a_**2 * (a_ + 1)**2 / 12,
         a_ * (a_ + 1) * (2 * a_ + 1) * (3 * a_**2 + 3 * a_ - 1) / 120]
    c = [L[0],
         L[1] + L[0]**2 / 2,
         L[2] + L[0] * L[1] + L[0]**3 / 6,
         L[3] + L[0] * L[2] + L[1]**2 / 2 + L[0]**2 * L[1] / 2
         + L[0]**4 / 24]
    return c[j - 1]


# validate c_gamma against direct Gamma ratio at n=20000, alpha=1/2
for alpha in [0.5, 1.5]:
    n_ = 20000
    ratio = math.exp(gammaln(n_ - alpha) - gammaln(n_ + 1)) \
        * n_**(alpha + 1)
    pred = 1 + sum(c_gamma(alpha, j) / n_**j for j in range(1, 5))
    print(f"c_gamma alpha={alpha}: ratio-pred at n=20000: {ratio-pred:.2e}")
    assert abs(ratio - pred) < 1e-10


def c_bg(A1b, A2b, A3b, A4b):
    """Background coefficients c1..c4 (formal pattern of extra7/midday2):
    c_j = sum_{i=0}^j (-1)^i ((2i+1)!!/2^i) coeff_{2i+1} c_{j-i}((2i+1)/2),
    coeff_1 := 1, coeff_{2i+1} = e_{2i+1}/s1, e = exp(sum a_k x^k),
    a = (0,s1,A1b,B,A2b,B2,A3b,B3,A4b,B4).  Reproduces midday2 c3 formula.
    """
    a_arr = [0, s1, A1b, B_coef, A2b, B2_coef, A3b, B3_coef, A4b, B4_coef]
    e = [1.0]
    for m_ in range(1, 10):
        e.append(sum(k_ * a_arr[k_] * e[m_ - k_]
                     for k_ in range(1, m_ + 1)) / m_)
    coeff = {1: 1.0, 3: e[3] / s1, 5: e[5] / s1, 7: e[7] / s1,
             9: e[9] / s1}
    out = []
    for j in range(1, 5):
        tot = 0.0
        for i in range(j + 1):
            dfact = math.prod(range(1, 2 * i + 2, 2))  # (2i+1)!!
            cterm = 1.0 if j - i == 0 else c_gamma((2 * i + 1) / 2, j - i)
            tot += (-1)**i * (dfact / 2**i) * coeff[2 * i + 1] * cterm
        out.append(tot)
    return out


# A_jb (thr=0.005): smooth + alloc_j nonsmall over all peaks
alloc_ns_all = []
for j in range(4):
    alloc_ns_all.append(
        alloc_P[j][idx_Sex][np.abs(lam_Sex) > 0.005].sum()
        + alloc_P[j][(~in_Sex) & (np.abs(lam_P) > 0.005)].sum()
        + R_sums(0.000304, 1.0)[j])
A_b = [A1_smooth + alloc_ns_all[0], A2_KNOWN + alloc_ns_all[1],
       A3_smooth + alloc_ns_all[2], A4_smooth + alloc_ns_all[3]]
print("A_b (thr=0.005, Abel): " + " ".join(f"{x:.4f}" for x in A_b))
c_vals = c_bg(*A_b)
print("c_bg Abel: " + " ".join(f"c{j+1}={c_vals[j]:.3f}" for j in range(4)))
c_vals_fit = c_bg(A_b[0], A_b[1], 52.48, A_b[3])
print("c_bg with fitted A3b=52.48: "
      + " ".join(f"c{j+1}={c_vals_fit[j]:.3f}" for j in range(4)))
# effective bias in fitted A3b from omitting c4/n^4 over fit windows:
# resid ~ delta_c3/n^3 + c4/n^4, delta_c3 = -c4 <1/n>_w,
# delta_A3 = -delta_c3/13.125 (dc3/dA3 = -105/8)
for lo_, hi_ in [(500, 2000), (500, 5000), (1000, 20000)]:
    n_ = np.arange(lo_, hi_ + 1, 50, dtype=float)
    ratio = np.sum(n_**-7) / np.sum(n_**-6)
    print(f"omitted-c4 bias window {lo_}..{hi_}: <1/n>_w={ratio:.6f} "
          f"delta_c3={-c_vals[3] * ratio:+.1f} "
          f"delta_A3b={c_vals[3] * ratio / 13.125:+.2f} "
          f"(fitted A3b biased low by this if c4 omitted)")

print(f"\n[total {time.time()-T0:.1f}s]")
