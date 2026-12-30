#!/usr/bin/env python3
"""
Track B extra11 29 Dec 2026 (afternoon): uniform tail model with
j+l<=9 including the c4/n^4 background term; test of the 14:00 Abel
result A3_smooth=65.77+-0.3 (implied A3_bg~69.16, c3_bg~-4377)
against the midday2 fitted model (j+l<=7, A3_bg fitted 52.48).

Almost-all (density) analysis only; Prob(tau>n)>0 for all n; nothing
here rules out a single divergent orbit, and this is not a proof of
the Collatz conjecture.

Inherited setup (midday/midday2/1400): exact tail data to n=20000 via
renewal recursion (cache trackB_midday_cache.npz, GRID step 25,
rel_all, peak sets S/ex/ultra, c1 Abel fixed, A2_smooth known);
uniform model thr=0.005, exact kernels for odd/odd j+l<=7 (as
midday2), leading-F kernels for odd/odd j+l=8 (exact recurrence is
numerically noisy there at small lam -- per-kernel diff vs convolution
up to ~1e-8 at lam=1e-4, n=20000 for (1,9), while the true kernel is
~1e-17 and the whole j+l=8,9 uniform contribution is tiny in the
model; F0 error vs convolution <=~1e-12 per kernel on samples, so
weighted error <<1e-11), exact shifted-ratio kernels for mixed parity.

New here:
 1. Next saddle coefficient u_k (peak factor 1+f/m+h/m^2+q/m^3+u/m^4)
    by the general Laplace enumeration at Rmax=4 (1400 code);
    u_0=d4=14419.102 checked.
 2. b8, b9 peak coefficients, derived by the same t=1-w expansion
    that gives b0..b7 (validated by reproducing b0..b7 exactly):
      even b_{2m}: analytic part, [t^m] sum_j zeta(s-j)(-tau)^j/j!,
        tau=-ln(1-t), s=3/2+i, coeff (1,f,h,q,u);
        b8/C = sum_i c_i[-zeta(s-1)/4 + 11 zeta(s-2)/24
                          - zeta(s-3)/4 + zeta(s-4)/24].
      odd b_{2m+1}: singular part,
        b_{2m+1}=C sqrt(pi) sum_i c_i g_i [t^{m-i}](1+u)^{i+1/2},
        u=tau/t-1, g_i=Gamma(-1/2-i)/sqrt(pi);
        b9 = C sqrt(pi)[-6271/46080 + 21f/32 - 25h/36 + 4q/15
                         - 32u/945].
    Same odd formula with c_i=d_i gives B,B2,B3,B4 (B4~-873.30).
 3. a8=A4_bg, a9=B4 in e=exp(sum a_k x^k); c1..c4 by the formal
    c_bg pattern of 1400 (validated: reproduces midday2 c1/c2/c3).
    Model is affine in (A3_bg,A4_bg) (checked), so fits are exact
    linear least squares on basis derivatives.
 4. Variants isolating the omitted terms: old j+l<=7; +c4 only;
    j+l<=8; j+l<=9 without c4; j+l<=9+c4 with A4_bg fixed at the
    Abel-implied value (fit A3_bg only); joint (A3_bg,A4_bg) fit;
    no-fit Abel point.  Projection decomposition of the fitted-A3b
    bias into c4 / j+l=8 / j+l=9 pieces.  Sensitivities: A4_bg+-10
    (A4_smooth effective uncertainty), u in lower b_l / bookkeeping,
    free extra c5/n^5 (next omitted background term).

Error framing: fitted vs derived quantities are labelled; uncertainties
are systematic/numerical stability estimates, NOT rigorous bounds.
Background/peak decomposition and Spitzer identity are formal/cited
as before.
"""
import math
import os
import time
from fractions import Fraction as Fr

import numpy as np
from scipy.special import iv, gamma, gammaln, zeta as sp_zeta

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "..", "..", "trackB_midday_cache.npz")
assert os.path.exists(CACHE), "run experiments/track-b/trackB_2026-12-29_midday.py first"
d = np.load(CACHE)
GRID, rel_all, p_final = d["GRID"], d["rel_all"], d["p_final"]
C_BR, s1, C1 = float(d["C"][0]), float(d["s1"][0]), float(d["C1_NEW"][0])
d1v, d2v = float(d["d1"][0]), float(d["d2"][0])
Bv, B2v = float(d["Bcoef"][0]), float(d["B2coef"][0])
A1_ABEL, A2_smooth = float(d["A1_ABEL"][0]), float(d["A2_smooth"][0])
UG = GRID[::2]                      # n=500..20000 step 50, as midday2
REL = rel_all[UG.astype(int)]
WINDOWS = [(500, 2000), (500, 5000), (1000, 2000), (1000, 20000),
           (500, 20000), (10000, 20000)]
THR = 0.005

# Abel inputs from reports/track-b/trackB_2026-12-29_1400.md (systematic, not rigorous)
A1_smooth_abel = 3.640871
A3_smooth_abel = 65.773             # +-0.3 systematic
A3b_abel = 69.1641                  # A3_smooth + alloc3 nonsmall (all peaks)
A4_smooth_abel = 375.85             # effective, +-10
A4b_abel = 34.9817                 # A4_smooth + alloc4 nonsmall (all peaks)
A_b_abel = [3.6444, 13.5301, A3b_abel, A4b_abel]
print(f"C_BR={C_BR:.9f} s1={s1:.9f} c1_abel={C1:.6f} "
      f"A1_ABEL(total)={A1_ABEL:.6f} A2_smooth={A2_smooth:.7f}")


def log(msg):
    print(f"[{time.time()-T0:6.1f}s] {msg}", flush=True)


def rms(r, lo, hi):
    m = (UG >= lo) & (UG <= hi)
    return float(np.sqrt(np.mean(r[m]**2)))


# ================================================================
# Saddle / Laplace coefficients f,h,q,u (1400 code, Rmax=4)
# ================================================================
BETA = math.log2(1.5)
LN2 = math.log(2.0)


def dlogf_stage(kappa):
    u, v = 1.5**kappa, 2.0**(kappa + 1)
    return (math.log(1.5) + u * math.log(1.5) / (2.0 - u)
            - v * LN2 / (v - 1.0))


lo_, hi_ = 1e-9, 0.999999
for _ in range(200):
    mid = 0.5 * (lo_ + hi_)
    if dlogf_stage(mid) < 0:
        lo_ = mid
    else:
        hi_ = mid
K0 = 0.5 * (lo_ + hi_)
a_tilt = K0 * LN2
rU, rs = 1.5**K0 / 2.0, 2.0**(-(K0 + 1))
mus = 1.0 / (1.0 - rs)
vars_ = rs / (1.0 - rs)**2
sig2 = vars_ + BETA**2 * rU / (1.0 - rU)**2
sig = math.sqrt(sig2)
print(f"tilt: kappa0={K0:.12f} a={a_tilt:.9f} "
      f"C check={1.0/(a_tilt*math.sqrt(2*math.pi*sig2)):.9f} vs {C_BR:.9f}")


def saddle_eps(eps):
    eps = np.asarray(eps, dtype=float)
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


def laplace_coeffs(theta, wU_, ws_, Rmax=4):
    """Coeffs of m^-1..m^-Rmax in peak factor (f,h,q,u)."""
    dU = _poly_derivs(wU_, 1j * BETA)
    dS = _poly_derivs(ws_, -1j)
    g = {j: 1j * BETA * dU[j - 2] - 1j * dS[j - 2]
         for j in range(2, 2 * Rmax + 3)}
    sigk2 = -g[2]
    den = a_tilt + 1j * np.asarray(theta, dtype=complex)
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
    np.array([rs / (1 - rs) + 0j]), Rmax=4)]
d1, d2, d3, d4 = d_coefs
print(f"d1..d4 = {d1:.9f} {d2:.9f} {d3:.6f} {d4:.3f}")
assert abs(d1 - d1v) < 1e-9 and abs(d2 - d2v) < 1e-9
assert abs(d3 + 603.471364) < 1e-6 and abs(d4 - 14419.102) < 0.01
# Rmax extension does not disturb lower coefficients
chk3 = laplace_coeffs(np.array([3.7j]), np.array([0.4 + 0.2j]),
                      np.array([0.3 - 0.1j]), Rmax=3)
chk4 = laplace_coeffs(np.array([3.7j]), np.array([0.4 + 0.2j]),
                      np.array([0.3 - 0.1j]), Rmax=4)
assert max(abs(chk3[i][0] - chk4[i][0]) for i in range(3)) < 1e-12


def build_peaks(k_list):
    k_list = np.asarray(k_list, dtype=float)
    eps = BETA * k_list - np.round(BETA * k_list)
    lam, delta, g2, wU_, ws_ = saddle_eps(eps)
    theta = 2 * np.pi * k_list + delta
    Ak = (a_tilt / (a_tilt + 1j * theta)) * (sig / np.sqrt(-g2))
    coeffs = laplace_coeffs(theta, wU_, ws_, Rmax=4)   # f,h,q,u
    return lam, Ak, coeffs


# ================================================================
# b_l derivation (exact rational series) + B,B2,B3,B4
# ================================================================
# tau = -ln(1-t) = t + t^2/2 + ...;  u = tau/t - 1
_U = [Fr(0)] + [Fr(1, m + 1) for m in range(1, 7)]     # coeff of t^m
_TAU = [Fr(0)] + [Fr(1, m) for m in range(1, 7)]


def _series_mul(A, B, N=6):
    out = [Fr(0)] * (N + 1)
    for i in range(N + 1):
        for j in range(N + 1 - i):
            out[i + j] += A[i] * B[j]
    return out


def _one_plus_u_pow(p, N=6):
    """Series of (1+u)^p, p a Fraction, to t^N (exact rationals)."""
    out = [Fr(0)] * (N + 1)
    out[0] = Fr(1)
    upow = [Fr(0)] * (N + 1)
    upow[0] = Fr(1)
    binom = Fr(1)
    for k in range(1, N + 1):
        binom *= (p - (k - 1)) / k
        upow = _series_mul(upow, _U, N)
        for i in range(N + 1):
            out[i] += binom * upow[i]
    return out


_G = [Fr(-2)]                       # Gamma(-1/2-i)/sqrt(pi)
for _i in range(1, 6):
    _G.append(_G[-1] / (Fr(-1, 2) - _i))
ODD_COEF = {}                       # m -> [coeff of c_i in b_{2m+1}/(C sqrtpi)]
for m in range(5):
    ODD_COEF[m] = [_G[i] * _one_plus_u_pow(Fr(2 * i + 1, 2))[m - i]
                   if i <= m else Fr(0) for i in range(5)]
# even: E[m][j] = [t^m] (-tau)^j/j!
EVEN_E = [[Fr(0)] * 7 for _ in range(5)]
_taupow = [Fr(0)] * 7
_taupow[0] = Fr(1)
for j in range(7):
    if j > 0:
        _taupow = _series_mul(_taupow, _TAU)
    for m in range(5):
        EVEN_E[m][j] = (-1)**j * _taupow[m] / math.factorial(j)

print("\nodd b coefficients b_{2m+1}/(C sqrtpi), coeffs of (1,f,h,q,u):")
for m in range(5):
    print(f"  b{2*m+1}: " + " ".join(str(c) for c in ODD_COEF[m]))
print("even b8/C zeta coefficients per term i (s=3/2+i): "
      + " ".join(f"[t^4](-tau)^{j}/{j}!={EVEN_E[4][j]}" for j in range(7)
                 if EVEN_E[4][j] != 0))
assert ODD_COEF[4] == [Fr(-6271, 46080), Fr(21, 32), Fr(-25, 36),
                       Fr(4, 15), Fr(-32, 945)]
assert [EVEN_E[4][j] for j in range(1, 5)] == \
    [Fr(-1, 4), Fr(11, 24), Fr(-1, 4), Fr(1, 24)]


def b_list(fk, hk, qk, uk, use_u_lower=True):
    """b_0..b_9 arrays.  use_u_lower=False: u only in b8/b9 (strict
    extension of midday2 bookkeeping); True: u everywhere."""
    c = [np.ones_like(fk), fk, hk, qk, uk]
    b = [None] * 10
    for m in range(5):                       # even b_{2m}
        tot = np.zeros_like(fk)
        for i in range(5):
            if i == 4 and not use_u_lower and m < 4:
                continue
            s = 1.5 + i
            zsum = sum(float(EVEN_E[m][j]) * float(sp_zeta(s - j))
                       for j in range(7) if EVEN_E[m][j] != 0)
            tot = tot + c[i] * zsum
        b[2 * m] = C_BR * tot
    for m in range(5):                       # odd b_{2m+1}
        tot = np.zeros_like(fk)
        for i in range(5):
            if ODD_COEF[m][i] != 0:
                tot = tot + c[i] * float(ODD_COEF[m][i])
        b[2 * m + 1] = C_BR * math.sqrt(math.pi) * tot
    b[1] = np.full_like(fk, s1)              # exact, as midday2
    return b


# validate b0..b7 against midday2 explicit formulas (u=0)
_rng = np.random.default_rng(1)
_fk = _rng.normal(size=5) + 1j * _rng.normal(size=5)
_hk = _rng.normal(size=5) + 1j * _rng.normal(size=5)
_qk = _rng.normal(size=5) + 1j * _rng.normal(size=5)
_zz = lambda s: float(sp_zeta(s))
_sqpi = math.sqrt(math.pi)
_b_old = [
    C_BR * (_zz(1.5) + _fk * _zz(2.5) + _hk * _zz(3.5) + _qk * _zz(4.5)),
    np.full(5, s1, dtype=complex),
    C_BR * (-_zz(0.5) - _fk * _zz(1.5) - _hk * _zz(2.5) - _qk * _zz(3.5)),
    C_BR * _sqpi * (-0.5 + 4 * _fk / 3),
    C_BR * (-_zz(0.5) / 2 + _zz(-0.5) / 2
            + _fk * (-_zz(1.5) / 2 + _zz(0.5) / 2)
            + _hk * (-_zz(2.5) / 2 + _zz(1.5) / 2)
            + _qk * (-_zz(3.5) / 2 + _zz(2.5) / 2)),
    C_BR * _sqpi * (-13 / 48 + _fk - 8 * _hk / 15),
    C_BR * ((-_zz(0.5) / 3 + _zz(-0.5) / 2 - _zz(-1.5) / 6)
            + _fk * (-_zz(1.5) / 3 + _zz(0.5) / 2 - _zz(-0.5) / 6)
            + _hk * (-_zz(2.5) / 3 + _zz(1.5) / 2 - _zz(0.5) / 6)
            + _qk * (-_zz(3.5) / 3 + _zz(2.5) / 2 - _zz(1.5) / 6)),
    C_BR * _sqpi * (-35 / 192 + 19 * _fk / 24 - 2 * _hk / 3
                    + 16 * _qk / 105),
]
_b_new = b_list(_fk, _hk, _qk, np.zeros(5, dtype=complex))
for _l in range(8):
    assert np.max(np.abs(_b_new[_l] - _b_old[_l])) < 1e-12, _l
print("b0..b7 reproduced from series derivation (u=0): OK")

# B,B2,B3,B4 from odd formula with c_i=d_i
_dall = [1.0, d1, d2, d3, d4]
Bcoef = [C_BR * _sqpi * sum(float(ODD_COEF[m][i]) * _dall[i]
                            for i in range(5)) for m in range(5)]
print(f"a_odd: s1={Bcoef[0]:.6f} B={Bcoef[1]:.6f} B2={Bcoef[2]:.6f} "
      f"B3={Bcoef[3]:.6f} B4={Bcoef[4]:.4f}")
assert abs(Bcoef[0] - s1) < 1e-12 and abs(Bcoef[1] - Bv) < 1e-9
assert abs(Bcoef[2] - B2v) < 1e-9 and abs(Bcoef[3] + 152.989) < 0.01
assert abs(Bcoef[4] + 873.30) < 0.05
B3v, B4v = Bcoef[3], Bcoef[4]

# ================================================================
# Li_s(e^-mu) and alloc_1..4
# ================================================================
_LI = {}


def li_small(s, mu):
    if s not in _LI:
        _LI[s] = ([float(sp_zeta(s - j)) for j in range(15)],
                  float(gamma(1 - s)))
    coeff, gam = _LI[s]
    mu = np.asarray(mu, dtype=complex)
    total = gam * mu**(s - 1)
    term = np.ones_like(mu)
    for j, zv in enumerate(coeff):
        if j > 0:
            term = term * (-mu) / j
        total = total + zv * term
    return total


def allocs_of(lam, Ak, coeffs, ncoef=3):
    """alloc_1..alloc_4 (pair sums 2Re); coeffs=[f,h,q,u], ncoef terms
    beyond the leading 1.  Formulas as 1400 allocs_of."""
    nu = -lam
    L = {s: li_small(s, nu) for s in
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
    signs = [-1, 1, 1, 1]
    return [2 * np.real(C_BR * Ak * signs[j] * out[j]) for j in range(4)]


# ================================================================
# Kernels: exact recurrence (odd/odd), shifted ratio (mixed parity)
# ================================================================
def K_exact_recurrence(alpha, beta, lam_arr, n_grid):
    lam_arr = np.asarray(lam_arr, dtype=complex)
    el = np.exp(lam_arr)
    B_prev = np.ones_like(lam_arr)
    B_cur = -alpha - beta * el
    out = {}
    nset = {int(n): i for i, n in enumerate(n_grid)}
    if 0 in nset:
        out[0] = B_prev.copy()
    if 1 in nset:
        out[1] = B_cur.copy()
    tmp1 = np.empty_like(lam_arr)
    tmp2 = np.empty_like(lam_arr)
    for n in range(1, int(max(n_grid))):
        # ((1+el)n-(alpha+beta el))B_cur - el(n-1-alpha-beta)B_prev, /(n+1)
        np.multiply(el, B_cur, out=tmp1)
        np.multiply(el, B_prev, out=tmp2)
        B_next = (n * B_cur + n * tmp1 - alpha * B_cur - beta * tmp1
                  - n * tmp2 + (1 + alpha + beta) * tmp2) / (n + 1)
        B_prev, B_cur = B_cur, B_next
        if n + 1 in nset:
            out[n + 1] = B_cur.copy()
    res = np.empty((len(n_grid), len(lam_arr)), dtype=complex)
    for i, n in enumerate(n_grid):
        res[i] = out[int(n)] * gamma(-0.5) * float(n)**1.5
    return res


def coeff_alpha(alpha, N):
    c = np.empty(N + 1)
    c[0] = 1.0
    for i in range(N):
        c[i + 1] = c[i] * (i - alpha) / (i + 1)
    return c


def K_exact_conv(j, l, n, lam):
    ca = coeff_alpha(j / 2, n)
    cb = coeff_alpha(l / 2, n) * np.exp(lam * np.arange(n + 1))
    return np.sum(cb * ca[::-1]) / (n**-1.5 / gamma(-0.5))


# --- F_{j/2,l/2}(z) leading uniform kernel (midday2 F_gen/moment)
def _poly_mul_u(P, k=1):
    return np.concatenate([np.zeros(k), P])


def _poly_deriv_u(P):
    if len(P) <= 1:
        return np.zeros(1)
    return np.array([i * P[i] for i in range(1, len(P))], dtype=float)


def _poly_add(P, Q, s=1.0):
    n = max(len(P), len(Q))
    out = np.zeros(n)
    out[:len(P)] += P
    out[:len(Q)] += s * Q
    return out


_MOM = [(np.zeros(1), np.array([0.0, 1.0]))]
for _m in range(1, 10):
    P, Q = _MOM[-1]
    Pn = _poly_add(Q, _poly_mul_u(_poly_deriv_u(P), 2), s=-1.0)
    Qn = _poly_add(_poly_add(P, _poly_mul_u(Q, 1), s=-1.0),
                   _poly_mul_u(_poly_deriv_u(Q), 2), s=-1.0)
    _MOM.append((Pn, Qn))


def moment(m, z, I0=None, I1=None):
    z = np.asarray(z, dtype=complex)
    a = z / 2
    u = 1.0 / a
    if I0 is None:
        I0, I1 = iv(0, a), iv(1, a)
    P, Q = _MOM[m]
    Pv = sum(c * u**i for i, c in enumerate(P))
    Qv = sum(c * u**i for i, c in enumerate(Q))
    return math.pi * (Pv * I0 + Qv * I1)


def F_gen(j, l, z):
    """F_{j/2,l/2}(z), j,l odd positive. Series for |z|<0.5."""
    z = np.asarray(z, dtype=complex)
    alpha, beta = j / 2, l / 2
    Ccoef = gamma(-0.5) / (gamma(-alpha) * gamma(alpha + 1)
                           * (-1)**(alpha + beta + 1))
    out = np.empty_like(z)
    small = np.abs(z) < 0.5
    if np.any(small):
        zs = z[small]
        tot = np.zeros_like(zs)
        term = np.ones_like(zs)
        for p in range(40):
            if p > 0:
                term = term * zs
            tot += term * math.exp(
                gammaln(alpha + 1 + p) + gammaln(beta + 1)
                - gammaln(alpha + beta + 2 + p) - gammaln(p + 1))
        out[small] = Ccoef * zs**(alpha + beta + 1) * tot
    if np.any(~small):
        zb = z[~small]
        pa = np.array([math.comb((j - 1) // 2, i)
                       for i in range((j - 1) // 2 + 1)], dtype=float)
        pb = np.array([math.comb((l - 1) // 2, i) * (-1)**i
                       for i in range((l - 1) // 2 + 1)], dtype=float)
        poly = np.convolve(pa, pb)
        a_ = zb / 2
        I0_, I1_ = iv(0, a_), iv(1, a_)
        integ = sum(c * moment(m, zb, I0_, I1_)
                    for m, c in enumerate(poly))
        I = 2.0**(-alpha - beta - 1) * np.exp(zb / 2) * integ
        out[~small] = Ccoef * zb**(alpha + beta + 1) * I
    return out


def c_coefs(a):
    L1 = a * (a + 1) / 2
    L2 = a * (a + 1) * (2 * a + 1) / 12
    L3 = a**2 * (a + 1)**2 / 12
    return L1, L2 + L1**2 / 2, L3 + L1 * L2 + L1**3 / 6


def K_F0(j, l, n, lam):
    """Leading-F kernel n^{1/2-(j+l)/2} F_{j/2,l/2}(n lam), scalar n."""
    return n**(0.5 - (j + l) / 2) * F_gen(j, l, np.asarray(n * lam,
                                                           dtype=complex))


RATIO = {a: float(gamma(-0.5) / gamma(-a))
         for a in [0.5, 1.5, 2.5, 3.5, 4.5]}
print(f"RATIO gamma(-1/2)/gamma(-alpha): {RATIO}")
assert abs(RATIO[4.5] - 945 / 16) < 1e-12


def shifted_ratio(grid, r, alpha):
    N = grid - r
    return grid**1.5 * RATIO[alpha] * np.exp(
        gammaln(N - alpha) - gammaln(N + 1))


def kernel_mixed(j, l, grid, lam_chunk):
    """Exact K_{j/2,l/2} for mixed parity (midday2 kernel_K_F)."""
    alpha, beta = j / 2, l / 2
    n = grid[:, None]
    L = lam_chunk[None, :]
    if j % 2 == 0 and l % 2 == 1:
        out = np.zeros((len(grid), len(lam_chunk)), dtype=complex)
        for r in range(int(alpha) + 1):
            out += (math.comb(int(alpha), r) * (-1)**r
                    * shifted_ratio(grid, r, beta)[:, None]
                    * np.exp(L * (n - r)))
        return out
    if j % 2 == 1 and l % 2 == 0:
        out = np.zeros((len(grid), len(lam_chunk)), dtype=complex)
        for r in range(int(beta) + 1):
            out += (math.comb(int(beta), r)
                    * shifted_ratio(grid, r, alpha)[:, None]
                    * (-np.exp(L))**r)
        return out
    raise ValueError((j, l))


print("\nkernel checks vs convolution:")
for (j, l) in [(1, 1), (3, 1), (1, 3), (5, 1), (1, 5), (3, 3),
               (7, 1), (1, 7)]:
    for n, lam in [(500, 0.004j), (2000, -0.0002 + 0.004j),
                   (20000, 0.001037j)]:
        Kc = K_exact_conv(j, l, n, lam)
        Kr = K_exact_recurrence(j / 2, l / 2, np.array([lam]),
                                np.array([float(n)]))[0, 0]
        print(f"  exact-rec j={j} l={l} n={n} lam={lam}: conv={Kc:.6e} "
              f"rec={Kr:.6e} diff={abs(Kc-Kr):.3e}")
        assert abs(Kc - Kr) < 1e-9 * max(1.0, abs(Kc)) + 1e-11
# j+l=8 odd/odd (plus sum-10 samples): F0 vs convolution; exact recurrence noise shown
for (j, l) in [(1, 9), (9, 1), (3, 7), (7, 3), (5, 5),
               (1, 7), (7, 1), (3, 5), (5, 3)]:
    for n, lam in [(500, 0.005j), (500, 0.001j), (2000, -0.0002 + 0.004j),
                   (20000, 0.001037j), (20000, 0.0001j), (20000, 0.005j)]:
        Kc = K_exact_conv(j, l, n, lam)
        Kf = K_F0(j, l, n, np.array([lam]))[0]
        Kr = K_exact_recurrence(j / 2, l / 2, np.array([lam]),
                                np.array([float(n)]))[0, 0]
        print(f"  F0 j={j} l={l} n={n} lam={lam}: conv={Kc:.4e} "
              f"|F0-conv|={abs(Kf-Kc):.3e} |rec-conv|={abs(Kr-Kc):.3e}")
        assert abs(Kf - Kc) < 2e-12 + 0.02 * abs(Kc), (j, l, n, lam)
for j in range(10):
    for l in range(10):
        if j + l == 0 or j + l > 9 or (j % 2 == 0 and l % 2 == 0):
            continue
        if j % 2 == 1 and l % 2 == 1:
            continue
        for n, lam in [(500, 0.004j), (20000, -0.0001 + 0.002j),
                       (20000, 0.005j)]:
            Km = kernel_mixed(j, l, np.array([float(n)]),
                              np.array([lam]))[0, 0]
            Kc = K_exact_conv(j, l, n, lam)
            assert abs(Km - Kc) < 1e-10 * max(1.0, abs(Kc)) + 1e-13, \
                (j, l, n, lam, Km, Kc)
print("  mixed-parity kernels j+l<=9 vs convolution: OK")

# ================================================================
# Peak sets, small peaks, pi_nonsmall, bookkeeping
# ================================================================
log("building peak coefficients f,h,q,u (S/ex/ultra)")
PEAKS = {}
for name, kk, lam_c, Ak_c, fk_c, hk_c in [
        ("S", d["k_sel"], d["lam_star"], d["Ak_star"],
         d["fk_star"], d["hk_star"]),
        ("ex", d["k_ex"], d["lam_ex"], d["Ak_ex"],
         d["fk_ex"], d["hk_ex"]),
        ("ultra", d["k_ultra"], d["lam_u"], d["Ak_u"],
         d["fk_u"], d["hk_u"])]:
    lam, Ak, coeffs = build_peaks(kk)
    print(f"{name}: {len(kk)} peaks max|lam-cache|="
          f"{np.max(np.abs(lam-lam_c)):.3e} max|Ak-cache|="
          f"{np.max(np.abs(Ak-Ak_c)):.3e} max|f-cache|="
          f"{np.max(np.abs(coeffs[0]-fk_c)):.3e} max|h-cache|="
          f"{np.max(np.abs(coeffs[1]-hk_c)):.3e} "
          f"max|q|={np.max(np.abs(coeffs[2])):.4f} "
          f"max|u|={np.max(np.abs(coeffs[3])):.4f}")
    # ultra lam in cache used mpmath eps (float eps differs by ~1e-7 in
    # lam at k~1e8); use cache lam/Ak/f/h throughout, q/u from here.
    assert np.max(np.abs(lam - lam_c)) < 2e-7
    assert np.max(np.abs(Ak - Ak_c)) < 1e-12
    PEAKS[name] = (kk, lam_c, Ak_c, [fk_c, hk_c, coeffs[2], coeffs[3]])


def pi_component(grid, Ak, lam, D, f_=None, g_=None, g_mask=None):
    out = np.zeros(len(grid))
    for s_ in range(0, len(Ak), 5000):
        idx = np.arange(s_, min(s_ + 5000, len(Ak)))
        E = np.exp(np.outer(grid, lam[idx]))
        coef = Ak[idx] * D[idx]
        term = E * coef[None, :]
        if f_ is not None:
            term = term + E * (coef * f_[idx])[None, :] / grid[:, None]
        if g_ is not None:
            gm = g_mask[idx] if g_mask is not None else np.ones(
                len(idx), bool)
            term = term + np.where(
                gm[None, :],
                E * (coef * g_[idx])[None, :] / grid[:, None]**2, 0.0)
        out += np.sum(2 * np.real(term), axis=1)
    return out


small_parts = []
pi_small_base = np.zeros(len(UG))
for name, D, f_, g_ in [
        ("S", d["D_star"], d["f_S_direct"], d["g_S_smooth"]),
        ("ex", d["D_ex"], d["f_ex_tab"], d["g_ex_smooth"])]:
    kk, lam, Ak, coeffs = PEAKS[name]
    alam = np.abs(lam)
    m = alam <= THR
    small_parts.append((Ak[m], lam[m], [c[m] for c in coeffs]))
    pi_small_base += pi_component(UG, Ak[m], lam[m], D[m], f_=f_[m],
                                  g_=g_[m], g_mask=alam[m] > 0.0005)
kk, lam, Ak, coeffs = PEAKS["ultra"]
m = np.abs(lam) <= THR
small_parts.append((Ak[m], lam[m], [c[m] for c in coeffs]))
pi_small_base += pi_component(UG, Ak[m], lam[m], d["D_u"][m],
                              f_=d["f_u_tab"][m])
Ak_s = np.concatenate([p[0] for p in small_parts])
lam_s = np.concatenate([p[1] for p in small_parts])
fk_s, hk_s, qk_s, uk_s = [np.concatenate([p[2][i] for p in small_parts])
                          for i in range(4)]
pi_nonsmall = p_final[::2] - pi_small_base
print(f"small peaks thr={THR}: {len(Ak_s)} sum|Ak|={np.abs(Ak_s).sum():.3e} "
      f"max|lam|={np.max(np.abs(lam_s)):.5f}")

# alloc nonsmall over S+ex, ncoef=3 (midday2/1400 bookkeeping) and 4 (+u)
log("alloc nonsmall S+ex")
alloc_ns = {}
for ncoef in [1, 2, 3, 4]:
    tot = np.zeros(4)
    for name in ["S", "ex"]:
        kk, lam, Ak, coeffs = PEAKS[name]
        m = np.abs(lam) > THR
        al = allocs_of(lam[m], Ak[m], [c[m] for c in coeffs], ncoef=ncoef)
        tot += [a.sum() for a in al]
    alloc_ns[ncoef] = tot
    print(f"alloc nonsmall S+ex ncoef={ncoef}: " +
          " ".join(f"alloc{j+1}={tot[j]:+.6f}" for j in range(4)))
alloc2_cache = float(d["alloc2_S"][np.abs(d["lam_star"]) > THR].sum()
                     + d["alloc2_ex"][np.abs(d["lam_ex"]) > THR].sum())
print(f"alloc2 nonsmall from cache = {alloc2_cache:+.6f} "
      f"(vs ncoef=2 {alloc_ns[2][1]:+.6f}, ncoef=3 {alloc_ns[3][1]:+.6f}, "
      f"ncoef=4 {alloc_ns[4][1]:+.6f})")
A_smooth_abel = [A1_smooth_abel, A2_smooth, A3_smooth_abel,
                 A4_smooth_abel]
for ncoef in [3, 4]:
    Ab = [A_smooth_abel[j] + alloc_ns[ncoef][j] for j in range(4)]
    print(f"A_b implied (S+ex alloc, ncoef={ncoef}): " +
          " ".join(f"{x:.4f}" for x in Ab) +
          "   [1400 all-peaks: " +
          " ".join(f"{x:.4f}" for x in A_b_abel) + "]")


def bookkeeping(use_u_lower):
    """S0, A1b, A2b.  Strict: midday2 (q in P1/Pp1, cache alloc2).
    Consistent-u: u added to P1/Pp1 and alloc2 recomputed ncoef=4."""
    mu = -lam_s
    P1 = C_BR * Ak_s * (li_small(1.5, mu) + fk_s * li_small(2.5, mu)
                        + hk_s * li_small(3.5, mu)
                        + qk_s * li_small(4.5, mu))
    Pp1 = C_BR * Ak_s * (li_small(0.5, mu) + fk_s * li_small(1.5, mu)
                         + hk_s * li_small(2.5, mu)
                         + qk_s * li_small(3.5, mu))
    if use_u_lower:
        P1 = P1 + C_BR * Ak_s * uk_s * li_small(5.5, mu)
        Pp1 = Pp1 + C_BR * Ak_s * uk_s * li_small(4.5, mu)
    S0 = float(np.sum(2 * np.real(P1)))
    A1b = A1_ABEL - float(np.sum(-2 * np.real(Pp1)))
    A2b = A2_smooth + (alloc_ns[4][1] if use_u_lower else alloc2_cache)
    return S0, A1b, A2b


BK = {False: bookkeeping(False), True: bookkeeping(True)}
for k, (S0, A1b, A2b) in BK.items():
    print(f"bookkeeping use_u_lower={k}: S0={S0:.6e} A1b={A1b:.6f} "
          f"A2b={A2b:.6f}")

# ================================================================
# c_bg coefficients (1400 formal pattern) + validation vs midday2
# ================================================================
def c_gamma(alpha, j):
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


def e_coeffs(A1b, A2b, A3b, A4b):
    a = [0, s1, A1b, Bv, A2b, B2v, A3b, B3v, A4b, B4v]
    e = [1.0]
    for m in range(1, 10):
        e.append(sum(k * a[k] * e[m - k] for k in range(1, m + 1)) / m)
    return a, e


def c_bg(A1b, A2b, A3b, A4b):
    a, e = e_coeffs(A1b, A2b, A3b, A4b)
    coeff = {1: 1.0, 3: e[3] / s1, 5: e[5] / s1, 7: e[7] / s1,
             9: e[9] / s1}
    out = []
    for j in range(1, 5):
        tot = 0.0
        for i in range(j + 1):
            dfact = math.prod(range(1, 2 * i + 2, 2))
            cterm = 1.0 if j - i == 0 else c_gamma((2 * i + 1) / 2, j - i)
            tot += (-1)**i * (dfact / 2**i) * coeff[2 * i + 1] * cterm
        out.append(tot)
    return out


S0s, A1bs, A2bs = BK[False]
c_abel = c_bg(*A_b_abel)
c_fit_old = c_bg(A_b_abel[0], A_b_abel[1], 52.48, A_b_abel[3])
print(f"\nc_bg Abel A_b: " + " ".join(f"c{j+1}={c_abel[j]:.3f}"
                                       for j in range(4)))
print(f"c_bg A3b=52.48: " + " ".join(f"c{j+1}={c_fit_old[j]:.3f}"
                                      for j in range(4)))
assert abs(c_abel[2] + 4377.4) < 2 and abs(c_abel[3] - 114884) < 300
assert abs(c_fit_old[2] + 4158.4) < 2
# midday2 c1/c2 formulas vs c_bg at model-internal A1b/A2b
c1_mid = d1 - 1.5 * A1bs - math.pi * C_BR**2
coeff3_mid = 0.25 - 2 * d1 / 3 + A1bs + 2 * math.pi * C_BR**2 / 3
coeff5_mid = (13 / 96 - d1 / 2 + 4 * d2 / 15 + A2bs
              + A1bs * (0.25 - 2 * d1 / 3)
              + math.pi * C_BR**2 * (0.5 - 4 * d1 / 3)
              + A1bs**2 / 2 + 2 * math.pi * C_BR**2 * A1bs / 3
              + 2 * math.pi**2 * C_BR**4 / 15)
c2_mid = 25 / 128 - 45 / 16 * coeff3_mid + 15 / 4 * coeff5_mid
c_int = c_bg(A1bs, A2bs, 52.48, A4b_abel)
print(f"midday2 c1_bg={c1_mid:.6f} c2_bg={c2_mid:.4f}; "
      f"c_bg internal A1b/A2b: c1={c_int[0]:.6f} c2={c_int[1]:.4f} "
      f"c3(A3b=52.48)={c_int[2]:.1f} c4={c_int[3]:.0f}")
assert abs(c_int[0] - c1_mid) < 1e-9 and abs(c_int[1] - c2_mid) < 1e-8

# ================================================================
# Weighted kernel sums W[l][j] = sum_k 2Re[Ak b_l K_{j/2,l/2}]
# ================================================================
log("weighted kernel sums W[l][j], j+l<=9")
b_strict = b_list(fk_s, hk_s, qk_s, uk_s, use_u_lower=False)
b_cons = b_list(fk_s, hk_s, qk_s, uk_s, use_u_lower=True)
for l in range(10):
    print(f"  b{l}: mean={np.mean(b_strict[l]):+.4f} "
          f"max|b|={np.max(np.abs(b_strict[l])):.4f} "
          f"sum|Ak b|={np.sum(np.abs(Ak_s * b_strict[l])):.3e} "
          f"u-lower delta sum|Ak db|="
          f"{np.sum(np.abs(Ak_s * (b_cons[l]-b_strict[l]))):.3e}")


def W_sums(b):
    W = {}
    # odd/odd j+l<=7: exact recurrence (as midday2)
    # mixed parity: exact shifted ratio
    for l in range(10):
        for j in range(10):
            if j + l == 0 or j + l > 9:
                continue
            if j % 2 == 0 and l % 2 == 0:
                continue
            if j % 2 == 1 and l % 2 == 1 and j + l >= 8:
                continue            # F0 chunked below
            pref = Ak_s * b[l]
            if j % 2 == 1 and l % 2 == 1:
                K = K_exact_recurrence(j / 2, l / 2, lam_s, UG)
                W[(l, j)] = np.sum(2 * np.real(K * pref[None, :]), axis=1)
            else:
                tot = np.zeros(len(UG))
                for s_ in range(0, len(Ak_s), 4000):
                    idx = np.arange(s_, min(s_ + 4000, len(Ak_s)))
                    K = kernel_mixed(j, l, UG, lam_s[idx])
                    tot += np.sum(2 * np.real(K * pref[idx][None, :]),
                                  axis=1)
                W[(l, j)] = tot
    # odd/odd j+l=8: leading-F, chunked over peaks, Bessel/moments
    # shared across pairs within a chunk
    pairs89 = [(l, j) for l in range(10) for j in range(10)
               if j % 2 == 1 and l % 2 == 1 and 8 <= j + l <= 9]
    for (l, j) in pairs89:
        W[(l, j)] = np.zeros(len(UG))
    for s_ in range(0, len(Ak_s), 2000):
        idx = np.arange(s_, min(s_ + 2000, len(Ak_s)))
        z = np.outer(UG, lam_s[idx])
        small = np.abs(z) < 0.5
        zb, zs = z[~small], z[small]
        I0_, I1_ = iv(0, zb / 2), iv(1, zb / 2)
        moms = [moment(m, zb, I0_, I1_) for m in range(5)]
        expz2 = np.exp(zb / 2)
        zb_pow = {8: zb**5, 9: zb**5 * np.sqrt(zb)}
        zs_pow = {8: zs**5, 9: zs**5 * np.sqrt(zs)}
        # series powers zs^p, p=0..39
        powers = np.empty((40, len(zs)), dtype=complex)
        powers[0] = 1.0
        for p in range(1, 40):
            powers[p] = powers[p - 1] * zs
        for (l, j) in pairs89:
            alpha, beta = j / 2, l / 2
            Ccoef = gamma(-0.5) / (gamma(-alpha) * gamma(alpha + 1)
                                   * (-1)**(alpha + beta + 1))
            F = np.empty_like(z)
            scoef = np.array([math.exp(
                gammaln(alpha + 1 + p) + gammaln(beta + 1)
                - gammaln(alpha + beta + 2 + p) - gammaln(p + 1))
                for p in range(40)])
            F[small] = Ccoef * zs_pow[j + l] * (scoef @ powers)
            pa = np.array([math.comb((j - 1) // 2, i)
                           for i in range((j - 1) // 2 + 1)], dtype=float)
            pb = np.array([math.comb((l - 1) // 2, i) * (-1)**i
                           for i in range((l - 1) // 2 + 1)], dtype=float)
            poly = np.convolve(pa, pb)
            integ = sum(c * moms[m] for m, c in enumerate(poly))
            F[~small] = (Ccoef * zb_pow[j + l]
                         * 2.0**(-alpha - beta - 1) * expz2 * integ)
            K = UG[:, None]**(0.5 - (j + l) / 2) * F
            pref = Ak_s[idx] * b[l][idx]
            W[(l, j)] += np.sum(2 * np.real(K * pref[None, :]), axis=1)
    return W


W_strict = W_sums(b_strict)
# consistent-u: only even l<=6 b_l change; recompute those W entries
b_delta = [b_cons[l] - b_strict[l] for l in range(10)]
W_cons = dict(W_strict)
for l in [0, 2, 4, 6]:
    for j in range(10):
        if (l, j) not in W_strict:
            continue
        pref = Ak_s * b_delta[l]
        tot = np.zeros(len(UG))
        for s_ in range(0, len(Ak_s), 4000):
            idx = np.arange(s_, min(s_ + 4000, len(Ak_s)))
            K = kernel_mixed(j, l, UG, lam_s[idx])
            tot += np.sum(2 * np.real(K * pref[idx][None, :]), axis=1)
        W_cons[(l, j)] = W_strict[(l, j)] + tot
log("W sums done")
# term magnitudes at n=500,2000 for j+l=8,9 (e_j at Abel point)
_, e_abel = e_coeffs(A1bs, A2bs, A3b_abel, A4b_abel)
print("uniform term magnitudes e_j/s1 * W[l][j] * exp(-S0):")
for ssum in [7, 8, 9]:
    for (l, j), w in sorted(W_strict.items()):
        if l + j != ssum:
            continue
        term = math.exp(-S0s) * e_abel[j] / s1 * w
        i500 = int((500 - 500) // 50)
        i2000 = int((2000 - 500) // 50)
        print(f"  j={j} l={l}: e_j/s1={e_abel[j]/s1:+.3f} "
              f"term(500)={term[i500]:+.3e} term(2000)={term[i2000]:+.3e} "
              f"rms500-2000={rms(term,500,2000):.3e}")


# ================================================================
# Model / fits (affine in A3b, A4b)
# ================================================================
def model_resid(A3b, A4b, jmax=9, use_c4=True, use_u_lower=False,
                extra_c5=0.0, bk=None, w_cons=None):
    S0, A1b, A2b = BK[use_u_lower] if bk is None else bk
    if w_cons is None:
        w_cons = use_u_lower
    W = W_cons if w_cons else W_strict
    a, e = e_coeffs(A1b, A2b, A3b, A4b)
    c = c_bg(A1b, A2b, A3b, A4b)
    unif = np.zeros(len(UG))
    for (l, j), w in W.items():
        if j + l <= jmax:
            unif += e[j] / s1 * w
    bg = 1 + c[0] / UG + c[1] / UG**2
    if jmax >= 7:
        bg = bg + c[2] / UG**3
    if use_c4:
        bg = bg + c[3] / UG**4
    bg = bg + extra_c5 / UG**5
    model = math.exp(-S0) * (bg + unif) + pi_nonsmall
    return REL - (model - 1)


def fit_params(jmax, use_c4, fit_window, free=("A3b",),
               A3b0=A3b_abel, A4b0=A4b_abel, use_u_lower=False,
               bk=None, w_cons=None):
    """Exact linear LS: resid = r0 + sum_p x_p * dr/dp, x = param - base
    (extra_c5 base 0).  Returns dict with fitted params and resid."""
    lo, hi = fit_window
    m = (UG >= lo) & (UG <= hi)
    r0 = model_resid(A3b0, A4b0, jmax, use_c4, use_u_lower,
                     bk=bk, w_cons=w_cons)
    cols = []
    for p in free:
        if p == "A3b":
            cols.append(model_resid(A3b0 + 1, A4b0, jmax, use_c4,
                                    use_u_lower, bk=bk, w_cons=w_cons)
                        - r0)
        elif p == "A4b":
            cols.append(model_resid(A3b0, A4b0 + 1, jmax, use_c4,
                                    use_u_lower, bk=bk, w_cons=w_cons)
                        - r0)
        elif p == "c5":
            cols.append(model_resid(A3b0, A4b0, jmax, use_c4,
                                    use_u_lower, extra_c5=1.0,
                                    bk=bk, w_cons=w_cons) - r0)
        elif p == "c2":
            S0 = (BK[use_u_lower] if bk is None else bk)[0]
            cols.append(-math.exp(-S0) / UG**2)
        else:
            raise ValueError(p)
    Dm = np.column_stack([c[m] for c in cols])
    x, *_ = np.linalg.lstsq(Dm, -r0[m], rcond=None)
    resid = r0 + sum(x[i] * cols[i] for i in range(len(free)))
    out = dict(A3b=A3b0, A4b=A4b0, c5=0.0, c2extra=0.0, resid=resid,
               x=x, cols=cols, r0=r0)
    for i, p in enumerate(free):
        if p == "A3b":
            out["A3b"] = A3b0 + x[i]
        elif p == "A4b":
            out["A4b"] = A4b0 + x[i]
        elif p == "c5":
            out["c5"] = x[i]
        elif p == "c2":
            out["c2extra"] = x[i]
    # design correlation (columns normalised on fit window)
    if len(free) > 1:
        Dn = Dm / np.linalg.norm(Dm, axis=0)
        out["corr"] = Dn.T @ Dn
        out["cond"] = float(np.linalg.cond(Dn))
    return out


def report(tag, fit, jmax, use_c4, use_u_lower=False, bk=None):
    S0, A1b, A2b = BK[use_u_lower] if bk is None else bk
    c = c_bg(A1b, A2b, fit["A3b"], fit["A4b"])
    r = fit["resid"]
    print(f"{tag}: A3b={fit['A3b']:.3f} A4b={fit['A4b']:.3f} "
          f"c3={c[2]:.1f} c4={c[3]:.0f}"
          + (f" c5extra={fit['c5']:.3e}" if fit["c5"] != 0 else "")
          + (f" c2extra={fit['c2extra']:+.3f}" if fit["c2extra"] != 0
             else "")
          + " | RMS " + " ".join(
              f"{lo}-{hi}:{rms(r,lo,hi):.3e}"
              for lo, hi in [(500, 2000), (1000, 20000),
                             (500, 5000), (10000, 20000)]))
    return c


# affine check
_r_a = model_resid(60.0, 20.0, 9, True)
_r_b = model_resid(61.0, 20.0, 9, True)
_r_c = model_resid(62.0, 20.0, 9, True)
assert np.max(np.abs((_r_c - _r_b) - (_r_b - _r_a))) < 1e-14
_r_d = model_resid(60.0, 21.0, 9, True)
_r_e = model_resid(61.0, 21.0, 9, True)
assert np.max(np.abs((_r_e - _r_d) - (_r_b - _r_a))) < 1e-14
print("\nmodel affine in (A3b,A4b): OK")

# --- replication of midday2 j+l<=7 fitted model
print("\n=== replication: midday2 j+l<=7, exact kernels, thr=0.005 ===")
for win in [(500, 2000), (500, 5000), (1000, 20000)]:
    f = fit_params(7, False, win, free=("A3b",), A3b0=0.0)
    report(f"old j<=7 fitA3 {win}", f, 7, False)
f_old = fit_params(7, False, (500, 5000), free=("A3b",), A3b0=0.0)
assert abs(f_old["A3b"] - 52.48) < 0.1, f_old["A3b"]
assert abs(rms(f_old["resid"], 500, 2000) - 1.10e-7) < 0.15e-7
assert abs(rms(f_old["resid"], 1000, 20000) - 2.55e-8) < 0.4e-8
print("midday2 replication: OK")

# --- no-fit Abel point at each truncation
print("\n=== no-fit Abel point A3b=69.1641, A4b=34.9817 ===")
for jmax, use_c4, tag in [(7, False, "j<=7 no c4"),
                          (7, True, "j<=7 +c4"),
                          (8, True, "j<=8 +c4"),
                          (9, False, "j<=9 no c4"),
                          (9, True, "j<=9 +c4")]:
    r = model_resid(A3b_abel, A4b_abel, jmax, use_c4)
    print(f"{tag}: RMS 500-2000={rms(r,500,2000):.3e} "
          f"1000-20000={rms(r,1000,20000):.3e} "
          f"500-5000={rms(r,500,5000):.3e} "
          f"10000-20000={rms(r,10000,20000):.3e} "
          f"resid(500)={r[0]:+.3e} resid(1000)={r[10]:+.3e} "
          f"resid(2000)={r[30]:+.3e}")

# --- fits at each truncation, A4b fixed Abel, fit A3b only
print("\n=== fit A3b only (A4b fixed Abel 34.9817) ===")
fits = {}
for jmax, use_c4, tag in [(7, False, "j<=7"),
                          (7, True, "j<=7+c4"),
                          (8, True, "j<=8+c4"),
                          (9, False, "j<=9 noc4"),
                          (9, True, "j<=9+c4")]:
    for win in [(500, 2000), (500, 5000), (1000, 20000), (500, 20000)]:
        f = fit_params(jmax, use_c4, win, free=("A3b",))
        fits[(tag, win)] = f
        report(f"{tag} fitA3 {win}", f, jmax, use_c4)

# --- joint fits j<=9+c4
print("\n=== joint fit (A3b,A4b), j<=9+c4 ===")
for win in [(500, 2000), (500, 5000), (1000, 20000), (500, 20000),
            (1000, 5000)]:
    f = fit_params(9, True, win, free=("A3b", "A4b"))
    report(f"joint {win}", f, 9, True)
    print(f"    design corr(A3b,A4b)={f['corr'][0,1]:+.4f} "
          f"cond={f['cond']:.1f}")

# --- fit A4b only with A3b fixed Abel
print("\n=== fit A4b only (A3b fixed Abel), j<=9+c4 ===")
for win in [(500, 2000), (500, 5000), (1000, 20000)]:
    f = fit_params(9, True, win, free=("A4b",))
    report(f"fitA4 {win}", f, 9, True)

# --- bias projection decomposition
print("\n=== omitted-term projection (predicted fitted-A3b bias) ===")
# O = model_new(Abel) - model_old(Abel) = -(resid_new - resid_old)
# fitted old A3b shift from Abel: -<O + resid_new, d_old>/<d_old,d_old>
# over fit window, d_old = d resid_old/dA3b.
r_new = model_resid(A3b_abel, A4b_abel, 9, True)
r_old_abel = model_resid(A3b_abel, A4b_abel, 7, False)
d_old = model_resid(A3b_abel + 1, A4b_abel, 7, False) - r_old_abel
# pieces of O: c4 term, j+l=8 terms, j+l=9 terms (at Abel e_j)
_, e_ab = e_coeffs(A1bs, A2bs, A3b_abel, A4b_abel)
c_ab = c_bg(A1bs, A2bs, A3b_abel, A4b_abel)
O_c4 = math.exp(-S0s) * c_ab[3] / UG**4
O_8 = math.exp(-S0s) * sum(e_ab[j] / s1 * w
                           for (l, j), w in W_strict.items() if l + j == 8)
O_9 = math.exp(-S0s) * sum(e_ab[j] / s1 * w
                           for (l, j), w in W_strict.items() if l + j == 9)
O_tot = -(r_new - r_old_abel)
assert np.max(np.abs(O_tot - (O_c4 + O_8 + O_9))) < 1e-15
for win in [(500, 2000), (500, 5000), (1000, 20000)]:
    m = (UG >= win[0]) & (UG <= win[1])
    dd = np.sum(d_old[m]**2)
    def proj(O):
        return -np.sum(O[m] * d_old[m]) / dd
    print(f"window {win}: shift from c4 alone={proj(O_c4):+.3f} "
          f"j+l=8:{proj(O_8):+.3f} j+l=9:{proj(O_9):+.3f} "
          f"total omitted={proj(O_tot):+.3f} "
          f"resid_new proj={proj(r_new):+.3f} "
          f"predicted old fit={A3b_abel + proj(O_tot) + proj(r_new):.3f} "
          f"(actual old fit {fits[('j<=7', win)]['A3b']:.3f})")
# analytic c4-only bias of 1400: delta_A3 = c4 <1/n>_w /13.125
for win in [(500, 2000), (500, 5000)]:
    n_ = np.arange(win[0], win[1] + 1, 50, dtype=float)
    ratio = np.sum(n_**-7) / np.sum(n_**-6)
    print(f"1400 analytic omitted-c4 bias {win}: "
          f"c4<1/n>/13.125 = {c_ab[3]*ratio/13.125:.3f} "
          f"(<1/n>_w={ratio:.6f}, c4={c_ab[3]:.0f})")

# --- sensitivities
print("\n=== sensitivities (j<=9+c4) ===")
for dA4 in [-10.0, 10.0]:
    f = fit_params(9, True, (500, 2000), free=("A3b",),
                   A4b0=A4b_abel + dA4)
    # fit_params bases A4b at A4b0 and does not move it: fitted A3b
    report(f"A4b={A4b_abel+dA4:.2f} fitA3 500-2000", f, 9, True)
    r = model_resid(A3b_abel, A4b_abel + dA4, 9, True)
    print(f"    no-fit Abel A3b, A4b{dA4:+.0f}: RMS500-2000="
          f"{rms(r,500,2000):.3e} RMS1000-20000={rms(r,1000,20000):.3e}")
for dA3 in [-0.3, 0.3]:
    r = model_resid(A3b_abel + dA3, A4b_abel, 9, True)
    print(f"no-fit A3b{dA3:+.1f}: RMS500-2000={rms(r,500,2000):.3e} "
          f"RMS1000-20000={rms(r,1000,20000):.3e}")
# consistent-u variant
for win in [(500, 2000), (1000, 20000)]:
    f = fit_params(9, True, win, free=("A3b",), use_u_lower=True)
    report(f"consistent-u fitA3 {win}", f, 9, True, use_u_lower=True)
    f = fit_params(9, True, win, free=("A3b", "A4b"), use_u_lower=True)
    report(f"consistent-u joint {win}", f, 9, True, use_u_lower=True)
r_u = model_resid(A3b_abel, A4b_abel, 9, True, use_u_lower=True)
print(f"consistent-u no-fit Abel: RMS500-2000={rms(r_u,500,2000):.3e} "
      f"RMS1000-20000={rms(r_u,1000,20000):.3e}")
# free extra c5 (next omitted background term) and free c2
for free in [("A3b", "A4b", "c5"), ("A3b", "c5"), ("A3b", "A4b", "c2")]:
    for win in [(500, 2000), (500, 5000), (1000, 20000)]:
        f = fit_params(9, True, win, free=free)
        report(f"free{free} {win}", f, 9, True)
        if len(free) > 1:
            print(f"    corr=\n{np.round(f['corr'],4)} cond={f['cond']:.1f}")

# sample residuals: old fitted vs new Abel vs new fitted
f_new = fits[("j<=9+c4", (500, 2000))]
print("\nsample residuals n: old-fit(500-5000) / new-Abel-nofit / "
      "new-fitA3(500-2000)")
for nn in [500, 750, 1000, 1500, 2000, 3000, 5000, 10000, 20000]:
    i = int((nn - 500) // 50)
    print(f"  n={nn:6d}: {f_old['resid'][i]:+.3e} {r_new[i]:+.3e} "
          f"{f_new['resid'][i]:+.3e}")


# --- diagnostics: remaining gap fitted vs Abel
print("\n=== diagnostics: remaining gap ===")
_, _e = e_coeffs(A1bs, A2bs, A3b_abel, A4b_abel)
print("coeff_{2i+1}=e_{2i+1}/s1 at Abel point: " +
      " ".join(f"coeff{k}={_e[k]/s1:.4f}" for k in [3, 5, 7, 9]))
print(f"dc3/dA3b={c_bg(A1bs,A2bs,A3b_abel+1,A4b_abel)[2]-c_ab[2]:.4f} "
      f"dc4/dA3b={c_bg(A1bs,A2bs,A3b_abel+1,A4b_abel)[3]-c_ab[3]:.2f} "
      f"dc4/dA4b={c_bg(A1bs,A2bs,A3b_abel,A4b_abel+1)[3]-c_ab[3]:.2f}")
print("residual profile 500..2000 (Abel no-fit / fitA3 500-2000):")
for i in range(0, 31):
    print(f"  n={int(UG[i]):5d}: {r_new[i]:+.3e} {f_new['resid'][i]:+.3e}")
for win in [(500, 1000), (750, 2000), (1000, 2000), (1000, 5000),
            (1500, 5000), (2000, 20000)]:
    f = fit_params(9, True, win, free=("A3b",))
    report(f"fitA3 window {win}", f, 9, True)
# c5 omission bias coefficient: shift in fitted A3b per unit omitted c5
d_new = model_resid(A3b_abel + 1, A4b_abel, 9, True) - r_new
for win in [(500, 2000), (1000, 20000)]:
    m = (UG >= win[0]) & (UG <= win[1])
    O5 = math.exp(-S0s) / UG**5
    shift_per_c5 = -np.sum(O5[m] * d_new[m]) / np.sum(d_new[m]**2)
    print(f"omitted-c5 bias {win}: {shift_per_c5:.3e} per unit c5; "
          f"c5 needed to explain gap {f_new['A3b']-A3b_abel:+.3f} in "
          f"500-2000 fit: {(f_new['A3b']-A3b_abel)/shift_per_c5:+.3e}"
          if win == (500, 2000) else
          f"omitted-c5 bias {win}: {shift_per_c5:.3e} per unit c5")
# A2b bookkeeping variants (Abel all-peaks A2b=13.5301)
bk_abelA2 = (BK[False][0], BK[False][1], A_b_abel[1])
bk_abelA2_u = (BK[True][0], BK[True][1], A_b_abel[1])
for tag, bk_, wc in [("A2b=Abel, strict W", bk_abelA2, False),
                     ("A2b=Abel, consistent-u W", bk_abelA2_u, True)]:
    f = fit_params(9, True, (500, 2000), free=("A3b",), bk=bk_,
                   w_cons=wc)
    report(tag + " fitA3 500-2000", f, 9, True, bk=bk_)
    r = model_resid(A3b_abel, A4b_abel, 9, True, bk=bk_, w_cons=wc)
    print(f"    no-fit Abel RMS500-2000={rms(r,500,2000):.3e} "
          f"RMS1000-20000={rms(r,1000,20000):.3e}")
# A4b S+ex-implied variant
A4b_sex = A4_smooth_abel + alloc_ns[3][3]
f = fit_params(9, True, (500, 2000), free=("A3b",), A4b0=A4b_sex)
report(f"A4b=S+ex-implied {A4b_sex:.3f} fitA3 500-2000", f, 9, True)
print(f"b8 mean={np.mean(b_strict[8]):+.6f} max|b8|="
      f"{np.max(np.abs(b_strict[8])):.6f} b9 mean={np.mean(b_strict[9]):+.6f} "
      f"max|b9|={np.max(np.abs(b_strict[9])):.6f}")

# headline asserts
assert 67.0 < f_new["A3b"] < 68.5
assert 14.5 < f_new["A3b"] - fits[("j<=7", (500, 2000))]["A3b"] < 16.0
assert rms(r_new, 500, 2000) < 1.3e-7
assert rms(r_new, 1000, 20000) < 2.7e-8

log("DONE")
print("ALL CHECKS PASSED")
