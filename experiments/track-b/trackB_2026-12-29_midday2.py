#!/usr/bin/env python3
"""
Track B midday2 29 Dec 2026: subleading kernels, exact kernels,
c3_bg / A3_bg, and the n~500-2000 window.

Setup inherited from experiments/track-b/trackB_2026-12-29_midday.py (cache
trackB_midday_cache.npz, built by exec'ing extra7; exact DP R_n to
n=20000, peak sets S/ex/ultra, c1 Abel fixed).  Almost-all density
analysis only; Prob(tau>n)>0 for all n; nothing here rules out a
single divergent orbit.

New mathematics (see .md for statements/proof status):
 1. Subleading kernel expansion.  For alpha,beta half-integers,
    K_{a,b}(n,lam) = [w^n](1-w)^a (1-e^lam w)^b / (n^-3/2/Gamma(-1/2))
      = n^{1/2-a-b} F_{a,b}(z)
        - (a/2) n^{-1/2-a-b} F_{a+1,b}(z)
        - (b/2) n^{-1/2-a-b} F_{a,b+1}(z)
        + [c2(a)/((a+1)(a+2))] n^{-3/2-a-b} F_{a+2,b}(z)
        + (a b/4)               n^{-3/2-a-b} F_{a+1,b+1}(z)
        + [c2(b)/((b+1)(b+2))] n^{-3/2-a-b} F_{a,b+2}(z)
        + O(n^{-5/2-a-b} * poly(z)),   z=n lam,
    where c1(a)=a(a+1)/2, c2(a)=a^4/8+5a^3/12+3a^2/8+a/12 are the
    Gamma-ratio coefficients [w^j](1-w)^a ~ j^{-a-1}/Gamma(-a)
    (1+c1(a)/j+c2(a)/j^2+...).  In particular
      K_{1/2,1/2} = n^-1/2 F(z) - (1/4)n^-3/2(F_{3/2,1/2}+F_{1/2,3/2})
                     + n^-5/2[(5/96)(F_{5/2,1/2}+F_{1/2,5/2})
                               + (1/16)F_{3/2,3/2}] + ...
    Endpoint limits reproduce sqrt(1-e^lam) (not just sqrt(-lam)):
    the -(1/4)(-lam)^{3/2} alloc / -(1/4)e^z lam^{3/2} local terms.
 2. Exact kernels by three-term recurrence (no kernel approximation):
    f=(1-w)^a(1-e^lam w)^b, B_n=[w^n]f,
    (n+1)B_{n+1} = [(1+e^lam)n-(a+b e^lam)]B_n
                   - e^lam (n-1-a-b) B_{n-1}.
 3. Next saddle coefficient q_k (r_m peak: 1+f_k/m+h_k/m^2+q_k/m^3),
    by general Laplace enumeration; q_0=d3.  Gives b6,b7 of P_k and
    B3 (tau^{7/2} coeff of A).  c3_bg formula in terms of A3_bg:
      c3_bg = c3(1/2) - (3/2) coeff3 c2(3/2) + (15/4) coeff5 (35/8)
              - (105/8)(e7/s1),
    coeff3=e3/s1, coeff5=e5/s1 (extra7/midday), e7 from partitions
    of a=(s1,A1b,B,A2b,B2,A3b,B3).  A3b is fitted (no Abel value yet)
    and cross-checked across thr_small via alloc3.
"""
import math
import os
import time
from itertools import combinations_with_replacement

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
D3 = -603.471364  # extra7 log: d3 (Edgeworth), more digits via q0 below
print(f"C_BR={C_BR:.9f} s1={s1:.9f} c1_abel={C1:.6f} d1={d1v:.6f} "
      f"d2={d2v:.6f} B={Bv:.6f} B2={B2v:.6f}")


def log(msg):
    print(f"[{time.time()-T0:6.1f}s] {msg}", flush=True)


# ================================================================
# Gamma-ratio coefficients c1,c2,c3(alpha)
# log Gamma(n-a)-logGamma(n+1)+(a+1)log n = L1/n+L2/n^2+L3/n^3+...
# L1=a(a+1)/2, L2=a(a+1)(2a+1)/12, L3=a^2(a+1)^2/12 (Bernoulli polys)
# ================================================================
def c_coefs(a):
    L1 = a * (a + 1) / 2
    L2 = a * (a + 1) * (2 * a + 1) / 12
    L3 = a**2 * (a + 1) ** 2 / 12
    return L1, L2 + L1**2 / 2, L3 + L1 * L2 + L1**3 / 6


for a in [0.5, 1.5, 2.5, 3.5]:
    c1a, c2a, c3a = c_coefs(a)
    j = 20000
    r = math.exp(gammaln(j - a) - gammaln(j + 1)) * j**(a + 1) \
        * gamma(-a) if a != int(a) else None
    # [w^j](1-w)^a = Gamma(j-a)/(Gamma(-a)Gamma(j+1)); ratio to lead:
    r = math.exp(gammaln(j - a) - gammaln(j + 1)) * j**(a + 1)
    pred = 1 + c1a / j + c2a / j**2 + c3a / j**3
    print(f"alpha={a}: c1={c1a:.6f} c2={c2a:.6f} c3={c3a:.6f} "
          f"Gamma-ratio resid at j=20000: {r-pred:.3e}")
    assert abs(r - pred) < 1e-9  # gammaln cancellation

# ================================================================
# General F_{j/2,l/2}(z), j,l odd: moments M_m(a), a=z/2
# M_m = int_{-1}^1 x^m sqrt(1-x^2) e^{a x} dx = pi(P_m(u)I0+Q_m(u)I1),
# u=1/a;  P' = -u^2 P_u + Q,  Q' = -u^2 Q_u + P - u Q  (d/da)
# ================================================================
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


_MOM = [(np.zeros(1), np.array([0.0, 1.0]))]  # M0 = pi * u * I1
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
        for p in range(40):
            tot += zs**p * math.exp(gammaln(alpha + 1 + p) + gammaln(beta + 1)
                - gammaln(alpha + beta + 2 + p) - gammaln(p + 1))
        out[small] = Ccoef * zs**(alpha + beta + 1) * tot
    if np.any(~small):
        zb = z[~small]
        # (1+x)^{(j-1)/2}(1-x)^{(l-1)/2} polynomial coeffs
        pa = np.array([math.comb((j - 1) // 2, i)
                       for i in range((j - 1) // 2 + 1)], dtype=float)
        pb = np.array([math.comb((l - 1) // 2, i) * (-1)**i
                       for i in range((l - 1) // 2 + 1)], dtype=float)
        poly = np.convolve(pa, pb)
        a_ = zb / 2
        I0_, I1_ = iv(0, a_), iv(1, a_)
        integ = sum(c * moment(m, zb, I0_, I1_) for m, c in enumerate(poly))
        I = 2.0**(-alpha - beta - 1) * np.exp(zb / 2) * integ
        out[~small] = Ccoef * zb**(alpha + beta + 1) * I
    return out


# validate F_gen vs integral and vs midday closed forms
print("\nF_gen validation vs integral (z=3.7j, -0.2+2j):")
for (j, l) in [(1, 1), (3, 1), (1, 3), (5, 1), (1, 5), (3, 3),
               (7, 1), (1, 7), (5, 3), (3, 5), (7, 3), (3, 7)]:
    alpha, beta = j / 2, l / 2
    Ccoef = gamma(-0.5) / (gamma(-alpha) * gamma(alpha + 1)
                           * (-1)**(alpha + beta + 1))
    for z in [3.7j, -0.2 + 2j, 0.01j]:
        tt = np.linspace(0, 1, 400001)
        Iint = np.trapz(tt**alpha * (1 - tt)**beta * np.exp(z * tt), tt)
        Fint = Ccoef * z**(alpha + beta + 1) * Iint
        Fv = F_gen(j, l, np.array([z]))[0]
        print(f"  j={j} l={l} z={z}: F={Fv:.8f} F_int={Fint:.8f} "
              f"diff={abs(Fv-Fint):.2e}")
        assert abs(Fv - Fint) < 2e-5 * max(1.0, abs(Fv))

# ================================================================
# Exact kernel by recurrence + convolution check + expansion orders
# ================================================================
def K_exact_recurrence(alpha, beta, lam_arr, n_grid):
    """K_{a,b}(n,lam) for each lam in lam_arr, n in n_grid (sorted).
    Returns matrix len(n_grid) x len(lam_arr)."""
    lam_arr = np.asarray(lam_arr, dtype=complex)
    el = np.exp(lam_arr)
    B_prev = np.ones_like(lam_arr)              # B_0
    B_cur = -alpha - beta * el                  # B_1
    out = {}
    nset = {int(n): i for i, n in enumerate(n_grid)}
    if 0 in nset:
        out[0] = B_prev.copy()
    if 1 in nset:
        out[1] = B_cur.copy()
    for n in range(1, int(max(n_grid))):
        B_next = (((1 + el) * n - (alpha + beta * el)) * B_cur
                  - el * (n - 1 - alpha - beta) * B_prev) / (n + 1)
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


print("\nexact recurrence vs convolution:")
for (j, l) in [(1, 1), (3, 1), (1, 3), (5, 3), (7, 1)]:
    for n, lam in [(300, 0.001037j), (2000, -0.0002 + 0.004j),
                   (20000, 0.001037j)]:
        ca = coeff_alpha(j / 2, n)
        cb = coeff_alpha(l / 2, n) * np.exp(lam * np.arange(n + 1))
        Kconv = np.sum(cb * ca[::-1]) / (n**-1.5 / gamma(-0.5))
        Krec = K_exact_recurrence(j / 2, l / 2, np.array([lam]),
                                  np.array([float(n)]))[0, 0]
        print(f"  j={j} l={l} n={n} lam={lam}: conv={Kconv:.10f} "
              f"rec={Krec:.10f} diff={abs(Kconv-Krec):.3e}")
        assert abs(Kconv - Krec) < 1e-9 * max(1.0, abs(Kconv)) + 1e-11


def K_unif_expansion(j, l, n, lam, order=2):
    """Subleading expansion of K_{j/2,l/2} to relative order n^-order."""
    alpha, beta = j / 2, l / 2
    z = n * lam
    base = n**(0.5 - alpha - beta)
    tot = F_gen(j, l, np.array([z]))[0]
    if order >= 1:
        tot = tot - (alpha / 2) * F_gen(j + 2, l, np.array([z]))[0] / n \
                  - (beta / 2) * F_gen(j, l + 2, np.array([z]))[0] / n
    if order >= 2:
        _, c2a, _ = c_coefs(alpha)
        _, c2b, _ = c_coefs(beta)
        tot = tot + (c2a / ((alpha + 1) * (alpha + 2))
                     * F_gen(j + 4, l, np.array([z]))[0]
                     + alpha * beta / 4
                     * F_gen(j + 2, l + 2, np.array([z]))[0]
                     + c2b / ((beta + 1) * (beta + 2))
                     * F_gen(j, l + 4, np.array([z]))[0]) / n**2
    return base * tot


print("\nkernel expansion residuals at fixed z (K11): "
      "err_order * n^{3/2+order} should stabilise")
for z in [0.5j, 1j, 2j, 5j, 20j, -0.3 + 3j]:
    for n in [2000, 20000]:
        lam = z / n
        Kex = K_exact_conv(1, 1, n, lam)
        errs = []
        for order in [0, 1, 2]:
            e = Kex - K_unif_expansion(1, 1, n, lam, order)
            errs.append(f"o{order}: |e|={abs(e):.3e} "
                        f"n^{1.5+order:.1f}|e|={n**(1.5+order)*abs(e):.4f}")
        print(f"  z={z} n={n}: " + " | ".join(errs))

print("\nkernel expansion residuals, general (j,l), z=5j:")
for (j, l) in [(3, 1), (1, 3), (3, 3), (5, 1)]:
    for n in [2000, 20000]:
        lam = 5j / n
        Kex = K_exact_conv(j, l, n, lam)
        e0 = Kex - K_unif_expansion(j, l, n, lam, 0)
        e1 = Kex - K_unif_expansion(j, l, n, lam, 1)
        e2 = Kex - K_unif_expansion(j, l, n, lam, 2)
        scale = n**(0.5 - (j + l) / 2)
        print(f"  j={j} l={l} n={n}: |e0|/scale={abs(e0)/scale:.3e} "
              f"|e1|/scale={abs(e1)/scale:.3e} |e2|/scale={abs(e2)/scale:.3e}")

# empirical uniform-bound ratios for K11 error after order 0/1/2
print("\nempirical bound ratios |K11-exp_order| / |lam|^{3/2+order} "
      "(fixed lam, varying n) and / (n^-3/2-order (1+|z|)^{3/2+order}):")
worst = {0: 0.0, 1: 0.0, 2: 0.0}
worst2 = {0: 0.0, 1: 0.0, 2: 0.0}
for lam in [1e-4j, 5e-4j, 0.001037j, 0.005j, 0.01j, 0.05j, 0.1j,
            -0.001 + 0.003j]:
    for n in [500, 1000, 2000, 5000, 20000]:
        Kex = K_exact_conv(1, 1, n, lam)
        for order in [0, 1, 2]:
            e = abs(Kex - K_unif_expansion(1, 1, n, lam, order))
            worst[order] = max(worst[order], e / abs(lam)**(1.5 + order))
            worst2[order] = max(
                worst2[order],
                e / (n**(-1.5 - order) * (1 + abs(n * lam))**(1.5 + order)))
for order in [0, 1, 2]:
    print(f"  order {order}: max ratio vs |lam|^{1.5+order} = "
          f"{worst[order]:.4f}; vs n^-{1.5+order}(1+|z|)^{1.5+order} "
          f"= {worst2[order]:.4f}")

# ================================================================
# q_k: general Laplace enumeration, validated f=d1,h=d2,q=d3 at k=0
# and fk,hk vs cache
# ================================================================
BETA = math.log2(1.5)
LN2 = math.log(2.0)


def f_stage(kappa):
    return (1.5**kappa / (2.0 - 1.5**kappa)) / (2.0**(kappa + 1) - 1.0)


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
print(f"\ntilt: kappa0={K0:.12f} a={a_tilt:.9f} "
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


def _poly_derivs(w, c, jmax=7):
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


def laplace_coeffs(theta, wU_, ws_, Rmax=3):
    """Coeffs of m^-1,m^-2,m^-3 in peak factor (f,h,q)."""
    dU = _poly_derivs(wU_, 1j * BETA)
    dS = _poly_derivs(ws_, -1j)
    g = {j: 1j * BETA * dU[j - 2] - 1j * dS[j - 2] for j in range(2, 9)}
    sigk2 = -g[2]
    den = a_tilt + 1j * theta
    h = {i: math.factorial(i) * (-1j / den)**i for i in range(0, 7)}
    # A factors: (j, coeff c_j/j!, order j/2-1, x-power j), j=3..8
    # B factor: (i, h_i/i!, order i/2, x-power i), i=0..6
    out = []
    for R in range(1, Rmax + 1):
        total = np.zeros_like(np.asarray(theta, dtype=complex))
        # multisets of A-indices with total order <= R
        def rec(start, order2, xpow, coeff, mult):
            # order2 = 2*order used by A factors; B supplies rest
            nonlocal total
            rem2 = 2 * R - order2
            if rem2 >= 0 and rem2 <= 6:
                i = rem2  # B order i/2 = rem2/2
                p = xpow + i
                if p % 2 == 0:
                    mom = 1.0
                    for qq in range(1, p, 2):
                        mom *= qq
                    total = total + coeff * (h[i] / math.factorial(i)) \
                        * mom / sigk2**(p // 2)
            for j in range(start, 9):
                o2 = j - 2  # 2*(j/2-1)
                if order2 + o2 > 2 * R:
                    continue
                # multiplicity factor handled by dividing when same j repeats:
                # exp series: product over distinct j of (A_j)^{m_j}/m_j!
                m_new = mult.get(j, 0) + 1
                mult2 = dict(mult)
                mult2[j] = m_new
                rec(j, order2 + o2, xpow + j,
                    coeff * (g[j] / math.factorial(j)) / m_new, mult2)
        rec(3, 0, 0, np.ones_like(total), {})
        out.append(total)
    return out  # f,h,q


f0, h0, q0 = laplace_coeffs(np.array([0j]),
                            np.array([rU / (1 - rU) + 0j]),
                            np.array([rs / (1 - rs) + 0j]))
print(f"laplace at k=0: f={f0[0]:.9f} (d1={d1v:.9f}) "
      f"h={h0[0]:.9f} (d2={d2v:.9f}) q={q0[0]:.6f} (d3~{D3})")
assert abs(f0[0] - d1v) < 1e-9 and abs(h0[0] - d2v) < 1e-9
D3 = float(np.real(q0[0]))
print(f"d3 from q0: {D3:.6f}")


def build_peaks_q(k_list):
    k_list = np.asarray(k_list, dtype=float)
    eps = BETA * k_list - np.round(BETA * k_list)
    lam, delta, g2, wU_, ws_ = saddle_eps(eps)
    theta = 2 * np.pi * k_list + delta
    Ak = (a_tilt / (a_tilt + 1j * theta)) * (sig / np.sqrt(-g2))
    fk, hk, qk = laplace_coeffs(theta, wU_, ws_)
    return lam, Ak, fk, hk, qk


for name, kk, lam_c, Ak_c, fk_c, hk_c in [
        ("S", d["k_sel"], d["lam_star"], d["Ak_star"],
         d["fk_star"], d["hk_star"]),
        ("ex", d["k_ex"][:2000], d["lam_ex"][:2000], d["Ak_ex"][:2000],
         d["fk_ex"][:2000], d["hk_ex"][:2000])]:
    lam, Ak, fk, hk, qk = build_peaks_q(kk)
    print(f"{name}: max|lam-cache|={np.max(np.abs(lam-lam_c)):.3e} "
          f"max|Ak-cache|={np.max(np.abs(Ak-Ak_c)):.3e} "
          f"max|fk-cache|={np.max(np.abs(fk-fk_c)):.3e} "
          f"max|hk-cache|={np.max(np.abs(hk-hk_c)):.3e} "
          f"qk range |qk| max={np.max(np.abs(qk)):.1f} "
          f"qk[0]={qk[0]:.3f}")

# ================================================================
# Uniform model with options (adapted from midday uniform_model)
# ================================================================
_ZETA_CACHE = {}


def li_small(s, mu):
    if s not in _ZETA_CACHE:
        _ZETA_CACHE[s] = ([float(sp_zeta(s - j)) for j in range(15)],
                          float(gamma(1 - s)))
    coeff, gam = _ZETA_CACHE[s]
    mu = np.asarray(mu, dtype=complex)
    total = gam * mu**(s - 1)
    term = np.ones_like(mu)
    for j, zv in enumerate(coeff):
        if j > 0:
            term = term * (-mu) / j
        total = total + zv * term
    return total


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


RATIO = {0.5: 1.0, 1.5: -1.5, 2.5: 3.75, 3.5: -13.125}


def shifted_ratio(grid, r, alpha):
    N = grid - r
    return grid**1.5 * RATIO[alpha] * np.exp(
        gammaln(N - alpha) - gammaln(N + 1))


def kernel_K_F(j, l, grid, lam_chunk, corr_order=0):
    """Kernel matrix grid x chunk, F-approx (+subleading corrections)
    for both-half; exact shifted ratio if one index even."""
    alpha, beta = j / 2, l / 2
    n = grid[:, None]
    L = lam_chunk[None, :]
    if j % 2 == 1 and l % 2 == 1:
        z = n * L
        tot = F_gen(j, l, z)
        if corr_order >= 1:
            tot = tot - (alpha / 2) * F_gen(j + 2, l, z) / n \
                      - (beta / 2) * F_gen(j, l + 2, z) / n
        if corr_order >= 2:
            _, c2a, _ = c_coefs(alpha)
            _, c2b, _ = c_coefs(beta)
            tot = tot + (c2a / ((alpha + 1) * (alpha + 2))
                         * F_gen(j + 4, l, z)
                         + alpha * beta / 4 * F_gen(j + 2, l + 2, z)
                         + c2b / ((beta + 1) * (beta + 2))
                         * F_gen(j, l + 4, z)) / n**2
        return n**(0.5 - alpha - beta) * tot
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
    return np.zeros((len(grid), len(lam_chunk)), dtype=complex)


UG = GRID[::2]  # step-50 grid, as midday
_TSUM_CACHE = {}
WINDOWS = [(500, 2000), (500, 5000), (1000, 2000), (1000, 20000),
           (3000, 20000), (5000, 10000), (10000, 20000),
           (14000, 20000)]


def e_coeffs(A1b, A2b, A3b):
    a = [0, s1, A1b, Bv, A2b, B2v, A3b,
         C_BR * math.sqrt(math.pi)
         * (-35 / 192 + 19 * d1v / 24 - 2 * d2v / 3 + 16 * D3 / 105)]
    e = [1.0]
    for m in range(1, 8):
        # e_m = sum over partitions via exp recurrence:
        # e_m = a_m + sum_{partition} ... use Bell recurrence
        # m e_m = sum_{k=1}^m k a_k e_{m-k}  (for exp of power series
        # in x with a_k x^k; here x=t^{1/2})
        e.append(sum(k * a[k] * e[m - k] for k in range(1, m + 1)) / m)
    return a, e


def c3_bg_of(A1b, A2b, A3b):
    a, e = e_coeffs(A1b, A2b, A3b)
    coeff3, coeff5 = e[3] / s1, e[5] / s1
    _, c2_32, _ = c_coefs(1.5)
    _, _, c3_12 = c_coefs(0.5)
    return (c3_12 - 1.5 * coeff3 * c2_32 + 3.75 * coeff5 * 35 / 8
            - (105 / 8) * (e[7] / s1))


# qk for all peak sets (small subsets used; alloc3 uses S+ex)
QK = {}
for name, kk in [("S", d["k_sel"]), ("ex", d["k_ex"]),
                 ("ultra", d["k_ultra"])]:
    _, _, _, _, qk = build_peaks_q(kk)
    QK[name] = qk
    log(f"qk built {name}: {len(kk)} peaks, max|qk|={np.max(np.abs(qk)):.4f}")


def uniform_model(thr_small, jmax_sum=5, kernel_mode="F", A3b=0.0,
                  use_ultra=True, verbose=True):
    """kernel_mode: 'F','F1','F2' (corr order), 'exact'."""
    small = []
    pi_small_base = np.zeros(len(UG))
    alloc2_nonsmall = 0.0
    for name, kk, lam, Ak, fk, hk, D, f_, g_, alloc2 in [
            ("S", d["k_sel"], d["lam_star"], d["Ak_star"],
             d["fk_star"], d["hk_star"], d["D_star"],
             d["f_S_direct"], d["g_S_smooth"], d["alloc2_S"]),
            ("ex", d["k_ex"], d["lam_ex"], d["Ak_ex"],
             d["fk_ex"], d["hk_ex"], d["D_ex"],
             d["f_ex_tab"], d["g_ex_smooth"], d["alloc2_ex"])]:
        alam = np.abs(lam)
        m = alam <= thr_small
        small.append((Ak[m], lam[m], fk[m], hk[m], QK[name][m]))
        pi_small_base += pi_component(
            UG, Ak[m], lam[m], D[m], f_=f_[m], g_=g_[m],
            g_mask=alam[m] > 0.0005)
        alloc2_nonsmall += alloc2[alam > thr_small].sum()
    if use_ultra:
        lam, Ak = d["lam_u"], d["Ak_u"]
        m = np.abs(lam) <= thr_small
        small.append((Ak[m], lam[m], d["fk_u"][m], d["hk_u"][m],
                      QK["ultra"][m]))
        pi_small_base += pi_component(
            UG, Ak[m], lam[m], d["D_u"][m], f_=d["f_u_tab"][m])
    Ak_s = np.concatenate([s_[0] for s_ in small])
    lam_s = np.concatenate([s_[1] for s_ in small])
    fk_s = np.concatenate([s_[2] for s_ in small])
    hk_s = np.concatenate([s_[3] for s_ in small])
    qk_s = np.concatenate([s_[4] for s_ in small])
    mu = -lam_s
    P1 = C_BR * Ak_s * (li_small(1.5, mu) + fk_s * li_small(2.5, mu)
                        + hk_s * li_small(3.5, mu)
                        + qk_s * li_small(4.5, mu))
    Pp1 = C_BR * Ak_s * (li_small(0.5, mu) + fk_s * li_small(1.5, mu)
                         + hk_s * li_small(2.5, mu)
                         + qk_s * li_small(3.5, mu))
    S0 = np.sum(2 * np.real(P1))
    alloc1_A1 = np.sum(-2 * np.real(Pp1))
    A1b = A1_ABEL - alloc1_A1
    A2b = A2_smooth + alloc2_nonsmall
    c1_bg = d1v - 1.5 * A1b - math.pi * C_BR**2
    coeff3 = 0.25 - 2 * d1v / 3 + A1b + 2 * math.pi * C_BR**2 / 3
    coeff5 = (13 / 96 - d1v / 2 + 4 * d2v / 15 + A2b
              + A1b * (0.25 - 2 * d1v / 3)
              + math.pi * C_BR**2 * (0.5 - 4 * d1v / 3)
              + A1b**2 / 2 + 2 * math.pi * C_BR**2 * A1b / 3
              + 2 * math.pi**2 * C_BR**4 / 15)
    c2_bg = 25 / 128 - 45 / 16 * coeff3 + 15 / 4 * coeff5
    c3_bg = c3_bg_of(A1b, A2b, A3b) if jmax_sum >= 7 else 0.0
    acoef, e = e_coeffs(A1b, A2b, A3b)
    z12, z32, z52, z72, z92 = (float(sp_zeta(0.5)), float(sp_zeta(1.5)),
                               float(sp_zeta(2.5)), float(sp_zeta(3.5)),
                               float(sp_zeta(4.5)))
    zm12, zm32 = float(sp_zeta(-0.5)), float(sp_zeta(-1.5))
    sqpi = math.sqrt(math.pi)
    b = [C_BR * (z32 + fk_s * z52 + hk_s * z72 + qk_s * z92),
         np.full(len(Ak_s), s1, dtype=complex),
         C_BR * (-z12 - fk_s * z32 - hk_s * z52 - qk_s * z72),
         C_BR * sqpi * (-0.5 + 4 * fk_s / 3),
         C_BR * (-z12 / 2 + zm12 / 2 + fk_s * (-z32 / 2 + z12 / 2)
                 + hk_s * (-z52 / 2 + z32 / 2)
                 + qk_s * (-z72 / 2 + z52 / 2)),
         C_BR * sqpi * (-13 / 48 + fk_s - 8 * hk_s / 15),
         C_BR * ((-z12 / 3 + zm12 / 2 - zm32 / 6)
                 + fk_s * (-z32 / 3 + z12 / 2 - zm12 / 6)
                 + hk_s * (-z52 / 3 + z32 / 2 - z12 / 6)
                 + qk_s * (-z72 / 3 + z52 / 2 - z32 / 6)),
         C_BR * sqpi * (-35 / 192 + 19 * fk_s / 24 - 2 * hk_s / 3
                        + 16 * qk_s / 105)]
    unif = np.zeros(len(UG))
    # cached weighted kernel sums T[l,j2,l2] = sum_k 2Re[Ak b_l K_{j2,l2}]
    def Tsum(l, j2, l2, exact=False):
        key = (thr_small, l, j2, l2, exact)
        if key in _TSUM_CACHE:
            return _TSUM_CACHE[key]
        tot = np.zeros(len(UG))
        pref0 = Ak_s * b[l]
        if exact:
            K = K_exact_recurrence(j2 / 2, l2 / 2, lam_s, UG)
            tot = np.sum(2 * np.real(K * pref0[None, :]), axis=1)
        else:
            for s_ in range(0, len(Ak_s), 4000):
                idx = np.arange(s_, min(s_ + 4000, len(Ak_s)))
                K = kernel_K_F(j2, l2, UG, lam_s[idx], corr_order=0)
                tot += np.sum(2 * np.real(K * pref0[idx][None, :]),
                              axis=1)
        _TSUM_CACHE[key] = tot
        return tot
    for j in range(8):
        for l in range(8):
            if j + l == 0 or j + l > jmax_sum:
                continue
            if j % 2 == 0 and l % 2 == 0:
                continue
            if j % 2 == 1 and l % 2 == 1:
                alpha, beta = j / 2, l / 2
                if kernel_mode == "exact":
                    contrib = Tsum(l, j, l, exact=True)
                elif kernel_mode == "F":
                    contrib = Tsum(l, j, l)
                elif kernel_mode == "F1":
                    # K_{j+2,l}^F already carries the relative 1/n
                    contrib = (Tsum(l, j, l)
                               - (j / 4) * Tsum(l, j + 2, l)
                               - (l / 4) * Tsum(l, j, l + 2))
                elif kernel_mode == "F2":
                    _, c2a, _ = c_coefs(alpha)
                    _, c2b, _ = c_coefs(beta)
                    contrib = (Tsum(l, j, l)
                               - (j / 4) * Tsum(l, j + 2, l)
                               - (l / 4) * Tsum(l, j, l + 2)
                               + (c2a / ((alpha + 1) * (alpha + 2))
                                  * Tsum(l, j + 4, l)
                                  + alpha * beta / 4
                                  * Tsum(l, j + 2, l + 2)
                                  + c2b / ((beta + 1) * (beta + 2))
                                  * Tsum(l, j, l + 4)))
                else:
                    raise ValueError(kernel_mode)
                unif += e[j] / s1 * contrib
            else:
                pref = e[j] * Ak_s * b[l] / s1
                for s_ in range(0, len(Ak_s), 4000):
                    idx = np.arange(s_, min(s_ + 4000, len(Ak_s)))
                    K = kernel_K_F(j, l, UG, lam_s[idx], corr_order=0)
                    unif += np.sum(2 * np.real(K * pref[idx][None, :]),
                                   axis=1)
    unif *= math.exp(-S0)
    pi_nonsmall = p_final[::2] - pi_small_base
    model = (math.exp(-S0) * (1 + c1_bg / UG + c2_bg / UG**2
                              + c3_bg / UG**3)
             + pi_nonsmall + unif)
    resid = rel_all[UG.astype(int)] - (model - 1)
    if verbose:
        print(f"\nthr={thr_small:g} j+l<={jmax_sum} mode={kernel_mode} "
              f"A3b={A3b:.3f}: {len(Ak_s)} small, S0={S0:.3e}, "
              f"A1b={A1b:.6f} A2b={A2b:.6f} c1_bg={c1_bg:.6f} "
              f"c2_bg={c2_bg:.3f} c3_bg={c3_bg:.1f}")
        for lo, hi in WINDOWS:
            m = (UG >= lo) & (UG <= hi)
            gg, r = UG[m], resid[m]
            dc2 = np.sum(r / gg**2) / np.sum(1 / gg**4)
            print(f"  {lo:5d}..{hi:5d}: rms={np.sqrt(np.mean(r**2)):.3e} "
                  f"mean={np.mean(r):+.3e} extra_c2={dc2:+.2f}")
    return dict(model=model, resid=resid, S0=S0, A1b=A1b, A2b=A2b,
                c1_bg=c1_bg, c2_bg=c2_bg, c3_bg=c3_bg,
                Ak_s=Ak_s, lam_s=lam_s)


log("uniform variants thr=0.005")
V0 = uniform_model(0.005, 5, "F")
V1 = uniform_model(0.005, 5, "F1")
V2 = uniform_model(0.005, 5, "F2")
V3 = uniform_model(0.005, 5, "exact")
V4 = uniform_model(0.005, 6, "exact")
V5 = uniform_model(0.005, 7, "exact", A3b=0.0)
# A3b linear: derivative via A3b=1
V5b = uniform_model(0.005, 7, "exact", A3b=1.0, verbose=False)
dresid_dA3 = V5b["resid"] - V5["resid"]  # resid change per unit A3b
print("\nA3b fit (j+l<=7 exact, thr=0.005), resid ~ resid0 + A3b*dresid:")
for lo, hi in WINDOWS:
    m = (UG >= lo) & (UG <= hi)
    A3fit = -np.sum(V5["resid"][m] * dresid_dA3[m]) \
        / np.sum(dresid_dA3[m]**2)
    r = V5["resid"][m] + A3fit * dresid_dA3[m]
    print(f"  {lo:5d}..{hi:5d}: A3b_fit={A3fit:+.2f} "
          f"rms_after={np.sqrt(np.mean(r**2)):.3e} "
          f"c3_bg={c3_bg_of(V5['A1b'], V5['A2b'], A3fit):.0f}")
# choose A3b from 500..5000 fit, report all windows
m = (UG >= 500) & (UG <= 5000)
A3_star = -np.sum(V5["resid"][m] * dresid_dA3[m]) / np.sum(dresid_dA3[m]**2)
print(f"A3b* (500..5000 fit) = {A3_star:.3f}")
V6 = uniform_model(0.005, 7, "exact", A3b=A3_star)
print("resid at sample n (V0 / V3 / V6):")
for nn in [500, 750, 1000, 1500, 2000, 3000, 5000, 10000, 20000]:
    i = int((nn - 500) // 50)
    print(f"  n={nn:6d}: {V0['resid'][i]:+.3e} {V3['resid'][i]:+.3e} "
          f"{V6['resid'][i]:+.3e}")

# thr=0.001 cross-check with alloc3 prediction
log("uniform thr=0.001 + alloc3")
W5 = uniform_model(0.001, 7, "exact", A3b=0.0)
W5b = uniform_model(0.001, 7, "exact", A3b=1.0, verbose=False)
dresid_W = W5b["resid"] - W5["resid"]
for lo, hi in [(500, 5000), (1000, 20000), (3000, 20000)]:
    m = (UG >= lo) & (UG <= hi)
    A3fit = -np.sum(W5["resid"][m] * dresid_W[m]) / np.sum(dresid_W[m]**2)
    r = W5["resid"][m] + A3fit * dresid_W[m]
    print(f"  thr=0.001 {lo}..{hi}: A3b_fit={A3fit:+.2f} "
          f"rms_after={np.sqrt(np.mean(r**2)):.3e}")


def alloc3_pairs(Ak, lam, fk, hk, qk):
    """2Re[-P_k'''(1)/6], P_k=C Ak[Li3/2+fk Li5/2+hk Li7/2+qk Li9/2]
    at e^lam w.  Also alloc1,alloc2 for validation."""
    mu = -lam
    def Ls(s):
        return li_small(s, mu)
    Pp = C_BR * Ak * (Ls(0.5) + fk * Ls(1.5) + hk * Ls(2.5)
                      + qk * Ls(3.5))
    Ppp = C_BR * Ak * ((Ls(-0.5) - Ls(0.5)) + fk * (Ls(0.5) - Ls(1.5))
                       + hk * (Ls(1.5) - Ls(2.5))
                       + qk * (Ls(2.5) - Ls(3.5)))
    Pppp = C_BR * Ak * ((Ls(-1.5) - 3 * Ls(-0.5) + 2 * Ls(0.5))
                        + fk * (Ls(-0.5) - 3 * Ls(0.5) + 2 * Ls(1.5))
                        + hk * (Ls(0.5) - 3 * Ls(1.5) + 2 * Ls(2.5))
                        + qk * (Ls(1.5) - 3 * Ls(2.5) + 2 * Ls(3.5)))
    return (2 * np.real(-Pp), 2 * np.real(Ppp / 2),
            2 * np.real(-Pppp / 6))


for thr in [0.005, 0.002, 0.001, 0.0005]:
    tot1 = tot2 = tot3 = 0.0
    for name, lam, Ak, fk, hk in [
            ("S", d["lam_star"], d["Ak_star"], d["fk_star"], d["hk_star"]),
            ("ex", d["lam_ex"], d["Ak_ex"], d["fk_ex"], d["hk_ex"])]:
        m = np.abs(lam) > thr
        a1, a2, a3 = alloc3_pairs(Ak[m], lam[m], fk[m], hk[m],
                                  QK[name][m])
        tot1 += a1.sum(); tot2 += a2.sum(); tot3 += a3.sum()
    print(f"alloc nonsmall |lam|>{thr:g}: alloc1={tot1:+.6f} "
          f"alloc2={tot2:+.4f} alloc3={tot3:+.2f}")
# alloc in band 0.001<|lam|<=0.005 (predicted A3b shift thr .005->.001)
band3 = 0.0
for name, lam, Ak, fk, hk in [
        ("S", d["lam_star"], d["Ak_star"], d["fk_star"], d["hk_star"]),
        ("ex", d["lam_ex"], d["Ak_ex"], d["fk_ex"], d["hk_ex"])]:
    m = (np.abs(lam) > 0.001) & (np.abs(lam) <= 0.005)
    _, _, a3 = alloc3_pairs(Ak[m], lam[m], fk[m], hk[m], QK[name][m])
    band3 += a3.sum()
print(f"alloc3 band 0.001<|lam|<=0.005: {band3:+.2f} "
      f"(predicted A3b(0.001)-A3b(0.005))")

# ================================================================
# A_k^2 conjugate-pair singular-singular term magnitude
# ================================================================
Ak_s, lam_s = V6["Ak_s"], V6["lam_s"]
print(f"\nsmall peaks: sum|Ak|={np.abs(Ak_s).sum():.3e} "
      f"sum|Ak|^2={(np.abs(Ak_s)**2).sum():.3e}")
pair = np.zeros(len(UG))
for s_ in range(0, len(Ak_s), 4000):
    idx = np.arange(s_, min(s_ + 4000, len(Ak_s)))
    z = np.outer(UG, lam_s[idx])
    term = (s1**2 * np.abs(Ak_s[idx])**2)[None, :] \
        * np.exp(z) / np.sqrt(UG)[:, None] * F_gen(1, 1, -2 * z)
    pair += np.sum(np.real(term), axis=1)
for lo, hi in [(500, 2000), (1000, 20000)]:
    m = (UG >= lo) & (UG <= hi)
    print(f"  Ak^2 pair term {lo}..{hi}: rms={np.sqrt(np.mean(pair[m]**2)):.3e} "
          f"max={np.max(np.abs(pair[m])):.3e} mean={np.mean(pair[m]):+.3e}")

# Delta-baseline version: baseline extra7 + Delta_lead + Delta_sub
# Delta_sub = subleading correction to (1,1) kernel term only:
# s1 Ak [K11_exact - n^-1/2 F(z)] summed over |lam|<=0.005, minus
# what baseline already has? Baseline Pi has lead+f+g(thr) local and
# c1/c2 alloc; midday Delta subtracted alloc const/alloc1/local
# lead/f/g-dom.  Here just report size of s1 Ak*(K11exact-K11F) sum
# and of corr1 approx, as scale of kernel-approx error in Delta.
print("\nkernel-approx error scale in Delta (sum s1 Ak (K11exact-F)):")
err_sum = np.zeros(len(UG))
for s_ in range(0, len(Ak_s), 4000):
    idx = np.arange(s_, min(s_ + 4000, len(Ak_s)))
    Kex = K_exact_recurrence(0.5, 0.5, lam_s[idx], UG)
    KF = kernel_K_F(1, 1, UG, lam_s[idx], corr_order=0)
    err_sum += np.sum(2 * np.real(s1 * Ak_s[idx][None, :]
                                  * (Kex - KF)), axis=1)
for nn in [500, 1000, 2000, 5000, 20000]:
    i = int((nn - 500) // 50)
    print(f"  n={nn:6d}: {err_sum[i]:+.3e}")

# implied A3_smooth and c3 predictions by thr (alloc3 separation)
alloc3_nonsmall = {}
for thr in [0.005, 0.002, 0.001, 0.0005]:
    tot3 = 0.0
    for name, lam, Ak, fk, hk in [
            ("S", d["lam_star"], d["Ak_star"], d["fk_star"], d["hk_star"]),
            ("ex", d["lam_ex"], d["Ak_ex"], d["fk_ex"], d["hk_ex"])]:
        m = np.abs(lam) > thr
        _, _, a3 = alloc3_pairs(Ak[m], lam[m], fk[m], hk[m], QK[name][m])
        tot3 += a3.sum()
    alloc3_nonsmall[thr] = tot3
A3_smooth_implied = A3_star - alloc3_nonsmall[0.005]
print(f"\nimplied A3_smooth = A3b*(0.005)-alloc3_nonsmall(0.005) "
      f"= {A3_star:.2f}-{alloc3_nonsmall[0.005]:.2f} "
      f"= {A3_smooth_implied:.2f}")
print(f"c3_smooth (A1 Abel, A2_smooth, A3_smooth implied) = "
      f"{c3_bg_of(A1_ABEL, A2_smooth, A3_smooth_implied):.0f}")
for thr in [0.005, 0.002, 0.001, 0.0005]:
    # A1b/A2b at thr from uniform_model bookkeeping (recompute alloc1/2)
    print(f"  thr={thr:g}: alloc3_nonsmall={alloc3_nonsmall[thr]:+.2f} "
          f"A3b_pred={A3_smooth_implied+alloc3_nonsmall[thr]:+.2f}")
print(f"F1-F0 resid diff rms={np.sqrt(np.mean((V1['resid']-V0['resid'])**2)):.3e} "
      f"F2-F0 rms={np.sqrt(np.mean((V2['resid']-V0['resid'])**2)):.3e} "
      f"exact-F rms={np.sqrt(np.mean((V3['resid']-V0['resid'])**2)):.3e}")

print(f"\nDONE in {time.time()-T0:.1f}s")
