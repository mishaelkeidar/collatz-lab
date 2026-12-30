#!/usr/bin/env python3
"""
Track B extra3 (29 Dec 2026): correction term for the tau tail and for P_n.

Stage model as before: xi = s - beta*U, beta=log2(3/2), U,s iid
Geometric(1/2) on {1,2,...}; S_n=sum xi, P_n=Prob(S_n<0),
tau=min{k:S_k>0}.  Tilt at kappa0 (minimiser of f(kappa)=E[2^{-kappa xi}]),
rho=f(kappa0), Q = tilted law, X=-S (mean 0 under Q), a=kappa0*ln2.
  r_n := P_n/rho^n = E_Q[e^{-a X_n} 1{X_n>0}]
  t_n := Prob(tau>n)/rho^n = E_Q[e^{-a X_n} 1{tau>n}],  R_n=t_n n^{3/2}.

Findings checked here (see reports/track-b/trackB_2026-12-29_extra3.md for derivation
and for what is formal vs proved vs fitted):
  * P_n:  r_n = (C_BR/sqrt(n)) * (1 + d1/n + Pi_n + ...),
    d1 = -3.477405 (Edgeworth main-peak term), Pi_n = Diophantine
    "near-lattice peak" sum over Fourier peaks theta=2*pi*k, k!=0.
    There is NO constant c/sqrt(n) term and d1/n alone is not the
    correction: Pi_n oscillates (dominant k=53,306,665, the continued
    fraction denominators of beta) with amplitude ~1e-3 at n~10^3 and
    ~1.2e-4 at n=50000.
  * tau:  R_n = C_tau * (1 + c1/n + Pi_n^tau + c2/n^2 + ...),
    c1 = -10.60 predicted from Spitzer generating function +
    singularity analysis, Pi_n^tau = same peaks damped by
    D_k = exp(-2 sqrt(pi) C_BR sqrt(lambda_k) + A1 lambda_k).
    Exact DP under Q (moving band) to n=5000: R_5000=2.43145,
    C_tau=2.43671.  Fit on n=500..5000 gives c1=-10.59, peak
    amplitude factor alpha=1.03, rms residual 2.1e-5 (vs 6.4e-4
    without the peak term).

DP: distribution of (M,D)=(total U,total s) under Q, separable geometric
IIR transitions, killing when D>=beta*M (X<=0), moving window
centre (muU*k, mus*k), half-widths 25+6*sd*sqrt(k).  Values are O(1)
under Q (no underflow).  Truncation checked against a 7.5-sigma window.
"""

import math
import time

import mpmath as mp
import numpy as np
from scipy.signal import lfilter
from scipy.special import betainc, gammaln, zeta

BETA = math.log2(1.5)
LN2 = math.log(2.0)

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
rU = 1.5**K0 / 2.0            # Q-geometric ratio for U
rs = 2.0 ** (-(K0 + 1))       # Q-geometric ratio for s
muU = 1.0 / (1.0 - rU)
mus = 1.0 / (1.0 - rs)
varU = rU / (1.0 - rU) ** 2
vars_ = rs / (1.0 - rs) ** 2
sig2 = vars_ + BETA**2 * varU
sig = math.sqrt(sig2)
C_BR = 1.0 / (A_TILT * math.sqrt(2.0 * math.pi * sig2))
print(f"kappa0={K0:.12f} rho={RHO:.12f} a={A_TILT:.9f}")
print(f"rU={rU:.9f} rs={rs:.9f} muU={muU:.6f} mus={mus:.6f}")
print(f"varU={varU:.6f} vars={vars_:.6f} sig2={sig2:.9f} C_BR={C_BR:.9f}")
assert abs(mus - BETA * muU) < 1e-12

# cumulants of xi=s-beta*U under Q (geometric cumulant formulas)
def geom_cumulants(r):
    p = 1.0 - r
    return [1.0 / p, r / p**2, r * (1 + r) / p**3,
            r * (1 + 4 * r + r * r) / p**4]


cs = geom_cumulants(rs)
cU = geom_cumulants(rU)
k_xi = [cs[i] + ((-BETA) ** (i + 1)) * cU[i] for i in range(4)]
lam3 = -k_xi[2] / sig**3     # standardised 3rd cumulant of X=-xi
lam4 = k_xi[3] / sig**4
# Edgeworth main-peak coefficient for r_n (formal; see md file)
d1 = -1.0 / (A_TILT**2 * sig2) - lam3 / (2 * sig * A_TILT) \
    + lam4 / 8.0 - 5.0 * lam3**2 / 24.0
print(f"cumulants xi_Q: {[round(x, 6) for x in k_xi]}")
print(f"lam3_X={lam3:.9f} lam4_X={lam4:.9f}  d1={d1:.9f}")

# ------------------------------------------------------------ exact P_n / r_n
def p_n(n):
    """P_n exact via negative-binomial sums (previous sessions)."""
    m = np.arange(n, 6 * n + 101, dtype=float)
    log_pm = gammaln(m) - gammaln(n) - gammaln(m - n + 1) - m * LN2
    d = np.ceil(BETA * m).astype(int) - 1
    cdf = np.zeros_like(m)
    mask = d >= n
    cdf[mask] = betainc(n, d[mask] - n + 1, 0.5)
    return float(np.sum(np.exp(log_pm) * cdf))


def r_n_tilted(n, nsig=14.0, jmax=160):
    """r_n=E_Q[e^{-aX_n}1{X_n>0}] by summing over M (Q-law) and
    d=floor(beta*m)-j, j=0..jmax (weight e^{-a(frac+j)} decays)."""
    sdM = math.sqrt(varU * n)
    mlo = max(n, int(math.floor(muU * n - nsig * sdM)))
    mhi = int(math.ceil(muU * n + nsig * sdM))
    m = np.arange(mlo, mhi + 1, dtype=float)
    log_pM = (gammaln(m) - gammaln(n) - gammaln(m - n + 1)
              + n * math.log(1 - rU) + (m - n) * math.log(rU))
    bm = BETA * m
    fl = np.floor(bm)
    frac = bm - fl
    j = np.arange(jmax + 1, dtype=float)
    d = fl[:, None] - j[None, :]
    valid = d >= n
    dd = np.where(valid, d, n)
    log_pD = (gammaln(dd) - gammaln(n) - gammaln(dd - n + 1)
              + n * math.log(1 - rs) + (dd - n) * math.log(rs))
    X = frac[:, None] + j[None, :]
    inner = np.sum(np.where(valid, np.exp(log_pD - A_TILT * X), 0.0), axis=1)
    return float(np.sum(np.exp(log_pM) * inner))


for n in [10, 50, 100, 500]:
    rel = r_n_tilted(n) / (p_n(n) / RHO**n) - 1.0
    assert abs(rel) < 1e-10, (n, rel)
print("r_n tilted sum matches exact P_n/rho^n for n=10,50,100,500")

# ------------------------------------------------------------ Fourier peaks
def peak_params(kmax):
    """For theta_k=2*pi*k: phi_k=phi_X(theta_k) (s-factor =1 there),
    b_k=(log phi_X)'(theta_k), sigk2=-(log phi_X)''(theta_k),
    lambda_k=log phi_k + b_k^2/(2 sigk2)  (peak exponent rate),
    Ak = a/(a+i theta_k) * sig/sqrt(sigk2)  (peak amplitude, one side).
    Peak contribution to r_n/(C_BR/sqrt(n)) from pair +-k:
        2 Re[ Ak * exp(lambda_k n) ]   (formal Gaussian peak approx)."""
    k = np.arange(1, kmax + 1, dtype=float)
    th = 2.0 * np.pi * k
    eb = np.exp(1j * BETA * th)
    phi = (1 - rU) * eb / (1 - rU * eb)
    b = 1j * BETA / (1 - rU * eb) - 1j * mus
    logpp = -BETA**2 * rU * eb / (1 - rU * eb) ** 2 - vars_
    sigk2 = -logpp
    lam = np.log(phi) + b**2 / (2.0 * sigk2)
    Ak = (A_TILT / (A_TILT + 1j * th)) * (sig / np.sqrt(sigk2))
    return k, Ak, lam


# continued fraction of beta
x = BETA
cf = []
for _ in range(16):
    ai = int(math.floor(x))
    cf.append(ai)
    x = 1.0 / (x - ai)
print(f"continued fraction of beta: {cf}")

k_all, Ak_all, lam_all = peak_params(100000)
print("\ndominant peaks (k = CF denominators and neighbours):")
print("   k    eps_k=k*beta-round     2|Ak|      gamma=-Re lam   "
      "omega=Im lam   period")
for s in [12, 41, 53, 106, 306, 359, 665, 1330, 15601]:
    epsk = s * BETA - round(s * BETA)
    print(f"{s:6d}  {epsk:+.8f}   {abs(2*Ak_all[s-1]):.3e}  "
          f"{-lam_all[s-1].real:.3e}   {lam_all[s-1].imag:+.6f}  "
          f"{2*math.pi/abs(lam_all[s-1].imag):9.1f}")


def peak_sum_r(n):
    mask = np.real(lam_all) * n > -40
    return float(np.sum(2.0 * np.real(Ak_all[mask]
                                       * np.exp(lam_all[mask] * n))))


print("\nP_n prefactor: ratio = r_n/(C_BR/sqrt(n))")
print("     n      ratio-1      d1/n        Pi_n(peak)   resid after both")
for n in [100, 400, 1000, 2000, 5000, 8000, 20000, 50000]:
    ratio = r_n_tilted(n) / (C_BR / math.sqrt(n))
    pi_n = peak_sum_r(n)
    print(f"{n:7d}  {ratio-1:+.6e}  {d1/n:+.6e}  {pi_n:+.6e}   "
          f"{ratio-1-d1/n-pi_n:+.3e}")

# ------------------------------------------------- series, C_tau, c1 prediction
M_SER = 2500
r_arr = np.array([p_n(m) / RHO**m for m in range(1, M_SER + 1)])
m_arr = np.arange(1, M_SER + 1, dtype=float)
eps_arr = r_arr - C_BR * m_arr**-0.5 - C_BR * d1 * m_arr**-1.5


def tail_pow(s, M):
    """sum_{m>M} m^{-s}, Euler-Maclaurin."""
    return M ** (1 - s) / (s - 1) - 0.5 * M**-s + s / 12.0 * M ** (-s - 1)


A0 = np.sum(r_arr / m_arr) + C_BR * (tail_pow(1.5, M_SER)
                                     + d1 * tail_pow(2.5, M_SER))
C_TAU = C_BR * math.exp(A0)

# tail of sum eps_m: eps_m ~ C_BR m^{-1/2} Pi_m for m>M_SER; sum the peak
# terms by integral + Euler-Maclaurin half term (mpmath incomplete gamma)
sel_tail = np.where((np.real(lam_all) > -0.002)
                    & (np.abs(2 * Ak_all) > 1e-6))[0]


def s_tail(lam, M, power):
    lam_c = mp.mpc(lam.real, lam.imag)
    integ = (-lam_c) ** (power - 1) * mp.gammainc(1 - power,
                                                   -lam_c * M, mp.inf)
    em = mp.mpf("0.5") * M ** (-power) * mp.e ** (lam_c * M)
    return complex(integ + em)


tail_eps = C_BR * sum(2.0 * np.real(Ak_all[i]
                                    * s_tail(lam_all[i], M_SER, 0.5))
                      for i in sel_tail)
S_eps = eps_arr.sum() + tail_eps
A1 = -C_BR * zeta(0.5) - d1 * C_BR * zeta(1.5) - S_eps
c1_pred = d1 - 1.5 * A1 - math.pi * C_BR**2
print(f"\nsum eps_m (m<={M_SER}) = {eps_arr.sum():.6f}, "
      f"peak tail = {tail_eps:+.6f}, S_eps = {S_eps:.6f}")
print(f"A0 = sum r_m/m = {A0:.9f},  C_tau = {C_TAU:.9f}")
print(f"A1 = {A1:.6f},  c1_pred = d1 - 1.5*A1 - pi*C_BR^2 = {c1_pred:.6f}")

# ------------------------------------------------------------ DP under Q
def dp_tau(N, nsig=6.0, base=25.0):
    """t_n = Prob(tau>n)/rho^n for n=1..N, exact DP over (M,D) under Q
    with killing X<=0 and a moving window (see module docstring)."""
    sdU = math.sqrt(varU)
    sds = math.sqrt(vars_)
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
        F *= dd[None, :] < BETA * mm[:, None]     # kill X<=0
        m_lo, m_hi, d_lo, d_hi = nm_lo, nm_hi, nd_lo, nd_hi
        wm = np.exp(-A_TILT * BETA * (mm - muU * kk))
        wd = np.exp(A_TILT * (dd - mus * kk))
        ts[kk - 1] = wm @ (F @ wd)
        if kk % 1000 == 0:
            print(f"  DP k={kk} ({time.time()-t0:.0f}s) shape={F.shape}",
                  flush=True)
    print(f"DP N={N} nsig={nsig}: {time.time()-t0:.1f}s")
    return ts


ts = dp_tau(5000, nsig=6.0)
n_arr = np.arange(1, 5001, dtype=float)
R_arr = ts * n_arr**1.5
rel = R_arr / C_TAU - 1.0
print("\n n      R_n       R_n/C_tau-1    (rel)*n")
for n in [100, 400, 600, 1000, 2000, 3000, 4000, 5000]:
    print(f"{n:5d}  {R_arr[n-1]:.6f}   {rel[n-1]:+.6e}   {rel[n-1]*n:+.4f}")
assert abs(R_arr[599] - 2.3926) < 1e-3      # journal value at n=600

# truncation check: wider window to n=1200
ts_wide = dp_tau(1200, nsig=7.5)
R_wide = ts_wide[1199] * 1200**1.5
print(f"truncation check R_1200: nsig=6 {R_arr[1199]:.8f} vs "
      f"nsig=7.5 {R_wide:.8f}, rel diff {R_arr[1199]/R_wide-1:+.2e}")
assert abs(R_arr[1199] / R_wide - 1) < 1e-5

# Spitzer identity numeric check: sum q_n z^n = exp(sum P_m z^m/m)
z = 0.5
lhs = 1.0 + np.sum(ts * (RHO * z) ** n_arr)
rhs = math.exp(np.sum(r_arr * (RHO * z) ** m_arr / m_arr))
print(f"Spitzer check z=0.5: LHS={lhs:.12f} RHS={rhs:.12f} "
      f"diff={lhs-rhs:+.2e}")
assert abs(lhs - rhs) < 1e-9

# ------------------------------------------------------------ fits for tau
grid = np.arange(500, 5001, 5, dtype=float)
y = rel[grid.astype(int) - 1]
sel = np.where((np.real(lam_all) > -0.02)
               & (np.abs(2 * Ak_all)
                  * np.exp(np.real(lam_all) * 500) > 2e-7))[0]
lam_s = lam_all[sel]
D_s = np.exp(-2.0 * math.sqrt(math.pi) * C_BR * np.sqrt(lam_s)
             + A1 * lam_s)
E = np.exp(np.outer(grid, lam_s))
peak_tau = np.sum(2.0 * np.real(E * (Ak_all[sel] * D_s)[None, :]), axis=1)
print(f"\ntau peak sum: {len(sel)} k-values selected, "
      f"rms={np.sqrt(np.mean(peak_tau**2)):.3e}, "
      f"max={np.max(np.abs(peak_tau)):.3e}")


def fit(cols, yy, label):
    coef, _, _, _ = np.linalg.lstsq(cols, yy, rcond=None)
    pred = cols @ coef
    print(f"{label}: coef={np.round(coef, 4)} "
          f"rms={np.sqrt(np.mean((yy-pred)**2)):.3e} "
          f"max={np.max(np.abs(yy-pred)):.3e}")
    return coef


print("fits of R_n/C_tau-1 on n=500..5000 (step 5):")
fit(np.vstack([1 / grid, 1 / grid**2]).T, y, "  c1/n + c2/n^2          ")
coef = fit(np.vstack([1 / grid, 1 / grid**2, peak_tau]).T, y,
           "  c1/n + c2/n^2 + alpha*Pi^tau")
fit(np.vstack([peak_tau, 1 / grid**2]).T, y - c1_pred / grid,
    "  c1_pred fixed: alpha, c2")
assert abs(coef[0] - c1_pred) < 0.05
assert abs(coef[2] - 1.0) < 0.1

print("\nselected n: rel, c1_pred/n, Pi^tau, residual of full model")
c2_fit = coef[1]
for n in [500, 1000, 2000, 3000, 4000, 5000]:
    i = int((n - 500) // 5)
    model = c1_pred / n + c2_fit / n**2 + peak_tau[i]
    print(f"n={n:5d} rel={y[i]:+.4e} c1/n={c1_pred/n:+.4e} "
          f"Pi_tau={peak_tau[i]:+.4e} resid={y[i]-model:+.3e}")

print("\nALL CHECKS PASSED")
