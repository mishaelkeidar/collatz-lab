#!/usr/bin/env python3
"""
Track B midday 29 Dec 2026: uniform expansion for small-|lam| peaks.

Derivation summary (see reports/track-b/trackB_2026-12-29_midday.md):
  Leading cross term between main singularity s1*(1-w)^{1/2} in
  exp(A_bg) and peak singularity p_{1/2}*(1-e^{lam}w)^{1/2},
  p_{1/2}=s1*A_k, in P_k(w)=C*A_k*Li_{3/2}(e^{lam}w)+... .
  Normalized coefficient kernel
    K_{1/2,1/2}(n,lam) = [w^n](1-w)^{1/2}(1-e^{lam}w)^{1/2}
                          / (n^{-3/2}/Gamma(-1/2))
                        ~ n^{-1/2} F(n lam),
    F(z) = (2/sqrt(pi)) z^2 int_0^1 sqrt(t(1-t)) e^{z t} dt
         = sqrt(pi) z e^{z/2} I_1(z/2).
  Endpoint t=0 (allocation, w=1):
    F(z) ~ sqrt(-z) - (3/4)(-z)^{-1/2} - (15/32)(-z)^{-3/2}
           - (105/128)(-z)^{-5/2} - ...
  Endpoint t=1 (local, w=w_k=e^{-lam}):
    F(z) ~ e^z [ sqrt(z) - (3/4) z^{-1/2} - (15/32) z^{-3/2}
                 - (105/128) z^{-5/2} - ... ]
  Hence Ak*s1*n^{-1/2}F(n lam) uniformly interpolates
  alloc const + alloc1/n + alloc2/n^2 + ... and
  Ak e^{lam n}[s1 sqrt(lam) + f_dom/n + g_dom/n^2 + ...],
  f_dom=-3 s1/(4 sqrt(lam)), g_dom=-15 s1/(32 lam^{3/2}).

Correction to extra7 baseline (c1 Abel + Pi lead+f, g thr=0.0005,
c2 free) for peaks |lam|<=0.005:
  Delta_k = 2Re{ Ak s1 n^{-1/2} F(z)
                 - Ak s1 sqrt(-lam)              (alloc const,
                    cancelled by bg/p0 constant in baseline)
                 - alloc1_dom/n,
                   alloc1_dom = -(3/4) s1 Ak/sqrt(-lam)
                 - Ak e^z s1 sqrt(lam)           (local D dom)
                 - Ak e^z f_dom/n                (local f dom)
                 - [g included] Ak e^z g_dom/n^2 }
  As |z|->infty, Delta_k -> alloc2_dom/n^2 + O(n^{-3} terms),
  alloc2_dom (single) = -(15/32) s1 Ak/(-lam)^{3/2},
  i.e. Delta supplies exactly the alloc2 that c2_pred(thr=0.005)
  omits, with a derived transition weight instead of a step thr.
  Fitted c2 with Delta included should therefore flatten near
  c2_pred(0.005)=181.25 across windows if the explanation is right.

Data: exact R_n to n=20000 and peak model from extra7 script
(exec'd once, cached to trackB_midday_cache.npz).
Almost-all density analysis only; Prob(tau>n)>0 for all n;
nothing here rules out a single divergent orbit.
"""
import math
import os
import sys

import numpy as np
from scipy.special import iv, gamma, gammaln, zeta as sp_zeta

HERE = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(HERE, "..", "..", "trackB_midday_cache.npz")


def build_cache():
    ns = {}
    src = open(os.path.join(HERE, "trackB_2026-12-29_extra7.py")).read()
    exec(compile(src, "experiments/track-b/trackB_2026-12-29_extra7.py", "exec"), ns)
    np.savez(
        CACHE,
        GRID=ns["GRID"], rel_all=ns["rel_all"], p_final=ns["p_final"],
        base=ns["base"],
        cumS=ns["cumS"], cumE=ns["cumE"], THRS=np.array(ns["THRS"]),
        k_sel=ns["k_sel"], lam_star=ns["lam_star"], Ak_star=ns["Ak_star"],
        fk_star=ns["fk_star"], hk_star=ns["hk_star"],
        D_star=ns["D_star"], f_S_direct=ns["f_S_direct"],
        g_S_smooth=ns["g_S_smooth"], alloc2_S=ns["alloc2_S"],
        lam_g=ns["lam_g"], Ak_g=ns["Ak_g"],
        k_ex=ns["k_ex"], lam_ex=ns["lam_ex"], Ak_ex=ns["Ak_ex"],
        fk_ex=ns["fk_ex"], hk_ex=ns["hk_ex"],
        D_ex=ns["D_ex"], f_ex_tab=ns["f_ex_tab"],
        g_ex_smooth=ns["g_ex_smooth"], alloc2_ex=ns["alloc2_ex"],
        k_ultra=ns["k_ultra"], lam_u=ns["lam_u"], Ak_u=ns["Ak_u"],
        fk_u=ns["fk_u"], hk_u=ns["hk_u"],
        D_u=ns["D_u"], f_u_tab=ns["f_u_tab"],
        C=np.array([ns["C"]]), s1=np.array([ns["s1_coef"]]),
        d1=np.array([ns["d1"]]), d2=np.array([ns["d2"]]),
        Bcoef=np.array([ns["B_coef"]]), B2coef=np.array([ns["B2_coef"]]),
        A1_ABEL=np.array([ns["A1_ABEL"]]),
        A2_smooth=np.array([ns["A2_smooth"]]),
        C1_NEW=np.array([ns["C1_NEW"]]),
        c2_pred_0005=np.array([ns["c2_pred_of_thr"](0.005)]),
        c2_pred_00005=np.array([ns["c2_pred_of_thr"](0.0005)]),
        c2_smooth=np.array([ns["c2_from_A2"](ns["A2_smooth"],
                                              ns["A1_ABEL"])]),
    )
    print(f"cache written {CACHE}")


if not os.path.exists(CACHE) or "fk_star" not in np.load(CACHE):
    build_cache()
d = np.load(CACHE)
GRID, rel_all, p_final = d["GRID"], d["rel_all"], d["p_final"]
C_BR, s1, C1 = float(d["C"][0]), float(d["s1"][0]), float(d["C1_NEW"][0])
print(f"C_BR={C_BR:.9f} s1={s1:.9f} c1_abel={C1:.6f} "
      f"c2_pred(0.005)={float(d['c2_pred_0005'][0]):.3f} "
      f"c2_pred(0.0005)={float(d['c2_pred_00005'][0]):.3f} "
      f"c2_smooth={float(d['c2_smooth'][0]):.3f}")


def F_kernel(z):
    """F(z)=sqrt(pi) z e^{z/2} I_1(z/2); series for small z."""
    z = np.asarray(z, dtype=complex)
    out = np.empty_like(z)
    small = np.abs(z) < 1e-6
    out[small] = math.sqrt(math.pi) * z[small]**2 / 4.0
    zz = z[~small]
    out[~small] = math.sqrt(math.pi) * zz * np.exp(zz / 2) * iv(1, zz / 2)
    return out


# ---- kernel checks: integral form, endpoint expansions, exact coeff
rng = np.random.default_rng(1)
for z in [0.3j, 1.037j, -0.001 + 2.5j, 5j, 15j, -0.2 + 0.7j]:
    tt = np.linspace(0, 1, 200001)
    integ = np.trapz(np.sqrt(tt * (1 - tt)) * np.exp(z * tt), tt)
    f_int = 2 / math.sqrt(math.pi) * z**2 * integ
    f_bessel = F_kernel(np.array([z]))[0]
    print(f"F({z}): integral={f_int:.10f} bessel={f_bessel:.10f} "
          f"diff={abs(f_int-f_bessel):.2e}")
    assert abs(f_int - f_bessel) < 2e-6


def F_endpoint(z, order=4):
    """Allocation + local endpoint asymptotic series for F(z)."""
    coeffs = [1.0, -0.75, -15 / 32, -105 / 128, -10395 / 16384]
    # alloc: sum c_j (-z)^{1/2-j}; local: e^z sum c_j z^{1/2-j}
    alloc = sum(coeffs[j] * (-z) ** (0.5 - j) for j in range(order))
    local = np.exp(z) * sum(coeffs[j] * z ** (0.5 - j)
                             for j in range(order))
    return alloc, local


print("\nF(z) vs endpoint series (alloc+local, 4 terms each):")
for z in [0.5j, 1j, 2j, 5j, 10j, 20j, 50j]:
    alloc, local = F_endpoint(z)
    f = F_kernel(np.array([z]))[0]
    print(f"  z={z}: |F|={abs(f):.4f} |F-(alloc+local)|="
          f"{abs(f-alloc-local):.3e} rel={abs(f-alloc-local)/abs(f):.3e}")

# exact coefficient B_{1/2,1/2}(n,lam) via convolution with exact
# coeff of (1-w)^{1/2}; compare n^{-1/2}F(z) normalized kernel.
def coeff_half(N):
    # [w^N](1-w)^{1/2} = Gamma(N-1/2)/(Gamma(-1/2)Gamma(N+1)), N>=1
    N = np.asarray(N, dtype=float)
    out = np.ones_like(N)
    m = N >= 1
    out[m] = -np.exp(gammaln(N[m] - 0.5) - gammaln(N[m] + 1)) \
        / (2 * math.sqrt(math.pi))
    return out


print("\nexact kernel K(n,lam) vs n^{-1/2}F(n lam), lam=i*0.001037:")
lam_test = 1.037e-3j
for n in [500, 1000, 2000, 5000, 10000, 20000]:
    m = np.arange(0, n + 1)
    # coeff_m[(1-e^{lam}w)^{1/2}] = e^{lam m} coeff_m[(1-w)^{1/2}]
    # with coeff_0=1
    c_m = np.empty(n + 1, dtype=complex)
    c_m[0] = 1.0
    c_m[1:] = coeff_half(m[1:])
    c_m = c_m * np.exp(lam_test * m)
    c_nm = np.empty(n + 1)
    c_nm[0] = 1.0
    # coeff_{n-m}: index j=n-m
    j = n - m
    c_nm[1:] = coeff_half(j[1:])  # j>=1 for m<n; m=n term j=0 handled
    c_nm[0] = coeff_half(np.array([n]))[0]
    B = np.sum(c_m * c_nm)
    K_exact = B / (n**-1.5 / gamma(-0.5))
    K_unif = n**-0.5 * F_kernel(np.array([n * lam_test]))[0]
    print(f"  n={n:6d} z={n*lam_test:.3f} K_exact={K_exact:.8f} "
          f"K_unif={K_unif:.8f} diff={abs(K_exact-K_unif):.3e} "
          f"rel={abs(K_exact-K_unif)/abs(K_exact):.3e}")

# ---- Delta correction for small peaks
def delta_peaks(grid, Ak, lam, g_included_mask):
    """Sum over peaks (pairs via 2Re) of Delta_k(n) on grid."""
    out = np.zeros(len(grid))
    # chunk peaks; grid x chunk complex matrices
    for s in range(0, len(Ak), 2000):
        idx = np.arange(s, min(s + 2000, len(Ak)))
        A = Ak[idx][None, :]
        L = lam[idx][None, :]
        n = grid[:, None]
        z = n * L
        term = (A * s1 / np.sqrt(n) * F_kernel(z)
                - A * s1 * np.sqrt(-L)
                + 0.75 * s1 * A / (np.sqrt(-L) * n)   # -alloc1_dom/n
                - A * np.exp(z) * s1 * np.sqrt(L)
                + A * np.exp(z) * 3 * s1 / (4 * np.sqrt(L) * n))
        # - Ak e^z f_dom/n, f_dom=-3s1/(4 sqrt lam): +3s1 Ak e^z/(4 sqrt lam n)
        ginc = g_included_mask[idx][None, :]
        term = term + np.where(
            ginc,
            A * np.exp(z) * 15 * s1 / (32 * L**1.5 * n**2), 0.0)
        # - Ak e^z g_dom/n^2, g_dom=-15s1/(32 lam^{3/2})
        out += np.sum(2 * np.real(term), axis=1)
    return out


def alloc2_dom_pair(Ak, lam):
    return 2 * np.real(-(15 / 32) * s1 * Ak / (-lam) ** 1.5)


sets = {}
# S peaks
for name, kk, lam, Ak in [
        ("S", d["k_sel"], d["lam_star"], d["Ak_star"]),
        ("ex", d["k_ex"], d["lam_ex"], d["Ak_ex"]),
        ("ultra", d["k_ultra"], d["lam_u"], d["Ak_u"])]:
    sets[name] = (kk, lam, Ak)
    alam = np.abs(lam)
    for thr in [0.005, 0.001, 0.0005, 0.0002]:
        m = alam <= thr
        print(f"{name}: |lam|<={thr:g}: {m.sum()} peaks, "
              f"sum delta_c2_dom(pair)={alloc2_dom_pair(Ak[m], lam[m]).sum():.4f}")

WINDOWS = [(500, 5000), (1000, 2000), (1000, 20000), (3000, 20000),
           (5000, 10000), (10000, 20000), (14000, 20000)]


def fit_c2(p, lo, hi, c1fix=C1):
    m = (GRID >= lo) & (GRID <= hi)
    gg = GRID[m]
    y = rel_all[gg.astype(int)] - c1fix / gg - p[m]
    c2 = np.sum(y / gg**2) / np.sum(1 / gg**4)
    resid = y - c2 / gg**2
    return c2, float(np.sqrt(np.mean(resid**2)))


def report(label, p):
    print(f"\n{label}")
    for lo, hi in WINDOWS:
        c2, rms = fit_c2(p, lo, hi)
        print(f"  {lo:5d}..{hi:5d}: c2(c1 abel)={c2:8.2f} rms={rms:.3e}")
    # fixed c2 = pred(0.005) residuals
    for c2fix in [float(d["c2_pred_0005"][0]),
                  float(d["c2_pred_00005"][0])]:
        cells = []
        for lo, hi in [(1000, 20000), (3000, 20000), (10000, 20000)]:
            m = (GRID >= lo) & (GRID <= hi)
            gg = GRID[m]
            resid = (rel_all[gg.astype(int)] - C1 / gg - p[m]
                     - c2fix / gg**2)
            cells.append(f"{lo}.. rms={np.sqrt(np.mean(resid**2)):.3e}")
        print(f"  fixed c2={c2fix:.2f}: " + " ".join(cells))


report("BASELINE extra7 final (g thr=0.0005), no Delta", p_final)

for lam_lo, lam_hi, use_ultra in [
        (0.0, 0.005, False), (0.0, 0.005, True),
        (0.0002, 0.005, False), (0.0005, 0.005, False),
        (0.0, 0.001, False), (0.0, 0.002, False)]:
    Delta = np.zeros(len(GRID))
    npeaks = 0
    alloc2_sum = 0.0
    for name in (["S", "ex", "ultra"] if use_ultra else ["S", "ex"]):
        kk, lam, Ak = sets[name]
        alam = np.abs(lam)
        m = (alam > lam_lo) & (alam <= lam_hi)
        if m.sum() == 0:
            continue
        ginc = alam[m] > 0.0005 if name != "ultra" else np.zeros(
            m.sum(), bool)
        Delta += delta_peaks(GRID, Ak[m], lam[m], ginc)
        npeaks += int(m.sum())
        alloc2_sum += alloc2_dom_pair(Ak[m], lam[m]).sum()
    print(f"\nDelta set {lam_lo}<|lam|<={lam_hi} ultra={use_ultra}: "
          f"{npeaks} peaks, sum delta_c2_dom={alloc2_sum:.4f}, "
          f"Delta*n^2 at n=1000,5000,20000: "
          f"{Delta[20]*1000**2:.2f}, {Delta[180]*5000**2:.2f}, "
          f"{Delta[-1]*20000**2:.2f}")
    report(f"BASELINE + Delta ({lam_lo}<|lam|<={lam_hi}, "
           f"ultra={use_ultra})", p_final + Delta)

# per-peak Delta for dominant small peaks: effective weight
# W_eff(n) = Delta_k(n) * n^2 / alloc2_dom_pair  (should ->1)
print("\nper-peak effective alloc2 weight W_eff=Delta_k*n^2/delta_c2_dom:")
for kk_target in [665, 1330, 15601, 31867, 79335, 190537]:
    kk, lam, Ak = sets["S"]
    i = np.where(kk == kk_target)[0]
    if len(i) == 0:
        continue
    i = i[0]
    ginc = np.array([abs(lam[i]) > 0.0005])
    Dk = delta_peaks(GRID, Ak[i:i+1], lam[i:i+1], ginc)
    a2 = alloc2_dom_pair(Ak[i:i+1], lam[i:i+1])[0]
    vals = []
    for nn in [500, 1000, 2000, 5000, 10000, 20000]:
        j = int((nn - 500) // 25)
        vals.append(f"n={nn}: W={Dk[j]*nn**2/a2:.3f} "
                    f"(z={nn*lam[i]:.2f})")
    print(f"  k={kk_target}: |lam|={abs(lam[i]):.3e} "
          f"delta_c2_dom={a2:.4f} alloc2_full={d['alloc2_S'][i]:.4f} "
          + " ".join(vals))
print("\nDONE")

# ================================================================
# Full uniform model: bg excluding small peaks + kernel sum
# ================================================================
print("\n\n=== FULL UNIFORM MODEL ===")
d1v, d2v = float(d["d1"][0]), float(d["d2"][0])
Bv, B2v = float(d["Bcoef"][0]), float(d["B2coef"][0])
A1_ABEL = float(d["A1_ABEL"][0])
A2_smooth = float(d["A2_smooth"][0])

# Li_s(e^{-mu}) series (extra7 li_vec formula), mu=-lam small
_ZETA_CACHE = {}
def li_small(s, mu):
    if s not in _ZETA_CACHE:
        _ZETA_CACHE[s] = ([float(sp_zeta(s - j)) for j in range(15)],
                          float(gamma(1 - s)))
    coeff, gam = _ZETA_CACHE[s]
    mu = np.asarray(mu, dtype=complex)
    total = gam * mu ** (s - 1)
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


# kernel K_{alpha,beta}(n,lam), normalized by n^{-3/2}/Gamma(-1/2)
RATIO = {0.5: 1.0, 1.5: -1.5, 2.5: 3.75}  # Gamma(-1/2)/Gamma(-alpha)
def shifted_ratio(grid, r, alpha):
    N = grid - r
    return grid**1.5 * RATIO[alpha] * np.exp(
        gammaln(N - alpha) - gammaln(N + 1))


def F_both_half(j, l, z):
    """F_{j/2,l/2}(z), j,l odd, j+l<=6. K=n^{1/2-(j+l)/2} F."""
    a = z / 2
    ez2 = np.exp(z / 2)
    if (j, l) == (1, 1):
        return math.sqrt(math.pi) * z * ez2 * iv(1, a)
    if (j, l) == (3, 3):
        with np.errstate(divide="ignore", invalid="ignore"):
            Iint = ez2 / 16 * 3 * math.pi * iv(2, a) / a**2
        return (-2 / math.sqrt(math.pi)) * z**4 * Iint
    I0, I1 = iv(0, a), iv(1, a)
    # moments M_m = int_{-1}^1 x^m sqrt(1-x^2) e^{a x} dx
    with np.errstate(divide="ignore", invalid="ignore"):
        M0 = math.pi * I1 / a
        M1 = math.pi * (I0 / a - 2 * I1 / a**2)
        M2 = math.pi * (I1 / a - 3 * I0 / a**2 + 6 * I1 / a**3)
    if (j, l) == (3, 1):
        Iint = ez2 / 8 * (M0 + M1)
        return (2 / math.sqrt(math.pi)) * z**3 * Iint
    if (j, l) == (1, 3):
        Iint = ez2 / 8 * (M0 - M1)
        return (-2 / math.sqrt(math.pi)) * z**3 * Iint
    if (j, l) == (5, 1):
        Iint = ez2 / 16 * (M0 + 2 * M1 + M2)
        return (2 / math.sqrt(math.pi)) * z**4 * Iint
    if (j, l) == (1, 5):
        Iint = ez2 / 16 * (M0 - 2 * M1 + M2)
        return (2 / math.sqrt(math.pi)) * z**4 * Iint
    raise ValueError((j, l))


# validate both-half kernels vs integral + endpoint leading terms
print("both-half kernel validation (z=30j, F vs alloc+local leading):")
for (j, l) in [(1, 1), (3, 1), (1, 3), (5, 1), (1, 5), (3, 3)]:
    alpha, beta = j / 2, l / 2
    z = 30j
    tt = np.linspace(0, 1, 400001)
    Iint = np.trapz(tt**alpha * (1 - tt)**beta * np.exp(z * tt), tt)
    # C_{alpha,beta} from derivation
    S_exp = alpha + beta + 1
    Ccoef = gamma(-0.5) / (gamma(-alpha) * gamma(alpha + 1)
                           * (-1)**S_exp)
    F_int = Ccoef * z**S_exp * Iint
    F_b = F_both_half(j, l, np.array([z]))[0]
    alloc_lead = RATIO[alpha] * (-z)**beta
    local_lead = RATIO[beta] * np.exp(z) * z**alpha
    print(f"  j={j} l={l}: F={F_b:.6f} F_int={F_int:.6f} "
          f"diff={abs(F_b-F_int):.2e} "
          f"|F-(alloc+local lead)|/|F|="
          f"{abs(F_b-alloc_lead-local_lead)/abs(F_b):.3f}")


def kernel_K(j, l, grid, lam_chunk):
    """K_{j/2,l/2} matrix grid x chunk."""
    alpha, beta = j / 2, l / 2
    n = grid[:, None]
    L = lam_chunk[None, :]
    if j % 2 == 1 and l % 2 == 1:
        z = n * L
        return n**(0.5 - alpha - beta) * F_both_half(j, l, z)
    if j % 2 == 0 and l % 2 == 1:
        # alpha integer, beta half: local exact
        out = np.zeros((len(grid), len(lam_chunk)), dtype=complex)
        for r in range(int(alpha) + 1):
            out += (math.comb(int(alpha), r) * (-1)**r
                    * shifted_ratio(grid, r, beta)[:, None]
                    * np.exp(L * (n - r)))
        return out
    if j % 2 == 1 and l % 2 == 0:
        # alpha half, beta integer: allocation exact
        out = np.zeros((len(grid), len(lam_chunk)), dtype=complex)
        for r in range(int(beta) + 1):
            out += (math.comb(int(beta), r)
                    * shifted_ratio(grid, r, alpha)[:, None]
                    * (-np.exp(L))**r)
        return out
    return np.zeros((len(grid), len(lam_chunk)), dtype=complex)


UG = GRID[::2]  # step 50 grid for uniform sum
def uniform_model(thr_small, jmax_sum=5, use_ultra=True):
    # collect small peaks from S/ex/ultra; nonsmall Pi from baseline
    small = []   # (Ak, lam, fk, hk)
    pi_small_base = np.zeros(len(UG))
    alloc2_nonsmall = 0.0
    # S
    for name, kk, lam, Ak, fk, hk, D, f_, g_, alloc2 in [
            ("S", d["k_sel"], d["lam_star"], d["Ak_star"],
             d["fk_star"], d["hk_star"], d["D_star"],
             d["f_S_direct"], d["g_S_smooth"], d["alloc2_S"]),
            ("ex", d["k_ex"], d["lam_ex"], d["Ak_ex"],
             d["fk_ex"], d["hk_ex"], d["D_ex"],
             d["f_ex_tab"], d["g_ex_smooth"], d["alloc2_ex"])]:
        alam = np.abs(lam)
        m = alam <= thr_small
        small.append((Ak[m], lam[m], fk[m], hk[m]))
        pi_small_base += pi_component(
            UG, Ak[m], lam[m], D[m], f_=f_[m], g_=g_[m],
            g_mask=alam[m] > 0.0005)
        alloc2_nonsmall += alloc2[alam > thr_small].sum()
    if use_ultra:
        lam, Ak = d["lam_u"], d["Ak_u"]
        m = np.abs(lam) <= thr_small
        small.append((Ak[m], lam[m], d["fk_u"][m], d["hk_u"][m]))
        pi_small_base += pi_component(
            UG, Ak[m], lam[m], d["D_u"][m], f_=d["f_u_tab"][m])
    Ak_s = np.concatenate([s_[0] for s_ in small])
    lam_s = np.concatenate([s_[1] for s_ in small])
    fk_s = np.concatenate([s_[2] for s_ in small])
    hk_s = np.concatenate([s_[3] for s_ in small])
    # S0 = sum 2Re P_k(1); alloc1_A1 = sum -2Re P_k'(1)
    mu = -lam_s
    P1 = C_BR * Ak_s * (li_small(1.5, mu) + fk_s * li_small(2.5, mu)
                        + hk_s * li_small(3.5, mu))
    Pp1 = C_BR * Ak_s * (li_small(0.5, mu) + fk_s * li_small(1.5, mu)
                         + hk_s * li_small(2.5, mu))
    S0 = np.sum(2 * np.real(P1))
    alloc1_A1 = np.sum(-2 * np.real(Pp1))
    A1b = A1_ABEL - alloc1_A1
    A2b = A2_smooth + alloc2_nonsmall
    c1_bg = d1v - 1.5 * A1b - math.pi * C_BR**2
    # c2_bg via extra7 formula
    coeff3 = 0.25 - 2 * d1v / 3 + A1b + 2 * math.pi * C_BR**2 / 3
    coeff5 = (13 / 96 - d1v / 2 + 4 * d2v / 15 + A2b
              + A1b * (0.25 - 2 * d1v / 3)
              + math.pi * C_BR**2 * (0.5 - 4 * d1v / 3)
              + A1b**2 / 2 + 2 * math.pi * C_BR**2 * A1b / 3
              + 2 * math.pi**2 * C_BR**4 / 15)
    c2_bg = 25 / 128 - 45 / 16 * coeff3 + 15 / 4 * coeff5
    # e_j bg
    e = [1.0, s1,
         A1b + s1**2 / 2,
         Bv + s1 * A1b + s1**3 / 6,
         A2b + s1 * Bv + A1b**2 / 2 + s1**2 * A1b / 2 + s1**4 / 24,
         B2v + s1 * A2b + A1b * Bv + s1**2 * Bv / 2
         + s1 * A1b**2 / 2 + s1**3 * A1b / 6 + s1**5 / 120]
    # p brackets b_l (p_{l/2}=Ak*b_l), l=0..5
    z12, z32, z52, z72 = (float(sp_zeta(0.5)), float(sp_zeta(1.5)),
                          float(sp_zeta(2.5)), float(sp_zeta(3.5)))
    zm12 = float(sp_zeta(-0.5))
    sqpi = math.sqrt(math.pi)
    b = [C_BR * (z32 + fk_s * z52 + hk_s * z72),
         np.full(len(Ak_s), s1, dtype=complex),
         C_BR * (-z12 - fk_s * z32 - hk_s * z52),
         C_BR * sqpi * (-0.5 + 4 * fk_s / 3),
         C_BR * (-z12 / 2 + zm12 / 2
                 + fk_s * (-z32 / 2 + z12 / 2)
                 + hk_s * (-z52 / 2 + z32 / 2)),
         C_BR * sqpi * (-13 / 48 + fk_s - 8 * hk_s / 15)]
    # uniform small-peak sum
    unif = np.zeros(len(UG))
    for j in range(6):
        for l in range(6):
            if j + l == 0 or j + l > jmax_sum:
                continue
            if j % 2 == 0 and l % 2 == 0:
                continue
            pref = e[j] * Ak_s * b[l] / s1   # per peak
            for s_ in range(0, len(Ak_s), 2000):
                idx = np.arange(s_, min(s_ + 2000, len(Ak_s)))
                K = kernel_K(j, l, UG, lam_s[idx])
                unif += np.sum(2 * np.real(K * pref[idx][None, :]),
                               axis=1)
    unif *= math.exp(-S0)
    pi_nonsmall = p_final[::2] - pi_small_base
    model = (math.exp(-S0) * (1 + c1_bg / UG + c2_bg / UG**2)
             + pi_nonsmall + unif)
    # rel_all = R_n/C_tau - 1 ; model above is R_n/C_tau approx
    resid = rel_all[UG.astype(int)] - (model - 1)
    print(f"\nthr_small={thr_small:g} j+l<={jmax_sum} ultra={use_ultra}: "
          f"{len(Ak_s)} small peaks, S0={S0:.6f}, "
          f"alloc1_A1={alloc1_A1:.6f}, A1b={A1b:.6f}, A2b={A2b:.6f}")
    print(f"  c1_bg={c1_bg:.6f} c2_bg={c2_bg:.3f} "
          f"exp(-S0)={math.exp(-S0):.8f}")
    for lo, hi in WINDOWS:
        m = (UG >= lo) & (UG <= hi)
        gg = UG[m]
        r = resid[m]
        # fitted extra c2 (residual drift diagnostic)
        dc2 = np.sum(r / gg**2) / np.sum(1 / gg**4)
        print(f"  {lo:5d}..{hi:5d}: resid rms="
              f"{np.sqrt(np.mean(r**2)):.3e} mean={np.mean(r):.3e} "
              f"fitted extra c2={dc2:.2f}")
    for lo, hi in [(1000, 20000), (3000, 20000), (10000, 20000)]:
        m = (UG >= lo) & (UG <= hi)
        gg = UG[m]
        X = np.vstack([1 / gg**2, 1 / gg**3]).T
        coef, *_ = np.linalg.lstsq(X, resid[m], rcond=None)
        rr = resid[m] - X @ coef
        print(f"  resid fit dc2/n^2+dc3/n^3 {lo}..{hi}: "
              f"dc2={coef[0]:.2f} dc3={coef[1]:.0f} "
              f"rms={np.sqrt(np.mean(rr**2)):.3e}")
    return model, resid


# kernel_K vs exact convolution coefficient, n=300
print("\nkernel_K vs exact [w^n](1-w)^{j/2}(1-e^{lam}w)^{l/2} "
      "normalized, n=300, lam=0.001037j:")
def coeff_alpha(alpha, N):
    c = np.empty(N + 1)
    c[0] = 1.0
    for i in range(N):
        c[i + 1] = c[i] * (i - alpha) / (i + 1)
    return c
for j in range(6):
    for l in range(6):
        if j + l == 0 or j + l > 5 or (j % 2 == 0 and l % 2 == 0):
            continue
        nn, lam_t = 300, 0.001037j
        ca = coeff_alpha(j / 2, nn)
        cb = coeff_alpha(l / 2, nn) * np.exp(lam_t * np.arange(nn + 1))
        Bex = np.sum(cb * ca[::-1])
        Kex = Bex / (nn**-1.5 / gamma(-0.5))
        Kun = kernel_K(j, l, np.array([float(nn)]),
                       np.array([lam_t]))[0, 0]
        print(f"  j={j} l={l}: K_exact={Kex:.8f} K_kernel={Kun:.8f} "
              f"diff={abs(Kex-Kun):.3e}")
for thr_s in [0.005, 0.001]:
    uniform_model(thr_s, jmax_sum=5)
uniform_model(0.005, jmax_sum=4)
print("\nUNIFORM DONE")
