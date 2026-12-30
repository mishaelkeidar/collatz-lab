#!/usr/bin/env python3
"""
Track B (29 Dec 2026, 20:00): K-step analogue of the four-family theorem and
closing the lead loophole, for linear bit-metric potentials

    phi(x) = alpha*log2(x) + w . F(x),
    F = (L, s, tr, R1, R0, trail, lead),   alpha > 0, w in R^7 arbitrary.

Main output: exact rational Farkas certificates (parametric families, t -> oo)
proving, for K = 1, 5, 10,

    limsup_{odd x -> oo} [phi(T^K x) - phi(x)] >= alpha * m_K,
    m_1 = c,  m_5 = 5c - 2,  m_10 = 10c - 5,   c = log2(3/2),

with no properness assumption and lead included; and, under the properness
rate phi(x) >= (alpha/2)*log2(x) - C,

    limsup >= alpha * m'_K,   m'_5 = 5c - 1,  m'_10 = 10c - 5/2.

The script verifies, in exact rational arithmetic where applicable:
  1. the bounded ("sparse + r") families: exponent pattern, r_K, Delta F
     eventually constant, Delta log2 -> K*c;
  2. the growing families: Delta F = t*v + O(1) with the claimed v, and
     Delta log2 = ell*t + O(1) with the claimed ell (ell = -2 only for the
     collapse family, else 0);
  3. the periodic families' v via exact binary-block (density/transition)
     computation from A = int(P)*2^|S|/(2^|P|-1) and frac(3^K * A);
  4. the five Farkas certificates: exact cancellation and margins;
  5. properness profiles mu = lim F(x)/L(x) for the profile families;
  6. computational evidence only: family-library LP margins for K = 1..12
     (pattern frac(Kc), resp. Kc - floor(Kc)/2 with properness alpha/2),
     and finite-pool LP margins for T and for the 3n-1 sanity map S.

Deterministic (seed 20261229). Writes data/trackB_2026-12-29_2000_results.json.
proof_notes.md is not touched.
"""
import json
import math
import os
import random
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

SEED = 20261229
C = math.log2(1.5)
HERE = os.path.dirname(os.path.abspath(__file__))
FEAT = ["L", "s", "tr", "R1", "R0", "trail", "lead"]
results = {}


# ------------------------------------------------------------------ basics
def v2(n):
    return (n & -n).bit_length() - 1


def T(x, sgn=+1):
    y = 3 * x + sgn
    return y >> v2(y)


def TK(x, K, sgn=+1):
    for _ in range(K):
        x = T(x, sgn)
    return x


def exps(x, K, sgn=+1):
    a = []
    for _ in range(K):
        y = 3 * x + sgn
        aa = v2(y)
        a.append(aa)
        x = y >> aa
    return a, x


def metrics(x):
    b = bin(x)[2:]
    L = len(b)
    s = b.count("1")
    tr = sum(1 for i in range(L - 1) if b[i] != b[i + 1])
    R1 = R0 = 0
    i = 0
    while i < L:
        j = i
        while j < L and b[j] == b[i]:
            j += 1
        if b[i] == "1":
            R1 = max(R1, j - i)
        else:
            R0 = max(R0, j - i)
        i = j
    trail = v2(x + 1)
    lead = 0
    while lead < L and b[lead] == "1":
        lead += 1
    return np.array([L, s, tr, R1, R0, trail, lead], dtype=float)


def log2int(n):
    bl = n.bit_length()
    sh = max(0, bl - 80)
    return sh + math.log2(n >> sh)


def delta(x, K, sgn=+1):
    y = TK(x, K, sgn)
    return log2int(y) - log2int(x), metrics(y) - metrics(x)


# ------------------------------------------------------- bounded families
# x_t = 2^t + r.  For t > A_K the first K exponents equal those of r and
# T^K x_t = 3^K * 2^(t-A_K) + r_K, r_K = T^K r (sparse lemma in the report).
BOUNDED = {  # K -> list of (r, claimed Delta F)
    1: [(71, (0, 2, 2, -1, -1, -1, 1))],
    5: [(511, (2, 5, 6, -5, -8, -5, 3))],
    10: [(8191, (5, 6, 20, -10, -16, -10, 2)),
         (2047, (5, 6, 20, -8, -16, -10, 2))],
}

print("== bounded families x_t = 2^t + r ==")
results["bounded"] = {}
for K, lst in BOUNDED.items():
    for r, claimed in lst:
        a, rK = exps(r, K)
        assert a == [1] * K, (K, r, a)          # pure a=1 run: A_K = K, d = Kc
        for t in (60, 120, 240, 480):
            x = (1 << t) + r
            d, dF = delta(x, K)
            assert tuple(dF.astype(int)) == claimed, (K, r, t, dF)
            assert TK(x, K) == 3**K * (1 << (t - K)) + rK
        d, _ = delta((1 << 480) + r, K)
        assert abs(d - K * C) < 1e-9
        print(f" K={K} r={r} exps={a} r_K={rK} DeltaF={claimed} d->Kc={K*C:.6f}")
        results["bounded"][f"K{K}_r{r}"] = dict(rK=rK, deltaF=list(claimed))


# ------------------------------------------------------- growing families
def fam_mersenne(t):
    return (1 << t) - 1


def fam_alt11(t):
    return (2 ** (2 * t + 3) + 1) // 3          # (10)^t 11


def fam_alt01(t):
    return (2 ** (2 * t + 3) - 5) // 3          # (10)^t 01


def fam_collapse(t):
    return (2 ** (2 * t) - 1) // 3              # 101...101, T x = 1


def fam_periodic(P, S="1"):
    return lambda t: int(P * t + S, 2)


# name -> (maker, ell, v as function of K)
GROWING = {
    "mersenne": (fam_mersenne, 0, lambda K: (0, 0, 0, 0, 0, 0, -1)),
    "alt11": (fam_alt11, 0, lambda K: (0, -1, -2, 0, 2, 0, 0)),
    "alt01": (fam_alt01, 0,
              lambda K: (0, 1, -2, 2, 0, 2, 2) if K == 1 else (0, 1, -2, 2, 0, 2, 0)),
    "collapse": (fam_collapse, -2, lambda K: (-2, -1, -2, 0, 0, 0, 0)),
    "per110": (fam_periodic("110"), 0, lambda K: (0, -1, 0, 0, 0, 0, 0)),
    "per11110000": (fam_periodic("11110000"), 0, lambda K: (0, 0, 4, 0, 0, 0, 0)),
    "per11100": (fam_periodic("11100"), 0, lambda K: (0, -1, 2, 0, 0, 0, 0)),
    "per1111100000": (fam_periodic("1111100000"), 0, lambda K: (0, 0, 4, 0, 0, 0, 0)),
    "per110100": (fam_periodic("110100"), 0, lambda K: (0, 1, 0, 0, 0, 0, 0)),
}
USED_GROWING = {1: ["mersenne", "alt11", "alt01", "per110"],
                5: ["mersenne", "alt11", "alt01", "per110", "per11110000", "collapse"],
                10: ["mersenne", "alt11", "alt01", "per11100", "collapse",
                     "per1111100000", "per110100"]}

print("== growing families: DeltaF = t*v + O(1), Delta log2 = ell*t + O(1) ==")
for K, names in USED_GROWING.items():
    for name in names:
        mk, ell, vfun = GROWING[name]
        v = np.array(vfun(K), dtype=float)
        us = []
        for t in (240, 480):
            d, dF = delta(mk(t), K)
            us.append(dF - t * v)
        # O(1) part eventually constant on this range; ell from the slope
        assert np.all(us[0] == us[1]), (K, name, us)
        d240, _ = delta(mk(240), K)
        d480, _ = delta(mk(480), K)
        assert abs((d480 - d240) / 240 - ell) < 1e-9, (K, name)
        print(f" K={K} {name}: ell={ell} v={tuple(v.astype(int))} u={tuple(us[0].astype(int))}")

# exact closed forms behind alt/mersenne/collapse (spot-check the algebra)
for t in (30, 61):
    assert bin(fam_alt11(t))[2:] == "10" * t + "11"
    assert bin(fam_alt01(t))[2:] == "10" * t + "01"
    assert T(fam_alt11(t)) == 2 ** (2 * t + 2) + 1
    assert T(fam_alt01(t)) == 2 ** (2 * t + 1) - 1
    assert T(fam_collapse(t)) == 1
    for K in (1, 5, 10):
        assert TK(fam_mersenne(t), K) == 3**K * 2 ** (t - K) - 1
        assert TK(fam_alt01(t), K) == 3 ** (K - 1) * 2 ** (2 * t + 2 - K) - 1
        assert TK(fam_alt11(t), K) == 3 ** (K - 1) * 2 ** (2 * t + 4 - 2 * K) + 1


# ------------------------------------------- periodic families: exact blocks
def ones(s):
    return s.count("1")


def cyclic_trans(s):
    return sum(1 for i in range(len(s)) if s[i] != s[(i + 1) % len(s)])


print("== periodic families: exact block rates ==")
results["periodic"] = {}
for P, K in [("110", 1), ("110", 5), ("11110000", 5), ("11100", 10),
             ("1111100000", 10), ("110100", 10)]:
    p = len(P)
    A = Fraction(int(P, 2) * 2, 2**p - 1)       # x_t = A*2^(p t) + B, S = "1"
    th = (3**K) * A
    frac = th - (th.numerator // th.denominator)
    m = frac * (2**p - 1)
    assert m.denominator == 1
    block = format(int(m), f"0{p}b")
    v_s = ones(block) - ones(P)
    v_tr = cyclic_trans(block) - cyclic_trans(P)
    name = "per" + P
    claimed_v = GROWING[name][2](K)
    assert (v_s, v_tr) == (claimed_v[1], claimed_v[2]), (P, K, v_s, v_tr)
    print(f" P={P} K={K} A={A} frac(3^K A) block={block} "
          f"ones {ones(P)}->{ones(block)} trans {cyclic_trans(P)}->{cyclic_trans(block)}")
    results["periodic"][f"{P}_K{K}"] = dict(A=str(A), block=block,
                                            v_s=v_s, v_tr=v_tr)


# ------------------------------------------------------- properness profiles
PROFILES = {  # name -> (maker, mu = lim F/L as Fractions)
    "alt": (lambda t: int("10" * t + "1", 2),
            (1, Fraction(1, 2), 1, 0, 0, 0, 0)),
    "dense_top": (lambda t: (1 << (2 * t)) - (1 << t) + 1,
                  (1, Fraction(1, 2), 0, Fraction(1, 2), Fraction(1, 2), 0, Fraction(1, 2))),
    "block111000": (lambda t: int("111000" * t + "1", 2),
                    (1, Fraction(1, 2), Fraction(1, 3), 0, 0, 0, 0)),
}
print("== properness profiles mu = lim F(x)/L(x) ==")
for name, (mk, mu) in PROFILES.items():
    F = metrics(mk(600))
    approx = F / F[0]
    assert np.max(np.abs(approx - np.array([float(z) for z in mu]))) < 0.01
    print(f" {name}: mu={tuple(str(z) for z in mu)}")


# ------------------------------------------------------- Farkas certificates
# Each certificate: one bounded family (lambda = 1, d = K*c, DeltaF),
# growing families with coefficients mu_j >= 0, and optionally profiles
# with coefficients nu >= 0 (properness rate alpha/2).
# No properness:  DeltaF + sum mu_j v_j = 0,
#                 margin = K*c + sum mu_j ell_j.
# Properness:     DeltaF + sum mu_j v_j = sum nu_p mu_p,
#                 margin = K*c + sum mu_j ell_j - (1/2) sum nu_p.
CERTS = [
    dict(K=1, r=71, proper=False,
         mu={"mersenne": 2, "per110": 2, "alt01": Fraction(1, 2), "alt11": Fraction(1, 2)},
         nu={}, margin_sub=Fraction(0)),
    dict(K=5, r=511, proper=False,
         mu={"alt11": 4, "mersenne": 3, "alt01": Fraction(5, 2), "per110": Fraction(5, 2),
             "per11110000": Fraction(9, 4), "collapse": 1},
         nu={}, margin_sub=Fraction(2)),
    dict(K=5, r=511, proper=True,
         mu={"alt11": 4, "mersenne": 3, "alt01": Fraction(5, 2), "per110": Fraction(5, 2),
             "per11110000": Fraction(9, 4)},
         nu={"alt": 2}, margin_sub=Fraction(1)),
    dict(K=10, r=8191, proper=False,
         mu={"alt11": 8, "alt01": 5, "mersenne": 2, "per11100": Fraction(1, 2),
             "per1111100000": Fraction(5, 2), "collapse": Fraction(5, 2)},
         nu={}, margin_sub=Fraction(5)),
    dict(K=10, r=2047, proper=True,
         mu={"alt11": 9, "alt01": 5, "per1111100000": Fraction(25, 12),
             "per110100": Fraction(1, 2)},
         nu={"dense_top": 4, "block111000": 1}, margin_sub=Fraction(5, 2)),
]

print("== Farkas certificates (exact rational arithmetic) ==")
results["certificates"] = []
for cert in CERTS:
    K, r = cert["K"], cert["r"]
    dF = dict(BOUNDED[K])[r]
    total = [Fraction(z) for z in dF]
    ell_cost = Fraction(0)
    for name, coef in cert["mu"].items():
        coef = Fraction(coef)
        _, ell, vfun = GROWING[name]
        v = vfun(K)
        total = [total[i] + coef * v[i] for i in range(7)]
        ell_cost += coef * ell
    rhs = [Fraction(0)] * 7
    for name, coef in cert["nu"].items():
        coef = Fraction(coef)
        mu = PROFILES[name][1]
        rhs = [rhs[i] + coef * mu[i] for i in range(7)]
    assert total == rhs, (cert, total, rhs)
    margin_sub = -ell_cost + Fraction(1, 2) * sum(Fraction(z) for z in cert["nu"].values())
    assert margin_sub == cert["margin_sub"], (cert, margin_sub)
    margin = K * C - float(margin_sub)
    print(f" K={K} proper={cert['proper']} r={r} cancellation exact; "
          f"margin = {K}c - {margin_sub} = {margin:.6f}")
    results["certificates"].append(
        dict(K=K, r=r, proper=cert["proper"], margin_sub=str(margin_sub),
             margin=margin))


# --------------------------------- computational evidence: family-library LP
def fam_data(K, mk, sgn=+1):
    vals = []
    for t in (160, 320):
        vals.append(delta(mk(t), K, sgn))
    (d1, f1), (d2, f2) = vals
    v = (f2 - f1) / 160
    ell = (d2 - d1) / 160
    vr = np.round(v * 12) / 12
    er = round(ell * 12) / 12
    if np.max(np.abs(v - vr)) > 0.02 or abs(ell - er) > 0.02:
        return None
    if np.all(vr == 0) and er == 0:
        return ("B", d2, tuple(np.round(f2).astype(int)))
    return ("G", er, tuple(vr))


def library(K):
    B, G = {}, {}

    def add(mk):
        r = fam_data(K, mk)
        if r is None:
            return
        if r[0] == "B":
            B.setdefault((round(r[1], 9), r[2]), r[1:])
        else:
            G.setdefault((r[1], r[2]), r[1:])

    for r in range(1, 1000, 2):
        add(lambda t, r=r: (1 << t) + r)
    for m in range(2, 18):
        add(lambda t, m=m: (1 << t) + (1 << m) - 1)
    add(fam_mersenne)
    add(lambda t: (1 << (2 * t)) - (1 << t) + 1)
    add(fam_alt11)
    add(fam_alt01)
    for y in range(1, 64, 2):
        if y % 3 == 0:
            continue  # T-image is never divisible by 3: no predecessor

        def mk(t, y=y):
            a = t
            while (pow(2, a, 3) * y - 1) % 3 != 0:
                a += 1
            return ((1 << a) * y - 1) // 3
        add(mk)
    for P in ["10", "110", "100", "111000", "1100", "11100", "10100",
              "11110000", "11010", "10010", "11101000", "110100", "1110000",
              "110000", "1111100000", "101", "1001", "11001", "111001", "10001"]:
        for suf in ["1", "11", "101"]:
            add(lambda t, P=P, suf=suf: int(P * t + suf, 2))
    add(lambda t: (((1 << t) - 1) << t) | 1)
    add(lambda t: (1 << (2 * t)) + ((1 << t) - 1))
    return list(B.values()), list(G.values())


PROFILE_LIST = [np.array([float(z) for z in mu]) for _, mu in PROFILES.values()] + \
               [np.array([1, 0, 0, 0, 1, 0, 0], dtype=float),
                np.array([1, 1, 0, 1, 0, 1, 1], dtype=float)]


def family_lp_margin(K, proper):
    B, G = library(K)
    rows, rhs = [], []
    for d, f in B:
        rows.append(list(f) + [-1])
        rhs.append(-d)
    for ell, v in G:
        rows.append(list(v) + [0])
        rhs.append(-ell)
    if proper:
        for mu in PROFILE_LIST:
            rows.append([-z for z in mu] + [0])
            rhs.append(0.5)
    c = np.zeros(8)
    c[-1] = 1
    res = linprog(c, A_ub=np.array(rows, dtype=float), b_ub=np.array(rhs),
                  bounds=[(None, None)] * 8, method="highs")
    assert res.success, res.message
    return float(res.x[-1]), np.round(res.x[:7], 4)


print("== family-library LP margins, K=1..12 (computational evidence) ==")
results["family_lp"] = {}
for K in range(1, 13):
    m0, w0 = family_lp_margin(K, proper=False)
    m1, w1 = family_lp_margin(K, proper=True)
    print(f" K={K}: no-proper {m0:.6f} (frac(Kc)={K*C-math.floor(K*C):.6f}, w_L={w0[0]})"
          f"  proper {m1:.6f} (Kc-floor(Kc)/2={K*C-math.floor(K*C)/2:.6f}, w_L={w1[0]})")
    results["family_lp"][str(K)] = dict(no_proper=m0, proper=m1)


# ------------------------------------- computational evidence: finite pool LP
rng = random.Random(SEED)
pool = set(range(3, 50000, 2))
for t in range(4, 220):
    pool.add((1 << t) - 1)
    pool.add((1 << t) + 3)
    pool.add(fam_alt11(t))
    pool.add(fam_alt01(t))
    pool.add(fam_collapse(t))
    pool.add(int("110" * t + "1", 2))
for _ in range(3000):
    L = rng.randint(10, 256)
    x = (1 << (L - 1)) | 1
    dens = rng.choice([0.1, 0.5, 0.9])
    for i in range(1, L - 1):
        if rng.random() < dens:
            x |= 1 << i
    pool.add(x)
pool = sorted(p for p in pool if p > 1)


def pool_lp(K, sgn):
    rows, rhs = [], []
    for x in pool:
        d, dF = delta(x, K, sgn)
        rows.append(list(dF) + [-1])
        rhs.append(-d)
    c = np.zeros(8)
    c[-1] = 1
    res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs),
                  bounds=[(None, None)] * 8, method="highs")
    assert res.success, res.message
    return float(res.x[-1]), res.x[:7]


print(f"== finite-pool LP (pool {len(pool)} points; computational evidence) ==")
results["pool_lp"] = {}
for sgn, label in [(+1, "T (3n+1)"), (-1, "S (3n-1 sanity)")]:
    for K in (1, 5, 10):
        margin, w = pool_lp(K, sgn)
        print(f" {label} K={K}: pool margin {margin:+.6f} "
              f"w={dict(zip(FEAT, np.round(w, 4)))}")
        results["pool_lp"][f"{label}_K{K}"] = dict(margin=margin,
                                                   w=[float(z) for z in w])

# 3n-1 sanity: exact cycle, and periodic-family v is sign-insensitive
assert T(5, -1) == 7 and T(7, -1) == 5
print(" S cycle check: S(5)=7, S(7)=5 (exact)")
for P, K in [("110", 1), ("110", 5), ("11110000", 5), ("11100", 10)]:
    mk = fam_periodic(P)
    vals = [delta(mk(t), K, -1) for t in (240, 480)]
    v = (vals[1][1] - vals[0][1]) / 240
    claimed = np.array(GROWING["per" + P][2](K), dtype=float)
    assert np.all(v == claimed), (P, K, v, claimed)
    print(f" S periodic P={P} K={K}: v identical to T case {tuple(claimed.astype(int))}")

with open(os.path.join(HERE, "..", "..", "data", "trackB_2026-12-29_2000_results.json"), "w") as fh:
    json.dump(results, fh, indent=1)
print("ALL CHECKS PASSED")
