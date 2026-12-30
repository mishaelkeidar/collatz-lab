#!/usr/bin/env python3
"""
Track C (29 Dec 2026, late afternoon): common-law search via CEGIS over
bit-metric laws for the accelerated Collatz map T(x) = (3x+1)/2^a,
a = v2(3x+1), x odd.  Sanity map: S(x) = (3x-1)/2^{v2(3x-1)}.

Propose-break-improve loop:
  propose phi(x) = log2(x) + w . F(x)  (F = bit metrics)
  break   adversarial pools: odd ranges, random bit patterns of several
          densities/block structures, Mersenne-like and periodic-pattern
          families, constructed predecessors, low/high-bit constructions
  improve add worst counterexamples as LP constraints, enlarge feature set

Also: exact bit laws, metric-change unboundedness at fixed a,
low/high independence constructions, segment (K-step) potentials,
3n-1 sanity test, and exact verification of the four parametric families
behind the linear-potential impossibility theorem proved in the report.

Deterministic (fixed seed).  Prints a summary and writes
data/trackC_bitlaw_2026-12-29_results.json (repo-root data/).
"""
import json
import math
import os
import random

import numpy as np
from scipy.optimize import linprog

SEED = 20261229
rng = random.Random(SEED)
C = math.log2(1.5)          # log2(3/2)
HERE = os.path.dirname(os.path.abspath(__file__))
results = {}


# ---------------------------------------------------------------- basics
def v2(n):
    return (n & -n).bit_length() - 1


def T(x, sgn=+1):
    y = 3 * x + sgn
    a = v2(y)
    return y >> a, a


def metrics(x):
    """Bit metrics of odd positive x."""
    b = bin(x)[2:]
    L = len(b)
    s = b.count("1")
    tr = sum(1 for i in range(L - 1) if b[i] != b[i + 1])
    max1 = max0 = 0
    i = 0
    while i < L:
        j = i
        while j < L and b[j] == b[i]:
            j += 1
        if b[i] == "1":
            max1 = max(max1, j - i)
        else:
            max0 = max(max0, j - i)
        i = j
    trail = v2(x + 1)                     # trailing ones (x odd)
    lead = 0
    while lead < L and b[lead] == "1":
        lead += 1
    return dict(L=L, s=s, tr=tr, R1=max1, R0=max0, trail=trail, lead=lead)


ALL_FEATURES = ["L", "s", "tr", "R1", "R0", "trail", "lead",
                "density", "tr_per_L", "sqrt_s", "s2_per_L", "trail_cap10"]


def feature_vec(x):
    m = metrics(x)
    L, s = m["L"], m["s"]
    vals = dict(m)
    vals.update(density=s / L, tr_per_L=m["tr"] / L, sqrt_s=math.sqrt(s),
                s2_per_L=s * s / L, trail_cap10=min(m["trail"], 10))
    return np.array([vals[f] for f in ALL_FEATURES], dtype=float)


def delta_row(x, sgn=+1, steps=1):
    """(dlog2, dF) for x -> T^steps(x) (sgn=+1) or S^steps(x) (sgn=-1)."""
    y = x
    for _ in range(steps):
        y, _ = T(y, sgn)
    return math.log2(y) - math.log2(x), feature_vec(y) - feature_vec(x)


# ------------------------------------------------- parametric families
def fam_sparse3(t):      return 2**t + 3
def fam_dense_top(t):    return 2**(2 * t) - 2**t + 1
def fam_alt11(t):        return int("10" * t + "11", 2)
def fam_alt01(t):        return int("10" * t + "01", 2)
def fam_mersenne(t):     return 2**t - 1
def fam_sparse1(t):      return 2**t + 1
def fam_block111000(t):  return int("111000" * t + "11", 2)
def fam_alt_to1(t):      return (2**(2 * t) - 1) // 3
def fam_pred_mers(t):    # t odd: predecessor of 2^t-1 with a=2
    return (4 * (2**t - 1) - 1) // 3
def fam_dense_half(t):   return 2**(2 * t) + 2**t - 1


FAMILIES = {
    "sparse+3": fam_sparse3, "dense_top": fam_dense_top,
    "alt11": fam_alt11, "alt01": fam_alt01, "mersenne": fam_mersenne,
    "sparse+1": fam_sparse1, "block111000": fam_block111000,
    "alt_to1": fam_alt_to1, "pred_mersenne_a2": fam_pred_mers,
    "dense_half_sparse": fam_dense_half,
}


def verify_theorem_families():
    """Exact metric deltas for the four families of the impossibility proof.
    Features order in metrics dict: L,s,tr,R1,R0,trail (lead excluded)."""
    keys = ["L", "s", "tr", "R1", "R0", "trail"]
    checks = []
    for t in range(8, 201):
        # sparse+3: T = 3*2^{t-1}+5, a=1, delta (0,1,2,0,-2,-1)
        x = fam_sparse3(t); y, a = T(x)
        assert a == 1 and y == 3 * 2**(t - 1) + 5
        d = tuple(metrics(y)[k] - metrics(x)[k] for k in keys)
        assert d == (0, 1, 2, 0, -2, -1), (t, d)
        # dense_top: a=2, delta (0,0,4,-2,-2,0)
        x = fam_dense_top(t); y, a = T(x)
        assert a == 2
        d = tuple(metrics(y)[k] - metrics(x)[k] for k in keys)
        assert d == (0, 0, 4, -2, -2, 0), (t, d)
        # alt11: a=1, T = 2^{2t+2}+1, delta (1,-t,2-2t,-1,2t,-1)
        x = fam_alt11(t); y, a = T(x)
        assert a == 1 and y == 2**(2 * t + 2) + 1
        assert x == (2**(2 * t + 3) + 1) // 3
        d = tuple(metrics(y)[k] - metrics(x)[k] for k in keys)
        assert d == (1, -t, 2 - 2 * t, -1, 2 * t, -1), (t, d)
        # alt01: a=2, T = 2^{2t+1}-1, delta (-1,t,-2t,2t,-2,2t)
        x = fam_alt01(t); y, a = T(x)
        assert a == 2 and y == 2**(2 * t + 1) - 1
        d = tuple(metrics(y)[k] - metrics(x)[k] for k in keys)
        assert d == (-1, t, -2 * t, 2 * t, -2, 2 * t), (t, d)
    checks.append("four theorem families: exact deltas verified t=8..200")
    # The contradiction, with c = log2(3/2):
    # sparse+3 + alt11/t -> c - w_trail <= 0
    # dense_top + alt01/t + alt11/t -> (c-1) + 2 w_trail <= 0
    assert C > (1 - C) / 2
    checks.append(f"c=log2(3/2)={C:.6f} > (1-c)/2={(1-C)/2:.6f}: "
                  "w_trail >= c and w_trail <= (1-c)/2 impossible")
    return checks


# ---------------------------------------------------------------- pools
def random_pattern():
    kind = rng.randrange(5)
    L = rng.choice([16, 32, 64, 128, 256, 512])
    if kind == 0:      # uniform
        x = rng.getrandbits(L)
    elif kind == 1:    # sparse
        x = 0
        for p in rng.sample(range(L), max(2, L // 10)):
            x |= 1 << p
    elif kind == 2:    # dense
        x = (1 << L) - 1
        for p in rng.sample(range(L), max(2, L // 10)):
            x &= ~(1 << p)
    elif kind == 3:    # blocks
        pat = rng.choice(["1100", "111000", "11110000", "10", "111011"])
        x = int((pat * (L // len(pat) + 1))[:L], 2)
    else:              # two blocks: dense top / sparse bottom and reverse
        t = L // 2
        x = ((1 << t) - 1) << t | 1 if rng.random() < 0.5 else (1 << (L - 1)) | ((1 << t) - 1)
    x |= (1 << (L - 1)) | 1
    return x


def predecessor():
    while True:
        y = random_pattern()
        if y % 3 == 0:
            continue
        for a in range(1, 13):
            if (2**a * y - 1) % 3 == 0 and rng.random() < 0.7:
                return (2**a * y - 1) // 3


def build_pools():
    base = list(range(3, 10000, 2))
    base += [f(t) for f in FAMILIES.values() for t in range(4, 61)
             if not (f is fam_pred_mers and t % 2 == 0)]
    base += [random_pattern() for _ in range(2000)]
    adv = list(range(3, 200001, 2))
    adv += [f(t) for f in FAMILIES.values() for t in range(61, 1001)
            if not (f is fam_pred_mers and t % 2 == 0)]
    adv += [random_pattern() for _ in range(10000)]
    adv += [predecessor() for _ in range(10000)]
    # low/high constructions: low Mersenne block (forced a=1 run) + high part
    for m in (10, 20, 50, 100):
        r = 2**(m + 1) - 1
        adv.append(2**500 + r)
        adv.append(sum(1 << (m + 2 + 2 * i) for i in range(200)) + r)
        adv.append(((1 << 300) - 1) << (m + 2) | r)
    return base, adv


# Asymptotic metric profiles mu = M(x)/L(x) of extremal families, for
# properness slope constraints 1 + w.mu >= alpha  (phi >= alpha*log2 x - C).
# Order: L,s,tr,R1,R0,trail.
PROPERNESS_PROFILES = {
    "sparse":     [1, 0, 0, 0, 1, 0],
    "mersenne":   [1, 1, 0, 1, 0, 1],
    "alternating": [1, 0.5, 1, 0, 0, 0],
    "block111000": [1, 0.5, 1 / 3, 0, 0, 0],
    "dense_top":  [1, 0.5, 0, 0.5, 0.5, 0],
}


def solve_lp(rows, feat_idx, wbound=3.0, alpha=None, features=None):
    """min margin s.t. dlog + w.dF <= margin for all rows; |w|<=wbound.
    If alpha given, add properness slope constraints (F3 features only)."""
    k = len(feat_idx)
    extra = []
    if alpha is not None:
        assert features == ["L", "s", "tr", "R1", "R0", "trail"]
        extra = [(np.array(mu, dtype=float), 1.0 - alpha)
                 for mu in PROPERNESS_PROFILES.values()]
    A = np.empty((len(rows) + len(extra), k + 1))
    b = np.empty(len(rows) + len(extra))
    for i, (dlog, dF) in enumerate(rows):
        A[i, :k] = dF[feat_idx]
        A[i, k] = -1.0
        b[i] = -dlog
    for j, (mu, rhs) in enumerate(extra):
        A[len(rows) + j, :k] = -mu
        A[len(rows) + j, k] = 0.0
        b[len(rows) + j] = rhs
    res = linprog(c=np.array([0.0] * k + [1.0]), A_ub=A, b_ub=b,
                  bounds=[(-wbound, wbound)] * k + [(None, None)],
                  method="highs")
    assert res.success, res.message
    return res.x[:k], float(res.x[k])


def cegis(name, features, base_rows, adv_rows, adv_xs, rounds=6, add=300,
          alpha=None):
    feat_idx = [ALL_FEATURES.index(f) for f in features]
    pool = list(base_rows)
    hist = []
    w = margin = None
    for rnd in range(rounds):
        w, margin = solve_lp(pool, feat_idx, alpha=alpha, features=features)
        deltas = np.array([dlog + w @ dF[feat_idx] for dlog, dF in adv_rows])
        worst = int(np.argmax(deltas))
        hist.append(dict(round=rnd, pool=len(pool), margin=margin,
                         adv_worst=float(deltas[worst]),
                         adv_frac_positive=float(np.mean(deltas > 0))))
        order = np.argsort(-deltas)
        added = 0
        seen = set()
        for idx in order:
            if added >= add:
                break
            x = adv_xs[idx]
            if x in seen:
                continue
            seen.add(x)
            pool.append(adv_rows[idx])
            added += 1
    w, margin = solve_lp(pool, feat_idx, alpha=alpha, features=features)
    deltas = np.array([dlog + w @ dF[feat_idx] for dlog, dF in adv_rows])
    worst = int(np.argmax(deltas))
    out = dict(alpha=alpha,features=features, weights={f: float(wi) for f, wi in zip(features, w)},
               pool_margin=margin, pool_size=len(pool),
               adv_worst=float(deltas[worst]),
               adv_worst_x_bits=int(adv_xs[worst]).bit_length(),
               adv_frac_positive=float(np.mean(deltas > 0)),
               history=hist)
    print(f"[{name}] features={features}")
    print(f"  w={ {f: round(float(wi),4) for f,wi in zip(features,w)} }")
    print(f"  pool margin={margin:+.6f} (pool {len(pool)}), "
          f"adversarial worst delta={deltas[worst]:+.6f} "
          f"(x with {out['adv_worst_x_bits']} bits), "
          f"frac adv steps increasing={out['adv_frac_positive']:.4f}")
    for h in hist:
        print(f"    round {h['round']}: pool={h['pool']} margin={h['margin']:+.6f} "
              f"adv_worst={h['adv_worst']:+.6f} frac+={h['adv_frac_positive']:.4f}")
    return out


# ------------------------------------------------------------ exact laws
def exact_laws():
    out = {}
    max_carry_gap = None
    n = 0
    for x in range(1, 200002, 2):
        y, a = T(x)
        mx, my = metrics(x), metrics(y)
        # E1: a=1 iff trail>=2; trail drops by exactly 1 on a=1 steps
        assert (a == 1) == (mx["trail"] >= 2)
        if a == 1:
            assert my["trail"] == mx["trail"] - 1
            assert y + 1 == 3 * (x + 1) // 2
        # E2: s(T)=s(3x+1)<=2s(x)+1; carry count C=2s+1-s(T)>=1 for x>1
        assert my["s"] == bin(3 * x + 1).count("1") <= 2 * mx["s"] + 1
        if x > 1:
            assert 2 * mx["s"] + 1 - my["s"] >= 1
        # E3: a <= 2s(x); a>=2 => tr >= a-2
        assert a <= 2 * mx["s"]
        if a >= 2:
            assert mx["tr"] >= a - 2
        # E4: L(T) in {L-a+1, L-a+2} (x>1)
        if x > 1:
            assert my["L"] - (mx["L"] - a) in (1, 2)
        n += 1
    out["checked_odd_up_to"] = 200001
    out["E1_E4_assertions_passed_on"] = n
    # identical metric vector, different a (metric vector does not determine a)
    seen = {}
    best = None
    for x in range(1, 200002, 2):
        m = metrics(x)
        key = (m["L"], m["s"], m["tr"], m["R1"], m["R0"], m["trail"])
        _, a = T(x)
        if key in seen and seen[key][1] != a:
            gap = abs(seen[key][1] - a)
            if best is None or gap > best[0]:
                best = (gap, seen[key][0], seen[key][1], x, a, key)
        else:
            seen.setdefault(key, (x, a))
    out["identical_metrics_different_a"] = dict(
        gap=best[0], x1=best[1], a1=best[2], x2=best[3], a2=best[4],
        metrics_L_s_tr_R1_R0_trail=best[5])
    print(f"exact laws E1-E4 verified on {n} odd x<=200001; "
          f"identical-metrics pair: x={best[1]} (a={best[2]}) vs x={best[3]} (a={best[4]}), "
          f"metrics={best[5]}")
    return out


def metric_change_table():
    rows = []
    for name in ["alt01", "alt11", "block111000", "pred_mersenne_a2", "sparse+3"]:
        f = FAMILIES[name]
        for t in (51, 201):
            x = f(t); y, a = T(x)
            mx, my = metrics(x), metrics(y)
            rows.append(dict(family=name, t=t, a=a,
                             ds=my["s"] - mx["s"], dtr=my["tr"] - mx["tr"],
                             dR1=my["R1"] - mx["R1"], dR0=my["R0"] - mx["R0"],
                             dtrail=my["trail"] - mx["trail"],
                             density_x=mx["s"] / mx["L"],
                             density_y=my["s"] / my["L"]))
    for r in rows:
        print(f"  {r['family']:18s} t={r['t']:4d} a={r['a']} ds={r['ds']:+5d} "
              f"dtr={r['dtr']:+5d} dR1={r['dR1']:+5d} dR0={r['dR0']:+5d} "
              f"dtrail={r['dtrail']:+5d} density {r['density_x']:.3f}->{r['density_y']:.3f}")
    return rows


def low_high_constructions():
    out = []
    m = 50
    r = 2**(m + 1) - 1
    cases = {
        "sparse high + low Mersenne": 2**500 + r,
        "alternating high + low Mersenne":
            sum(1 << (m + 2 + 2 * i) for i in range(200)) + r,
        "dense high + low Mersenne": ((1 << 300) - 1) << (m + 2) | r,
    }
    for name, x in cases.items():
        y, exps = x, []
        for _ in range(m):
            y, a = T(y)
            exps.append(a)
        mx = metrics(x)
        out.append(dict(case=name, L=mx["L"], s=mx["s"], tr=mx["tr"],
                        density=mx["s"] / mx["L"], trail=mx["trail"],
                        first_m_exponents_all_1=all(a == 1 for a in exps),
                        growth_factor=float(y / x), m=m))
        print(f"  {name}: L={mx['L']} s={mx['s']} tr={mx['tr']} "
              f"density={mx['s']/mx['L']:.3f} trail={mx['trail']} "
              f"first {m} exponents all 1: {all(a==1 for a in exps)}, "
              f"growth x_m/x={float(y/x):.3e} ((3/2)^m={1.5**m:.3e})")
    # dense high bits + large a: density -> 1 yet one huge drop
    K, N = 50, 500
    r = (2**K - 1) // 3                      # 3r+1 = 2^K
    x = ((1 << N) - (1 << K)) + r
    y, a = T(x)
    mx = metrics(x)
    out.append(dict(case="dense high + large-a low block", L=mx["L"], s=mx["s"],
                    density=mx["s"] / mx["L"], a=a, drop_factor=float(x / y)))
    print(f"  dense high + large-a low block: L={mx['L']} density={mx['s']/mx['L']:.3f} "
          f"a={a} drop x/Tx={float(x/y):.3e}")
    return out


def minus_sanity(base_xs, adv_xs):
    out = {}
    cycles = [[1], [5, 7], [17, 25, 37, 55, 41, 61, 91]]
    for cyc in cycles:
        nxt = [T(x, -1)[0] for x in cyc]
        assert sorted(nxt) == sorted(cyc)
    out["minus_cycles_verified"] = cycles
    # exact-law analogues for S(x)=(3x-1)/2^a: u=v2(x-1) countdown on a=1
    n = 0
    for x in range(3, 200002, 2):
        y, a = T(x, -1)
        u = v2(x - 1)
        assert (a == 1) == (u >= 2) == (x % 4 == 1)
        if a == 1:
            assert v2(y - 1) == u - 1 and y - 1 == 3 * (x - 1) // 2
        assert metrics(y)["s"] == bin(3 * x - 1).count("1")
        assert a <= 2 * metrics(x)["s"] + 1
        n += 1
    out["minus_exact_law_analogues_checked_on"] = n
    print(f"3n-1: cycles {cycles} verified; u=v2(x-1) countdown + popcount "
          f"identity analogues verified on {n} odd x")
    # same CEGIS potential search on the minus map (F3 features)
    base_rows = [delta_row(x, sgn=-1) for x in base_xs if x > 1]
    adv_rows = [delta_row(x, sgn=-1) for x in adv_xs if x > 1]
    adv_xs_m = [x for x in adv_xs if x > 1]
    out["minus_cegis_F3"] = cegis("3n-1 F3", ["L", "s", "tr", "R1", "R0", "trail"],
                                  base_rows, adv_rows, adv_xs_m, rounds=4)
    return out


def main():
    print("== theorem families ==")
    results["theorem_family_checks"] = verify_theorem_families()
    for line in results["theorem_family_checks"]:
        print(" ", line)

    print("== exact laws ==")
    results["exact_laws"] = exact_laws()

    print("== metric change at fixed a (unboundedness) ==")
    results["metric_change"] = metric_change_table()

    print("== low/high independence constructions ==")
    results["low_high"] = low_high_constructions()

    print("== CEGIS potential search, T(x)=(3x+1)/2^a ==")
    base_xs, adv_xs = build_pools()
    print(f"base pool {len(base_xs)} points, adversarial pool {len(adv_xs)} points")
    base_rows = [delta_row(x) for x in base_xs if x > 1]
    adv_rows = [delta_row(x) for x in adv_xs if x > 1]
    adv_xs_f = [x for x in adv_xs if x > 1]
    results["cegis"] = {}
    for name, feats in [("F1_s", ["s"]),
                        ("F2_L_s_tr", ["L", "s", "tr"]),
                        ("F3_full_linear", ["L", "s", "tr", "R1", "R0", "trail"]),
                        ("F4_nonlinear_lead", ["L", "s", "tr", "R1", "R0", "trail",
                                               "lead", "density", "tr_per_L",
                                               "sqrt_s", "s2_per_L", "trail_cap10"])]:
        results["cegis"][name] = cegis(name, feats, base_rows, adv_rows, adv_xs_f)

    print("== segment (K-step) potentials, F3 features ==")
    seg_base_xs = list(range(3, 20000, 2)) + \
        [f(t) for f in FAMILIES.values() for t in range(4, 61)
         if not (f is fam_pred_mers and t % 2 == 0)]
    results["segment"] = {}
    for K in (5, 10):
        sb = [delta_row(x, steps=K) for x in seg_base_xs]
        sa = [delta_row(x, steps=K) for x in adv_xs_f]
        results["segment"][f"K{K}"] = cegis(f"segment K={K}",
                                            ["L", "s", "tr", "R1", "R0", "trail"],
                                            sb, sa, adv_xs_f, rounds=4)

    print("== properness-constrained (alpha=1/2) variants, F3 ==")
    results["properness"] = {}
    results["properness"]["onestep"] = cegis(
        "F3 alpha=1/2", ["L", "s", "tr", "R1", "R0", "trail"],
        base_rows, adv_rows, adv_xs_f, rounds=4, alpha=0.5)
    for K in (5, 10):
        sb = [delta_row(x, steps=K) for x in seg_base_xs]
        sa = [delta_row(x, steps=K) for x in adv_xs_f]
        results["properness"][f"segment_K{K}"] = cegis(
            f"segment K={K} alpha=1/2", ["L", "s", "tr", "R1", "R0", "trail"],
            sb, sa, adv_xs_f, rounds=4, alpha=0.5)

    print("== 3n-1 sanity ==")
    results["minus"] = minus_sanity(base_xs, adv_xs)

    with open(os.path.join(HERE, "..", "..", "data", "trackC_bitlaw_2026-12-29_results.json"), "w") as fh:
        json.dump(results, fh, indent=1, default=str)
    print("wrote data/trackC_bitlaw_2026-12-29_results.json")


if __name__ == "__main__":
    main()
