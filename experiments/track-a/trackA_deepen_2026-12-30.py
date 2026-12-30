#!/usr/bin/env python3
"""
Track A deepen, 2026-12-30: K-step potentials phi = log2 x + w*C(x)
  + uS*S3(x) + u2*N2(x) + uLead*lead3(x) + uL*L3(x),  alpha normalised to 1.
T(x)=(3x+1)/2^a on odd x; control T_-(x)=(3x-1)/2^a.
C(x)=carries in x+2x+1 = 2*popcount(x)+1-popcount(3x+1);
C_-(x)=2*popcount(x)-1-popcount(3x-1).  S3/N2/lead3/L3 = base-3 digit
sum / #2 digits / leading digit / #digits.

PRE-REGISTERED CRITERIA (written before running):
SUPPORT: some K in 2..10 and coefficients satisfying the sufficient
  properness condition phi >= (1/2)log2 x - O(1) (see properness rows in
  solve_lp) survive CEGIS: LP margin s* <= -0.01 on the pool AND
  adversarial max of Delta phi <= -0.01 over odd x<=300000, random
  128-bit odd x, and structural families; and the same weights fail on
  3n-1 cycles (average Delta phi = 0 there, so uniform descent is
  impossible there for every phi).
BREAK (computational): LP margin s* > 0.05 under properness for every
  K=2..10, adversarial search attains Delta phi >= s*-0.02 for the LP
  optimum, and structural families / block constructions explain why.
BREAK (proved, subfamilies): explicit families with Delta phi -> +inf
  or limsup >= positive constant for every coefficient choice in the
  subfamily (C-only; base-3-only; mantissa-only).
INCONCLUSIVE (full family proof): Farkas certificate only on a finite
  pool, and asymptotic families leave a sign regime whose exclusion
  would need lower bounds / fluctuation bounds for digit sums of powers
  (S3(2^t), C0(3^S)) that are not available elementarily.
"""
import math, random
import numpy as np
from scipy.optimize import linprog

rng = random.Random(20261230)
LOG23 = math.log2(3.0)
C_RUN = math.log2(1.5)

def v2(n):
    return (n & -n).bit_length() - 1

def step(x, sign=1):
    y = 3 * x + sign
    return y >> v2(y)

def Cval(x, sign=1):
    if sign == 1:
        return 2 * x.bit_count() + 1 - (3 * x + 1).bit_count()
    return 2 * x.bit_count() - 1 - (3 * x - 1).bit_count()

def C0(h):
    """carries in h+2h."""
    return 2 * h.bit_count() - (3 * h).bit_count()

def dig3(n):
    s = n2 = l = lead = 0
    while n:
        d = n % 3
        s += d; n2 += (d == 2); lead = d; l += 1; n //= 3
    return s, n2, l, lead

_cache = {}
def feats(x, sign=1):
    key = (x, sign)
    f = _cache.get(key)
    if f is None:
        s3, n2, l3, lead = dig3(x)
        f = (float(Cval(x, sign)), float(s3), float(n2), float(lead), float(l3))
        _cache[key] = f
    return f

def delta_row(x, K, sign=1):
    y = x
    for _ in range(K):
        y = step(y, sign)
    fx, fy = feats(x, sign), feats(y, sign)
    return [math.log2(y) - math.log2(x)] + [fy[i] - fx[i] for i in range(5)]

def trajectories(xs, sign=1, Kmax=10):
    """rows[K] = array [dlog, dC, dS3, dN2, dlead, dL3] for T^K."""
    rows = {K: [] for K in range(1, Kmax + 1)}
    for x in xs:
        fx = feats(x, sign); lx = math.log2(x); y = x
        for K in range(1, Kmax + 1):
            y = step(y, sign); fy = feats(y, sign)
            rows[K].append([math.log2(y) - lx] + [fy[i] - fx[i] for i in range(5)])
    return {K: np.array(v) for K, v in rows.items()}

# ---------- LP ----------
# variables: w[idx], s, [p_i].  minimise s s.t. dF.w - s <= -dlog.
# Sufficient properness beta=1/2: using C<=log2 x+2, S3<=2*L3,
# N2<=L3, L3=log3 x+O(1):  phi/log2 x >= 1 + min(w,0)
#   + (2/log2 3)min(uS,0) + (1/log2 3)min(u2,0) + (1/log2 3)uL + o(1).
# Require RHS >= 1/2.  p_i <= 0, p_i <= w_i linearises the mins.
def solve_lp(R, idx, proper=False):
    n = len(idx)
    A = np.hstack([R[:, [i + 1 for i in idx]], -np.ones((len(R), 1))])
    b = -R[:, 0].copy()
    c = np.zeros(n + 1); c[-1] = 1.0
    bounds = [(None, None)] * (n + 1)
    if proper:
        slope = {0: 1.0, 1: 2.0 / LOG23, 2: 1.0 / LOG23}
        pidx = [i for i in idx if i in slope]
        npv = len(pidx)
        A = np.hstack([A, np.zeros((len(R), npv))])
        c = np.concatenate([c, np.zeros(npv)])
        bounds += [(None, 0)] * npv
        rows, rhs = [], []
        row = np.zeros(n + 1 + npv)
        for j, i in enumerate(pidx):
            row[n + 1 + j] = -slope[i]
        if 4 in idx:
            row[idx.index(4)] = -1.0 / LOG23
        rows.append(row); rhs.append(0.5)
        for j, i in enumerate(pidx):
            row = np.zeros(n + 1 + npv); row[n + 1 + j] = 1.0
            row[idx.index(i)] = -1.0; rows.append(row); rhs.append(0.0)
        A = np.vstack([A, np.array(rows)]); b = np.concatenate([b, rhs])
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    assert res.success, res.message
    return res

# ---------- sanity: identities and 3n-1 cycles ----------
for sign in (1, -1):
    for x in range(1, 20000, 2):
        y = step(x, sign)
        lhs = y.bit_count()
        rhs = 2 * x.bit_count() + sign - Cval(x, sign) if sign == 1 else \
            2 * x.bit_count() - 1 - Cval(x, sign)
        assert lhs == rhs
print("identity s(Tx)=2s(x)+1-C(x) (and 3n-1 analogue): OK, odd x<20000")

cycles_minus = [[1], [5, 7], [17, 25, 37, 55, 41, 61, 91]]
for cyc in cycles_minus:
    for i, x in enumerate(cyc):
        assert step(x, -1) == cyc[(i + 1) % len(cyc)]
print("3n-1 cycles verified:", cycles_minus,
      "=> sum of Delta phi around a cycle = 0 for every phi")

# ---------- structural family constants ----------
print("\nK  d_run  d_drop  Kc")
d_run, d_drop = {}, {}
for K in range(1, 11):
    s = lambda n: n.bit_count()
    d_run[K] = 2 * s(3**K - 1) - s(3**(K + 1) - 1) - K + 1
    d_drop[K] = 2 * s(3**K) - s(3**(K + 1))
    print(K, d_run[K], d_drop[K], round(K * C_RUN, 4))
# Mersenne run: x=2^(t+1)-1, T^K x = 3^K 2^(t+1-K)-1, Delta C = d_run[K]
for K in range(1, 11):
    for t in (30, 60):
        x = 2**(t + 1) - 1; y = x
        for _ in range(K): y = step(y)
        assert y == 3**K * 2**(t + 1 - K) - 1
        assert Cval(y) - Cval(x) == d_run[K]
# drop family: x=2^t+1, T^K x = 3^K 2^(t-2K)+1 (t>2K), Delta C = d_drop[K]
for K in range(1, 11):
    t = 80; x = 2**t + 1; y = x
    for _ in range(K): y = step(y)
    assert y == 3**K * 2**(t - 2 * K) + 1
    assert Cval(y) - Cval(x) == d_drop[K]
print("Mersenne-run and 2^t+1 drop families: exact Delta C verified")

# base-3 exact families (m even)
for m in range(2, 60, 2):
    x = 3**m; y = step(x)               # a=2, y=(3^(m+1)+1)/4
    assert y == (3**(m + 1) + 1) // 4
    assert dig3(x) == (1, 0, m + 1, 1)
    assert dig3(y) == (m + 1, m // 2, m, 2)
    x = 3**m - 2; y = step(x)           # a=1, y=(3^(m+1)-5)/2
    assert y == (3**(m + 1) - 5) // 2
    assert dig3(x) == (2 * m - 1, m - 1, m, 2)
    assert dig3(y) == (m + 1, 1, m + 1, 1)
print("3^m (Delta S3=+m, Delta N2=+m/2) and 3^m-2 (Delta S3=Delta N2=2-m): OK")

# predecessor of 1: x=(2^(2m)-1)/3, Tx=1, C(x)=2m
for m in range(1, 40):
    x = (2**(2 * m) - 1) // 3
    assert step(x) == 1 and Cval(x) == 2 * m
print("predecessor-of-1 family: Tx=1, C(x)=2m verified")

# gap family: x_S = (2^(K+1)-1) + 2^(S+2K) 3^S,  T^K x_S = (2*3^K-1)+6^(S+K)
for K in (2, 5, 10):
    for S in (20, 40, 60):
        x = (2**(K + 1) - 1) + 2**(S + 2 * K) * 3**S
        y = x
        for _ in range(K): y = step(y)
        assert y == (2 * 3**K - 1) + 6**(S + K)
        assert Cval(x) == Cval(2**(K + 1) - 1) + C0(3**S)
        assert Cval(y) == Cval(2 * 3**K - 1) + C0(3**(S + K))
        assert dig3(x)[0] == dig3(2**(K + 1) - 1)[0] + dig3(2**(S + 2 * K))[0]
        assert dig3(y)[0] == dig3(2 * 3**K - 1)[0] + dig3(2**(S + K))[0]
        assert dig3(x)[1] == dig3(2**(K + 1) - 1)[1] + dig3(2**(S + 2 * K))[1]
        assert dig3(y)[1] == dig3(2 * 3**K - 1)[1] + dig3(2**(S + K))[1]
print("gap family: Delta C = const + C0(3^(S+K))-C0(3^S),",
      "Delta S3/N2 = const - increment of S3/N2(2^.) over K: verified")

# ---------- block constructions ----------
def pattern_r0(K):
    """odd r0 with exponent pattern [1]*(K-1)+[2] (K>=2), sum A=K+1."""
    for r in range(1, 100000, 2):
        y, pat = r, []
        for _ in range(K):
            a = v2(3 * y + 1); pat.append(a); y = (3 * y + 1) >> a
        if pat == [1] * (K - 1) + [2]:
            return r
    raise RuntimeError

print("\nbinary blocks: E_K(h)=C0(3^K h)-C0(h), h odd <=200000")
bin_blocks = {}
for K in range(1, 11):
    vals = [(C0(3**K * h) - C0(h), h) for h in range(1, 200000, 2)]
    bin_blocks[K] = (max(vals), min(vals))
    print(K, "max", max(vals), "min", min(vals))
# verify additivity: x = r0 + sum_j h 2^(100+64j), pattern sum A=K+1
for K in (2, 5, 10):
    r0 = pattern_r0(K); r0p = r0
    for _ in range(K): r0p = step(r0p)
    for (e, h) in bin_blocks[K]:
        for m in (1, 2, 3):
            x = r0 + sum(h << (100 + 64 * j) for j in range(m))
            y = x
            for _ in range(K): y = step(y)
            assert Cval(x) == Cval(r0) + m * C0(h)
            assert Cval(y) == Cval(r0p) + m * C0(3**K * h)
            assert Cval(y) - Cval(x) == (Cval(r0p) - Cval(r0)) + m * e
print("binary-block additivity of C verified (K=2,5,10; m=1..3)")

print("\nternary blocks: e(g)=(S3(2g)-S3(2^(A+1)g), N2(2g)-N2(2^(A+1)g)), A=K+1")
ter_blocks = {}
for K in range(2, 11):
    A = K + 1; pts = []
    for g in range(1, 200000):
        h = (1 << (A + 1)) * g
        pts.append((dig3(2 * g)[0] - dig3(h)[0],
                    dig3(2 * g)[1] - dig3(h)[1], g))
    cand = []
    for deg in range(0, 360, 15):
        u = (math.cos(math.radians(deg)), math.sin(math.radians(deg)))
        cand.append(max(pts, key=lambda e: u[0] * e[0] + u[1] * e[1]))
    cand = sorted(set(cand))
    # origin in interior of conv(cand)?  find lambda>=1 with sum lambda_i e_i = 0
    E = np.array([[e[0], e[1]] for e in cand], float)
    res = linprog(np.zeros(len(cand)), A_eq=E.T, b_eq=np.zeros(2),
                  bounds=[(1, None)] * len(cand), method="highs")
    assert res.success, (K, "origin not in interior of conv(e-set)")
    ter_blocks[K] = cand
    print(K, "e-set size", len(cand), "origin-in-interior LP: OK",
          "max eS", max(cand), "min eS", min(cand))
# verify additivity: x = r0 + sum_j h 3^(60+40j), h=2^(A+1) g
for K in (2, 5, 10):
    A = K + 1; r0 = pattern_r0(K); r0p = r0
    for _ in range(K): r0p = step(r0p)
    eS, e2, g = ter_blocks[K][0]; h = (1 << (A + 1)) * g
    for m in (1, 2, 3):
        x = r0 + sum(h * 3**(60 + 40 * j) for j in range(m))
        y = x
        for _ in range(K): y = step(y)
        assert dig3(x)[0] == dig3(r0)[0] + m * dig3(h)[0]
        assert dig3(y)[0] == dig3(r0p)[0] + m * dig3(2 * g)[0]
        assert dig3(x)[1] == dig3(r0)[1] + m * dig3(h)[1]
        assert dig3(y)[1] == dig3(r0p)[1] + m * dig3(2 * g)[1]
print("ternary-block additivity of S3/N2 verified (K=2,5,10; m=1..3)")

# ---------- pools and LP table ----------
xs_adv = list(range(1, 300000, 2))
rows_adv = trajectories(xs_adv, sign=1)
xs_pool = [x for x in xs_adv if x <= 60000]
pool_idx = np.array([i for i, x in enumerate(xs_adv) if x <= 60000])
rows_minus = trajectories(xs_pool, sign=-1)

# adversarial extra: random 128-bit + structural
xs_rand = [rng.getrandbits(128) | 1 | (1 << 127) for _ in range(20000)]
xs_struct = ([2**t - 1 for t in range(20, 220)] +
             [3**m for m in range(2, 140)] +
             [3**m - 2 for m in range(2, 140, 2)] +
             [(2**(2 * m) - 1) // 3 for m in range(2, 90)] +
             [2**t + 1 for t in range(20, 220)])
rows_rand = trajectories(xs_rand, sign=1)
rows_struct = trajectories(xs_struct, sign=1)

subsets = [("C", [0]), ("C+S3+N2", [0, 1, 2]), ("base3", [1, 2, 3, 4]),
           ("full", [0, 1, 2, 3, 4]), ("full-noL3", [0, 1, 2, 3])]
print("\nLP margins s* on pool odd x<=60000 (alpha=1); proper = beta=1/2 sufficient")
print("sign K " + " ".join(f"{name}:uncon/proper" for name, _ in subsets))
table = {}
for sign, rows in ((1, rows_adv), (-1, rows_minus)):
    for K in range(2, 11):
        R = rows[K][pool_idx] if sign == 1 else rows[K]
        line = []
        for name, idx in subsets:
            s_un = solve_lp(R, idx, False).fun
            s_pr = solve_lp(R, idx, True).fun
            table[(sign, K, name)] = (s_un, s_pr)
            line.append(f"{s_un:.4f}/{s_pr:.4f}")
        print(sign, K, " ".join(line))

# ---------- CEGIS, full family, proper, sign + ----------
print("\nCEGIS full+proper: pool odd<=60000, adversarial odd<=300000 +",
      "20000 random 128-bit + structural")
cegis = {}
for K in range(2, 11):
    Rpool = rows_adv[K][pool_idx].copy()
    Radv = np.vstack([rows_adv[K], rows_rand[K], rows_struct[K]])
    inpool = set(range(len(pool_idx)))
    for it in range(30):
        res = solve_lp(Rpool, [0, 1, 2, 3, 4], True)
        w, s_star = res.x[:5], res.fun
        vals = Radv[:, 0] + Radv[:, 1:] @ w
        order = np.argsort(-vals)
        viol = [i for i in order[:200] if vals[i] > s_star + 1e-6
                and i not in inpool][:50]
        if not viol:
            break
        Rpool = np.vstack([Rpool, Radv[viol]])
        inpool.update(viol)
    adv_max = float(vals.max())
    cegis[K] = (s_star, w, adv_max, len(Rpool), it)
    print(K, "s*=%.4f" % s_star, "w=", np.round(w, 4),
          "adv_max=%.4f" % adv_max, "pool", len(Rpool), "iters", it)
    assert s_star > 0.05

# same LP-optimum weights on 3n-1: cycle average must be 0; pool margin
print("\ncontrol 3n-1 with +LP weights: cycle mean Delta phi (must be 0),")
print("and max Delta phi on odd pool <=60000 under T_-")
for K in range(2, 11):
    w = cegis[K][1]
    means = []
    for cyc in cycles_minus:
        tot = 0.0
        for x in cyc:
            r = delta_row(x, K, sign=-1)
            tot += r[0] + float(np.dot(r[1:], w))
        means.append(tot / len(cyc))
    R = rows_minus[K]
    mx = float((R[:, 0] + R[:, 1:] @ w).max())
    print(K, "cycle means", [round(m, 12) for m in means],
          "T_- pool max %.4f" % mx)
    assert all(abs(m) < 1e-9 for m in means)

# ---------- Farkas dual certificate, unconstrained full, pool ----------
print("\nFarkas duals (unconstrained full, pool odd<=60000):")
for K in (2, 5, 10):
    R = rows_adv[K][pool_idx]
    res = solve_lp(R, [0, 1, 2, 3, 4], False)
    lam = -np.array(res.ineqlin.marginals)
    supp = np.where(lam > 1e-7)[0]
    print(K, "s*=%.6f" % res.fun, "sum lam=%.6f" % lam.sum(),
          "support", len(supp),
          "sum lam*dF=", np.round(lam @ R[:, 1:], 8),
          "sum lam*dlog=%.6f" % float(lam @ R[:, 0]),
          "support x=", [xs_pool[i] for i in supp[:12]])
    assert abs(lam.sum() - 1) < 1e-6
    assert np.max(np.abs(lam @ R[:, 1:])) < 1e-6
    assert abs(float(lam @ R[:, 0]) - res.fun) < 1e-6

print("\nALL CHECKS PASSED")
