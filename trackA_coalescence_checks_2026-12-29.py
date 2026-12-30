#!/usr/bin/env python3
"""Adversarial checks for orbit merging / coalescence (track A, 2026-12-29).

Theorems checked (proofs in the track report, not here):
 (T1) Distinct odd x,y, k=v2(x-y): exponent histories of T agree for
      exactly m* = max{m : A_m <= k-1} initial steps, then diverge;
      at divergence min(a,a') = k - A_{m*}.
 (T2) Synchronous merging under C (both reach 1) iff sigma(x)=sigma(y) mod 3.
 (T3) T-predecessors of odd w: none if 3|w; else (2^a w-1)/3 for all
      a>=1 of one fixed parity.
 (T4) Mersenne adjacent families: (2^{t+1}-1, 2^{t+1}) C-coalescence
      i>=2t if they merge; (2^{t+1}-1, 2^{t+1}+1) T-coalescence
      max(i,j)>=ceil(t/2) if they merge (t>=2; equality at t=2: 7 vs 9). Checked where merging is computed.
Sanity / breaking tests: 3n-1 positive basins, 3n+1 negative basins
(merging is NOT universal for similar maps), finite exponent agreement
does NOT imply merging.
"""
import random
from collections import Counter

def C(n): return n//2 if n % 2 == 0 else 3*n+1
def v2(n):
    n = abs(n); c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c
def T(x):
    y = 3*x+1; a = v2(y); return y >> a, a
def sigma(n):
    s = 0
    while n != 1: n = C(n); s += 1
    return s
def orbit_to_1(n, cap=100000):
    out = [n]
    while out[-1] != 1 and len(out) < cap: out.append(C(out[-1]))
    return out
def first_meeting(x, y):
    """(i,j,w): componentwise-minimal meeting, via sigma/LCA climbing."""
    sx, sy = sigma(x), sigma(y); i = j = 0
    while x != y:
        if sx > sy: x = C(x); i += 1; sx -= 1
        elif sy > sx: y = C(y); j += 1; sy -= 1
        else: x = C(x); y = C(y); i += 1; j += 1; sx -= 1; sy -= 1
    return i, j, x
def exponents(x, m):
    out = []
    for _ in range(m):
        x, a = T(x); out.append(a)
    return out

# --- 1. LCA vs brute-force common descendants, all pairs <= 200 ---
orbits = {n: orbit_to_1(n) for n in range(1, 201)}
sig = {n: len(orbits[n])-1 for n in orbits}
for x in range(1, 201):
    posx = {v: i for i, v in enumerate(orbits[x])}
    for y in range(1, 201):
        common = [(posx[v], j, v) for j, v in enumerate(orbits[y]) if v in posx]
        # first meeting = max sigma(w) = min i (equivalently min j, min i+j)
        bi, bj, bw = min(common, key=lambda t: t[0]+t[1])
        i, j, w = first_meeting(x, y)
        assert (i, j, w) == (bi, bj, bw), (x, y, i, j, w, bi, bj, bw)
print("1. LCA first-meeting = brute force, all pairs <=200: OK")

# --- 2. Exponent agreement theorem T1 ---
def check_agreement(x, y):
    assert x != y and x % 2 == 1 and y % 2 == 1
    k = v2(x-y)
    ex, ey = exponents(x, k+3), exponents(y, k+3)
    A = 0; mstar = 0
    for m, a in enumerate(ex, start=1):
        A += a
        if A <= k-1: mstar = m
        else: break
    assert ex[:mstar] == ey[:mstar], (x, y, k, mstar, ex, ey)
    assert ex[mstar] != ey[mstar], (x, y, k, mstar, ex, ey)
    A_mstar = sum(ex[:mstar])
    assert min(ex[mstar], ey[mstar]) == k - A_mstar, (x, y, k, mstar, ex, ey)
    return mstar
odds = list(range(1, 2002, 2))
# (check_agreement recomputes short histories; 1e6 pairs, still fast enough
#  because k=v2(x-y) is usually 1 and only k+3 exponents are needed)
for x in odds:
    for y in odds:
        if x != y: check_agreement(x, y)
print("2a. T1 agreement/divergence/min-exponent, all distinct odd pairs <=2001: OK")
rng = random.Random(20261229)
for _ in range(20000):
    x = rng.getrandbits(512) | 1; y = rng.getrandbits(512) | 1
    if x != y: check_agreement(x, y)
print("2b. T1, 20000 random 512-bit odd pairs: OK")
# n, n+2: first exponents always differ (k=1, m*=0)
assert all(check_agreement(n, n+2) == 0 for n in odds)
print("2c. odd neighbours n,n+2 always diverge at first exponent: OK")

# --- 3. Synchronous merging iff sigma mod 3 (T2), pairs <= 200 ---
for x in range(1, 201):
    for y in range(1, 201):
        a, b, sync = x, y, False
        for _ in range(400):
            if a == b: sync = True; break
            a, b = C(a), C(b)
        assert sync == (sig[x] % 3 == sig[y] % 3), (x, y, sync)
print("3. T2 synchronous C-merging iff sigma congruent mod 3, pairs <=200: OK")
print("   example breaking naive sync: 3 and 5 merge (3->10->5) but sigma 7 vs 5, never synchronous")

# --- 4. T-predecessors (T3) ---
brute_by_w = {}
for _x in range(1, 200001, 2):
    _w = T(_x)[0]
    if _w < 1000: brute_by_w.setdefault(_w, []).append(_x)
for w in range(1, 1000, 2):
    preds_formula = []
    if w % 3 != 0:
        for a in range(1, 30):
            if (pow(2, a, 3) * w - 1) % 3 == 0:
                p = (2**a * w - 1)//3
                assert p % 2 == 1 and T(p) == (w, a)
                preds_formula.append(p)
    brute = brute_by_w.get(w, [])
    assert set(brute) == {p for p in preds_formula if p <= 200000}, w
print("4. T3 T-predecessor formula vs brute force x<=200000, odd w<1000: OK")

# --- 5. Mersenne adjacent families (T4), computed merging ---
print("5. Mersenne families (computed; lower bounds are the theorem):")
print("   t | (x,x+1) C: i,j,w | (x,x+2) T: i,j,log2(w)   [x=2^{t+1}-1]")
for t in [1,2,3,4,5,6,7,8,9,10,15,20,30,40,60,80,100,120]:
    x = 2**(t+1) - 1
    i, j, w = first_meeting(x, x+1)
    assert i >= 2*t, (t, i)
    # T-orbits: y=x+2 to 1, then x until it hits y's orbit
    y = x + 2; pos = {}; v = y; jj = 0
    while v not in pos and jj < 100000:
        pos[v] = jj
        if v == 1: break
        v, _ = T(v); jj += 1
    assert v == 1, (t, "y did not reach 1 in cap")
    v = x; ii = 0
    while v not in pos and ii < 100000:
        v, _ = T(v); ii += 1
    assert v in pos, (t, "x did not merge in cap")
    jj = pos[v]
    assert max(ii, jj) >= (t+1)//2, (t, ii, jj)  # ceil(t/2); equality t=2
    print(f"   {t:3d} | i={i} j={j} w={w} | i={ii} j={jj} log2w={v.bit_length()-1}")

# --- 6. Finite exponent agreement does NOT imply merging ---
x = 27; m = 30
ex = exponents(x, m); A = sum(ex)
y = x + 2**(A+1)
assert exponents(y, m) == ex and y != x
vx, vy = x, y
for _ in range(m): vx, _ = T(vx); vy, _ = T(vy)
assert vy - vx == 2*3**m
print(f"6. finite agreement != merging: x=27, y=27+2^{A+1} share first {m} exponents "
      f"(A={A}), T^{m} values differ by 2*3^{m}: OK")

# --- 7. m* distribution for offset d=2^k vs iid-geometric prediction ---
def mstar_dist_theory(k, mmax=12):
    # P(m*>=m) = P(A_m <= k-1), A_m sum of m iid Geom P(a=j)=2^-j
    # DP over sums
    dist = {0: 1.0}
    out = []
    for m in range(1, mmax+1):
        nd = {}
        for s, p in dist.items():
            a = 1
            while s + a <= k-1:
                nd[s+a] = nd.get(s+a, 0.0) + p * 2.0**(-a); a += 1
        dist = nd
        out.append(sum(dist.values()))
    return out  # P(m*>=m), m=1..
N = 2_000_000
for k in range(1, 7):
    d = 2**k
    cnt = Counter(); tot = 0
    for n in range(1, N+1, 2):
        # m* from x=n history alone (T1); y=n+d has v2(y-x)=k
        A = 0; mstar = 0; v = n
        while True:
            v, a = T(v); A += a
            if A <= k-1: mstar += 1
            else: break
        cnt[mstar] += 1; tot += 1
    theory = mstar_dist_theory(k)
    emp_ge = [sum(c for mm, c in cnt.items() if mm >= m)/tot for m in range(1, 7)]
    print(f"7. d=2^{k}={d}: m* counts {dict(sorted(cnt.items()))} tot={tot}")
    print(f"   P(m*>=m) empirical m=1..6: {[round(v,6) for v in emp_ge]}")
    print(f"   P(m*>=m) theory    m=1..6: {[round(v,6) for v in theory[:6]]}")

# --- 8. Breaking test: 3n-1 positive basins (merging not universal) ---
def basins(step, starts, cap_steps=100000):
    label = {}; cycles = {}
    for s in starts:
        if s in label: continue
        path = []; pos = {}; v = s
        while v not in label and v not in pos and len(path) < cap_steps:
            pos[v] = len(path); path.append(v); v = step(v)
        if v in pos:
            cyc = tuple(sorted(path[pos[v]:]))
            cycles.setdefault(cyc, cyc)
            lab = cyc
        elif v in label:
            lab = label[v]
        else:
            lab = ("unresolved", s)
        for u in path: label[u] = lab
    return label, cycles
def Cminus(n): return n//2 if n % 2 == 0 else 3*n-1
lab, cyc = basins(Cminus, range(1, 100001))
counts = Counter(lab[n] for n in range(1, 100001))
print("8. 3n-1 basins on [1,100000]:")
for c, ct in counts.most_common():
    print(f"   cycle {c}: {ct} ({ct/1000:.2f}%)")
merge_prob = sum((ct/100000)**2 for ct in counts.values())
adj_merge = sum(1 for n in range(1, 100000) if lab[n] == lab[n+1]) / 99999
print(f"   random-pair merge prob (exact from counts) = {merge_prob:.6f}; "
      f"adjacent-pair merge frac = {adj_merge:.6f}")

# --- 9. Breaking test: 3n+1 negative basins ---
labn, cycn = basins(C, range(-100000, 0))
countsn = Counter(labn[n] for n in range(-100000, 0))
print("9. 3n+1 negative basins on [-100000,-1]:")
for c, ct in countsn.most_common():
    print(f"   cycle {c}: {ct} ({ct/1000:.2f}%)")
merge_probn = sum((ct/100000)**2 for ct in countsn.values())
adj_mergen = sum(1 for n in range(-100000, -1) if labn[n] == labn[n+1]) / 99999
print(f"   random-pair merge prob (exact from counts) = {merge_probn:.6f}; "
      f"adjacent-pair merge frac = {adj_mergen:.6f}")

# --- 10. Random-pair agreement vs (1/3)^m; m* vs coalescence at fixed d ---
import statistics
from collections import defaultdict
rng2 = random.Random(1); M = 50000; agree = [0]*7
for _ in range(M):
    x = 2*rng2.randrange(500000)+1; y = 2*rng2.randrange(500000)+1
    ex, ey = exponents(x, 6), exponents(y, 6)
    m = 0
    while m < 6 and ex[m] == ey[m]: m += 1
    for t in range(m+1): agree[t] += 1
print("10a. random odd pairs <=1e6 (sample 50000) P(agree>=m), m=0..6:",
      [round(a/M, 6) for a in agree], "theory (1/3)^m:",
      [round((1/3)**m, 6) for m in range(7)])
groups = defaultdict(list)
for _ in range(20000):
    n = 2*rng2.randrange(500000)+1
    A = 0; mstar = 0; v = n
    while True:
        v, a = T(v); A += a
        if A <= 5: mstar += 1
        else: break
    i, j, w = first_meeting(n, n+64)
    groups[mstar].append(i+j)
for m in sorted(groups):
    g = groups[m]
    print(f"10b. d=64 sample m*={m} count={len(g)} mean_sum={statistics.mean(g):.2f} med={statistics.median(g)}")
y43 = 27 + 2**43
print("10c. 27 vs 27+2^43 first meeting (i,j,w) =", first_meeting(27, y43),
      "sigma(y) =", sigma(y43))

print("ALL CHECKS PASSED")
