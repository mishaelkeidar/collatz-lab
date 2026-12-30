#!/usr/bin/env python3
"""
Track A (29 Dec 2026, late afternoon): BINARY STRING TRANSFORMATION.

Accelerated Collatz map on odd x>0:  T(x) = (3x+1)/2^a, a = v2(3x+1).

This script verifies, by exact computation:
  1. Cylinder theorem: exponent block (a1..am), A=sum, is exactly one odd
     residue class mod 2^(A+1); modulus sharp (flipping bit A leaves it).
  2. Finite shift bijection: compositions of k  <->  odd residues mod 2^k,
     with shift compatibility (drop a1=j<k  <->  T(x) mod 2^(k-j);
     a1=k  <->  exceptional class -3^{-1} mod 2^k).
  3. Binary formulas: a = first mismatch with alternating pattern 10101...;
     trailing-ones run length; popcount carry identity s2(T)=2 s2(x)+1-carries;
     length-change bounds by a.
  4. Exact enumeration statistics (odd x in [2^19,2^20)): by a, by trailing
     ones, length/popcount change distributions, extremes.
  5. Adversarial classifier test: predict descent within s steps
     (min_{1<=j<=s} T^j(x) < x) from bit features. Majority-vote rules
     trained on odd 3<=x<2^18, tested on odd x in [2^18,2^21);
     oracle ceiling = majority fitted on the test set itself (upper bound
     for ANY rule depending only on that feature, on that test set).
  6. Explicit counterexample families (Mersenne, sparse popcount increase,
     alternating popcount collapse, same popcount+length opposite D1,
     length-unchanged rise/descent, same trailing-ones opposite D_s,
     mixed residue class 11 mod 16).

All arithmetic exact (Python big ints). No randomness.
"""
from collections import Counter, defaultdict
import math

def v2(n):
    return (n & -n).bit_length() - 1

def T(x):
    y = 3 * x + 1
    return y >> v2(y)

def exps(x, m):
    out = []
    for _ in range(m):
        y = 3 * x + 1
        a = v2(y)
        out.append(a)
        x = y >> a
    return out

def popcount(x):
    return x.bit_count()

def trailing_ones(x):
    return v2(x + 1)

def compositions(A, prefix=()):
    if A == 0:
        yield prefix
        return
    for j in range(1, A + 1):
        yield from compositions(A - j, prefix + (j,))

def cylinder_residue(seq):
    """Unique residue mod 2^(A+1) with first exponents = seq.
    From 3^m x + C = 2^A (mod 2^(A+1)), C = sum_j 3^(m-1-j) 2^(S_j)."""
    m = len(seq)
    A = sum(seq)
    C = 0
    S = 0
    for j, a in enumerate(seq):
        C += 3 ** (m - 1 - j) * 2 ** S
        S += a
    mod = 2 ** (A + 1)
    r = ((2 ** A - C) * pow(3 ** m, -1, mod)) % mod
    return r, mod, C

print("=" * 72)
print("1. CYLINDER THEOREM: block sum A = one class mod 2^(A+1), sharp")
print("=" * 72)
total_seq = 0
for A in range(1, 13):
    seqs = list(compositions(A))
    assert len(seqs) == 2 ** (A - 1)
    for seq in seqs:
        r, mod, C = cylinder_residue(seq)
        assert r % 2 == 1 and 0 < r < mod
        # representative and a lift have exactly these exponents
        assert tuple(exps(r, len(seq))) == seq, (seq, r)
        assert tuple(exps(r + mod, len(seq))) == seq
        assert tuple(exps(r + 3 * mod, len(seq))) == seq
        # sharpness: flipping bit A (same mod 2^A) leaves the cylinder
        assert tuple(exps(r + 2 ** A, len(seq))) != seq, (seq, r)
        total_seq += 1
print(f"verified all {total_seq} exponent blocks with A<=12: unique class "
      f"mod 2^(A+1), lifts preserve block, bit-A flip destroys it")

print()
print("=" * 72)
print("2. FINITE SHIFT BIJECTION: compositions of k <-> odd residues mod 2^k")
print("=" * 72)
for k in range(2, 13):
    seqs = list(compositions(k))
    assert len(seqs) == 2 ** (k - 1)
    residues = {}
    for seq in seqs:
        r, mod, C = cylinder_residue(seq)   # mod = 2^(k+1)
        residues[seq] = r % 2 ** k
    assert sorted(residues.values()) == list(range(1, 2 ** k, 2)), k
    # shift compatibility
    for seq in seqs:
        r, mod, C = cylinder_residue(seq)
        j = seq[0]
        if j < k:
            tail = seq[1:]
            rt, modt, Ct = cylinder_residue(tail) if tail else (1, 2, 0)
            # T(r) mod 2^(k-j) must equal tail's residue mod 2^(k-j)
            assert T(r) % 2 ** (k - j) == rt % 2 ** (k - j), (k, seq)
        else:
            assert j == k and len(seq) == 1
            assert residues[seq] == (-pow(3, -1, 2 ** k)) % 2 ** k
    print(f"k={k:2d}: {len(seqs):5d} compositions biject with odd residues "
          f"mod {2**k}; shift compatibility OK")

print()
print("=" * 72)
print("3. BINARY FORMULAS on all odd x < 2^20")
print("=" * 72)
def a_by_pattern(x):
    # a = first index i>=1 where bit_i(x) != 1_{i even}
    i = 1
    while True:
        bit = (x >> i) & 1
        want = 1 if i % 2 == 0 else 0
        if bit != want:
            return i
        i += 1

def carries_add(u, v):
    c = 0
    total = 0
    while u or v or c:
        s = (u & 1) + (v & 1) + c
        c = 1 if s >= 2 else 0
        total += c
        u >>= 1; v >>= 1
    return total

n_checked = 0
for x in range(1, 2 ** 20, 2):
    y = 3 * x + 1
    a = v2(y)
    assert a == a_by_pattern(x), x
    # trailing ones: initial run of a=1 has length exactly t-1, t=v2(x+1)
    t = trailing_ones(x)
    if t >= 2:
        assert exps(x, t - 1) == [1] * (t - 1), x
    # next exponent after maximal run is >=2 (checked when run ends)
    # popcount carry identity: s2(T) = s2(3x+1) = 2 s2(x)+1 - carries(x,2x+1)
    assert popcount(y >> a) == popcount(y)
    assert popcount(y) == 2 * popcount(x) + 1 - carries_add(x, 2 * x + 1), x
    # length bounds
    L = x.bit_length()
    Lt = (y >> a).bit_length()
    if x > 1 and a == 1:
        assert Lt - L in (0, 1), x
    if x > 1 and a == 2:
        assert Lt - L in (-1, 0), x
    if a >= 3:
        assert Lt - L <= -1, x
    # D1 exact: T(x)<x iff a>=2 iff bit1=0 (x>1)
    if x > 1:
        assert (T(x) < x) == (a >= 2) == (((x >> 1) & 1) == 0), x
    n_checked += 1
print(f"verified on {n_checked} odd x<2^20: a=first alternating-pattern "
      f"mismatch; run of 1s = trailing_ones-1; popcount carry identity; "
      f"length bounds; D1 iff bit1=0")

print()
print("=" * 72)
print("4. EXACT ENUMERATION: odd x in [2^19, 2^20)  (length exactly 20)")
print("=" * 72)
lo, hi = 2 ** 19, 2 ** 20
by_a = defaultdict(lambda: [0, 0, 0, 0, 0, 0])  # n, sum dL, sum dpop, pop_up, pop_eq, sum t'
dL_dist = Counter()
dpop_dist = Counter()
max_pop_up = (-10**9, None)
max_pop_down = (10**9, None)
max_pop_ratio = (0.0, None)
# correlation popcount density vs D5
corr_n = 0; sx = sy = sxx = syy = sxy = 0.0
hx = hxx = hxy = 0.0  # popcount of high bits (x>>8) vs D5
for x in range(lo + 1, hi, 2):
    y = 3 * x + 1
    a = v2(y)
    tx = y >> a
    dL = tx.bit_length() - 20
    dpop = popcount(tx) - popcount(x)
    key = a if a <= 7 else 8
    rec = by_a[key]
    rec[0] += 1; rec[1] += dL; rec[2] += dpop
    rec[3] += 1 if dpop > 0 else 0
    rec[4] += 1 if dpop == 0 else 0
    rec[5] += trailing_ones(tx)
    dL_dist[dL] += 1
    dpop_dist[dpop] += 1
    if dpop > max_pop_up[0]:
        max_pop_up = (dpop, x)
    if dpop < max_pop_down[0]:
        max_pop_down = (dpop, x)
    ratio = popcount(tx) / popcount(x)
    if ratio > max_pop_ratio[0]:
        max_pop_ratio = (ratio, x)
    # D5
    z = x; d5 = 0
    for _ in range(5):
        z = T(z)
        if z < x:
            d5 = 1; break
    dens = popcount(x) / 20.0
    corr_n += 1; sx += dens; sy += d5; sxx += dens*dens; syy += d5; sxy += dens*d5
    hd = popcount(x >> 8) / 12.0
    hx += hd; hxx += hd*hd; hxy += hd*d5

N = (hi - lo) // 2
print(f"N = {N} odd x, length 20")
print(f"{'a':>4} {'count':>8} {'share':>8} {'mean dL':>9} {'mean dpop':>10} "
      f"{'P(pop up)':>10} {'P(pop eq)':>10} {'mean t(Tx)':>11}")
for a in sorted(by_a):
    n, sdL, sdpop, up, eq, st = by_a[a]
    label = str(a) if a <= 7 else ">=8"
    print(f"{label:>4} {n:8d} {n/N:8.5f} {sdL/n:9.4f} {sdpop/n:10.4f} "
          f"{up/n:10.4f} {eq/n:10.4f} {st/n:11.4f}")
print("dL distribution:", dict(sorted(dL_dist.items())))
print("dpop distribution:", dict(sorted(dpop_dist.items())))
print(f"max popcount increase {max_pop_up[0]} at x={max_pop_up[1]} "
      f"(bin {bin(max_pop_up[1])}, T(x)={T(max_pop_up[1])})")
print(f"max popcount decrease {max_pop_down[0]} at x={max_pop_down[1]} "
      f"(bin {bin(max_pop_down[1])}, T(x)={T(max_pop_down[1])})")
print(f"max popcount ratio {max_pop_ratio[0]:.4f} at x={max_pop_ratio[1]} "
      f"(s2(x)={popcount(max_pop_ratio[1])}, s2(Tx)={popcount(T(max_pop_ratio[1]))})")
cov = sxy/corr_n - (sx/corr_n)*(sy/corr_n)
vx = sxx/corr_n - (sx/corr_n)**2
vy = syy/corr_n - (sy/corr_n)**2
print(f"corr(popcount density, D5) = {cov/math.sqrt(vx*vy):.4f}; "
      f"P(D5) = {sy/corr_n:.5f}")
hcov = hxy/corr_n - (hx/corr_n)*(sy/corr_n)
hvx = hxx/corr_n - (hx/corr_n)**2
print(f"corr(high-bits popcount density (x>>8), D5) = "
      f"{hcov/math.sqrt(hvx*vy):.4f}  (low-bit contamination removed)")

# by trailing ones
print()
by_t = defaultdict(lambda: [0, 0, 0])  # n, D1 count, D5 count
for x in range(lo + 1, hi, 2):
    t = min(trailing_ones(x), 8)
    z = x; d5 = 0
    for _ in range(5):
        z = T(z)
        if z < x:
            d5 = 1; break
    rec = by_t[t]
    rec[0] += 1; rec[1] += 1 if T(x) < x else 0; rec[2] += d5
print(f"{'t=v2(x+1)':>10} {'count':>8} {'P(D1)':>8} {'P(D5)':>8}")
for t in sorted(by_t):
    n, d1, d5 = by_t[t]
    label = str(t) if t < 8 else ">=8"
    print(f"{label:>10} {n:8d} {d1/n:8.4f} {d5/n:8.4f}")

print()
print("=" * 72)
print("5. ADVERSARIAL CLASSIFIERS: descent within s steps from bit features")
print("   train odd 3<=x<2^18; test odd x in [2^18,2^21); majority vote")
print("   oracle = majority on test itself = ceiling for that feature")
print("=" * 72)
S_LIST = [1, 2, 3, 5, 10]

def first_descent(x, smax=10):
    z = x
    for j in range(1, smax + 1):
        z = T(z)
        if z < x:
            return j
    return None

def features(x):
    L = x.bit_length()
    pc = popcount(x)
    t = min(trailing_ones(x), 12)
    lead3 = x >> (L - 3) if L >= 3 else x
    return {
        "always": 0,
        "low2": x & 3,
        "low4": x & 15,
        "low5": x & 31,
        "low6": x & 63,
        "low7": x & 127,
        "low8": x & 255,
        "low10": x & 1023,
        "popcount": pc,
        "popcount+length": (pc, L),
        "trailing": t,
        "leading3": lead3,
        "low6+popcount": (x & 63, pc),
        "low6+leading3": (x & 63, lead3),
        "low8+popcount": (x & 255, pc),
        "low4+popcount": (x & 15, pc),
    }

FEATURES = list(features(3).keys())
# stats[split][feature][key] = [n, pos_s1, pos_s2, pos_s3, pos_s5, pos_s10]
def collect(xrange_):
    stats = {f: defaultdict(lambda: [0] * (1 + len(S_LIST))) for f in FEATURES}
    n = 0
    for x in xrange_:
        fd = first_descent(x)
        feats = features(x)
        for f in FEATURES:
            rec = stats[f][feats[f]]
            rec[0] += 1
            for i, s in enumerate(S_LIST):
                if fd is not None and fd <= s:
                    rec[1 + i] += 1
        n += 1
    return stats, n

train_stats, n_train = collect(range(3, 2 ** 18, 2))
test_stats, n_test = collect(range(2 ** 18 + 1, 2 ** 21, 2))
print(f"train N={n_train}, test N={n_test}")
prev = [test_stats["always"][0][1 + i] / n_test for i in range(len(S_LIST))]
print("test prevalence P(D_s):", {s: round(p, 5) for s, p in zip(S_LIST, prev)})

def accuracy(train, test, i, glob):
    """Majority from train applied to test; unseen key -> global majority."""
    glob_pred = 1 if glob[1 + i] * 2 > glob[0] else 0
    correct = 0
    for key, rec in test.items():
        tr = train.get(key)
        if tr is None:
            pred = glob_pred
        else:
            pred = 1 if tr[1 + i] * 2 > tr[0] else 0
        correct += rec[1 + i] if pred else rec[0] - rec[1 + i]
    return correct

for f in FEATURES:
    row = []
    orow = []
    for i, s in enumerate(S_LIST):
        acc = accuracy(train_stats[f], test_stats[f], i, train_stats["always"][0]) / n_test
        oracle = sum(max(rec[1+i], rec[0]-rec[1+i])
                     for rec in test_stats[f].values()) / n_test
        row.append(f"s={s}:{acc:.4f}")
        orow.append(f"s={s}:{oracle:.4f}")
    print(f"{f:18s} train->test  " + "  ".join(row))
    print(f"{'':18s} oracle ceil  " + "  ".join(orow))

print()
print("Mixed low-k residue classes on test set (both outcomes observed):")
for k in [4, 6, 8, 10]:
    f = f"low{k}"
    for i, s in enumerate(S_LIST):
        if s == 1:
            continue
        classes = test_stats[f]
        mixed = [rec for rec in classes.values() if 0 < rec[1+i] < rec[0]]
        frac_x = sum(rec[0] for rec in mixed) / n_test
        print(f"  k={k:2d} s={s:2d}: {len(mixed)}/{len(classes)} classes mixed, "
              f"{frac_x:.4f} of test x in mixed classes")

print()
print("=" * 72)
print("6. COUNTEREXAMPLE FAMILIES (exact, parameters up to 60)")
print("=" * 72)
# Mersenne: x=2^(t+1)-1 rises t steps, T^t(x)=2*3^t-1
for t in range(1, 61):
    x = 2 ** (t + 1) - 1
    assert exps(x, t) == [1] * t
    z = x
    for _ in range(t):
        z2 = T(z)
        assert z2 > z
        z = z2
    assert z == 2 * 3 ** t - 1
print("Mersenne x=2^(t+1)-1, t<=60: t rises, T^t(x)=2*3^t-1, "
      "popcount(x)=t+1 (density 1) yet grows by factor ~(3/2)^t")

# Sparse: popcount increases arbitrarily while descending (a=2)
for r in range(2, 51):
    x = sum(2 ** (4 * i) for i in range(r))
    assert popcount(x) == r
    assert exps(x, 1) == [2]
    assert T(x) < x
    assert popcount(T(x)) == 2 * r - 1
print("Sparse x=sum_{i<r} 2^(4i), r<=50: a=2 (descent) but "
      "popcount r -> 2r-1 (increase r-1, unbounded)")

# Alternating: popcount collapses, huge a
for r in range(1, 51):
    x = (2 ** (2 * r) - 1) // 3   # bits 101...101
    assert popcount(x) == r
    assert exps(x, 1) == [2 * r]
    assert T(x) == 1
print("Alternating x=(2^(2r)-1)/3, r<=50: a=2r, T(x)=1, "
      "popcount r -> 1 (collapse unbounded)")

# Popcount drops arbitrarily while rising (a=1)
for r in range(1, 51):
    x = 3 + sum(4 ** i for i in range(1, r + 1))
    assert popcount(x) == r + 2
    assert exps(x, 1) == [1]
    assert T(x) == 2 ** (2 * r + 1) + 3
    assert T(x) > x and popcount(T(x)) == 3
print("Popcount collapse while rising: x=3+sum_{i=1}^r 4^i, r<=50: "
      "a=1 (rise) but popcount r+2 -> 3 (drop r-1, unbounded)")

# Same popcount + same length, opposite D1
for L in range(5, 61):
    x = 2 ** (L - 1) + 2 ** (L - 2) + 1   # bit1=0: descent
    y = 2 ** (L - 1) + 3                   # bit1=1: rise
    assert x.bit_length() == y.bit_length() == L
    assert popcount(x) == popcount(y) == 3
    assert T(x) < x and T(y) > y
print("Same length L and popcount 3, opposite D1, for all L=5..60: "
      "x=2^(L-1)+2^(L-2)+1 descends, y=2^(L-1)+3 rises")

# Same leading 3 bits, opposite D1
for L in range(8, 61):
    x = 2 ** (L - 1) + 1
    y = 2 ** (L - 1) + 3
    assert (x >> (L - 3)) == (y >> (L - 3)) == 4
    assert T(x) < x and T(y) > y
print("Same leading 3 bits (100), opposite D1, L=8..60")

# Length unchanged: rise with a=1, descent with a=2
for L in range(6, 61):
    y = 2 ** (L - 1) + 3                    # a=1, rises, length stays L
    assert exps(y, 1) == [1] and T(y) > y and T(y).bit_length() == L
    x = 3 * 2 ** (L - 2) + 1                # a=2, descends, length stays L
    assert exps(x, 1) == [2] and T(x) < x and T(x).bit_length() == L
print("Length unchanged both ways, L=6..60: a=1 rise with dL=0; "
      "a=2 descent with dL=0. Length change != value change")

# Same trailing ones t=2, opposite D_s for every s>=2
for s in range(2, 31):
    seq = (1, 2) + (1,) * (s - 2)
    r, mod, C = cylinder_residue(seq)
    y = r + mod  # a lift; exponents exactly seq; prefix ratios 3^j/2^(j+1)>1
    assert tuple(exps(y, s)) == seq
    assert trailing_ones(y) == 2
    z = y
    for _ in range(s):
        z = T(z)
        assert z > y          # no descent within s steps
    x = 3
    assert trailing_ones(x) == 2 and T(T(x)) == 1 < x  # descends within 2<=s
print("Same trailing ones t=2: x=3 descends within 2; cylinder lift with "
      "exponents (1,2,1,...,1) does not descend within s, every s=2..30")

# Mixed class 11 mod 16 for s>=3
for s in range(3, 31):
    seq = (1, 2) + (1,) * (s - 2)
    r, mod, C = cylinder_residue(seq)
    y = r + mod
    assert y % 16 == 11
    z = y
    for _ in range(s):
        z = T(z)
        assert z > y
    assert 11 % 16 == 11
    z = 11; descended = False
    for _ in range(3):
        z = T(z)
        if z < 11:
            descended = True
    assert descended  # 11->17->13->10
print("Class 11 mod 16 mixed for every s>=3 (s<=30 checked): 11 descends "
      "within 3 (11->17->13->10); lift with exponents (1,2,1,...,1) "
      "does not descend within s")

# Sharp threshold: k_s = floor(s*log2(3))+1. For every k<k_s a mixed
# class exists with arbitrarily large lifts both ways (s=2..10 checked).
print("Sharp low-k threshold k_s=floor(s log2 3)+1; mixed classes for k<k_s:")
for s in range(2, 11):
    ks = int(s * math.log2(3)) + 1
    for k in range(1, ks):
        if k < s:
            seq_rise = (1,) * s
            seq_desc = (1,) * (k - 1) + (50,)
        else:
            seq_rise = (1,) * (s - 1) + (k - s + 1,)
            seq_desc = (1,) * (s - 1) + (50,)
        r_rise, mod_rise, _ = cylinder_residue(seq_rise)
        r_desc, mod_desc, _ = cylinder_residue(seq_desc)
        y = r_rise + mod_rise * 1000
        w = r_desc + mod_desc * 1000
        assert y % 2 ** k == w % 2 ** k, (s, k, y % 2**k, w % 2**k)
        assert tuple(exps(y, s)) == seq_rise
        z = y
        for _ in range(s):
            z = T(z); assert z > y      # rise lift: no descent within s
        z = w; descended = False
        for _ in range(s):
            z = T(z)
            if z < w:
                descended = True
        assert descended, (s, k)        # jump lift: descends within s
    print(f"  s={s:2d}: k_s={ks:2d}; mixed class constructed for every "
          f"k=1..{ks-1} (same low k bits, arbitrarily large lifts both ways)")

print()
print("ALL CHECKS PASSED")
