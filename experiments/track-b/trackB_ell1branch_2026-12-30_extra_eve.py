#!/usr/bin/env python3
"""Track B, 2026-12-30 extra evening: attack on the eventually-always-ell=1
branch of the minimal-counterexample normal form.

Shortcut blocks: odd n, k=v2(n+1)>=1, a=(n+1)/2^k odd,
ell=v2(3^k*a-1)>=1, next block minimum n'=(3^k*a-1)/2^ell.
ell=1 iff a = (-1)^(k+1) (mod 4).  Growth ratio ~ (3/2)^k/2:
k=1 descends (~3/4), k=2 grows 9/8, k>=2 grows >=9/8.

Checks (all finite; nothing here proves the conjecture):
1. Block formulas, ell=1 characterisation, ratio bounds, a mod 12 / n mod 3
   along ell=1 blocks.
2. Audit: arbitrarily long finite ell=1 segments with k in {1,2} staying in
   [x0, 2*x0) (greedy partial products in [1,3/2)); so the "at most 6 blocks
   below 2x0+1" bound does NOT follow from ell=1 + growth alone once k=1
   shortcut blocks are allowed.  Also (3,1)-periodic finite segments:
   k=1 infinitely often with net growth 81/64 per period, finite-realizable.
3. Pure k=2, ell=1: map n -> (9n+5)/8, n+5 multiplies by 9/8, so the run
   length from n is bounded by v2(n+5) (valuation depletion); explicit
   family n=2^M-5.  3n-1 control: map (9n-5)/8, fixed point n=5 positive,
   infinite run realised by the {5,7} cycle -- sign enters exactly here.
4. Eventually periodic k-word (ell=1): composition F(n)=R*n+B,
   R=3^K/2^A, A=sum(k_i+1); fixed point xi=B/(1-R) has odd denominator;
   any n realising N periods satisfies v2(n-xi) >= N*A (2-adic depletion),
   so an escaping orbit cannot have eventually periodic k unless n=xi
   (bounded/periodic orbit).  Verified on constructed segments.
5. Longest ell=1 runs in actual orbits, n<50000 (finite statistic only).
"""
from fractions import Fraction

def v2(n):
    n = abs(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c

def block(n, sign=+1):
    """One shortcut block for 3n+sign. Returns (k, a, ell, n_next).
    For sign=+1: n=2^k*a-1, ell=v2(3^k*a-1), n'=(3^k*a-1)/2^ell.
    For sign=-1 we only use the accel exponent word directly elsewhere."""
    assert n % 2 == 1 and sign == +1
    k = v2(n + 1)
    a = (n + 1) >> k
    ell = v2(3**k * a - 1)
    n_next = (3**k * a - 1) >> ell
    return k, a, ell, n_next

def accel_exponents(n, sign=+1):
    y = 3 * n + sign
    e = v2(y)
    return y >> e, e

def exponents_of_blocks(ks):
    """ell=1 blocks with given k_i -> accel exponent word (1,...,1,2)."""
    exps = []
    for k in ks:
        exps += [1] * (k - 1) + [2]
    return exps

def realise_exponents(exps, extra_multiple=0):
    """Find odd x0 realising the given accel exponent word (3n+1) by
    2-adic lifting: maintain x0 residue mod 2^s, s = (exponents so far)+1,
    lift by 2^e possibilities at each step, keep the one matching the word.
    Optionally add extra_multiple * 2^s (same cylinder, larger representative).
    """
    r, s = 1, 1
    for j, e in enumerate(exps):
        found = None
        for t in range(1 << e):
            cand = r + t * (1 << s)
            x, ok = cand, True
            for ee in exps[: j + 1]:
                x, got = accel_exponents(x)
                if got != ee:
                    ok = False
                    break
            if ok:
                found = cand
                break
        assert found is not None, (j, e)
        r, s = found, s + e
    return r + extra_multiple * (1 << s)

print("=== 1. Block formulas / ell=1 characterisation / mod 12 ===")
cnt = ell1 = 0
for n in range(1, 200000, 2):
    k, a, ell, n_next = block(n)
    assert a % 2 == 1 and n == 2**k * a - 1
    assert (ell == 1) == (a % 4 == (1 if k % 2 == 1 else 3))
    # simulate k accel steps: exponents 1,...,1,ell+1, landing n_next
    x, exps = n, []
    for _ in range(k):
        x, e = accel_exponents(x)
        exps.append(e)
    assert exps == [1] * (k - 1) + [ell + 1] and x == n_next
    if ell == 1:
        ell1 += 1
        ratio = Fraction(n_next, n)
        r_k = Fraction(3**k, 2 ** (k + 1))
        assert ratio > r_k  # exact ratio exceeds (3/2)^k/2
        if k >= 2:
            assert ratio > Fraction(9, 8)
        if k == 1 and n > 1:
            assert ratio < 1  # descent block
    cnt += 1
print(f"odd n<200000 checked: {cnt}; ell=1 blocks: {ell1}; "
      "ratio>(3/2)^k/2, k>=2 => >9/8, k=1,n>1 => descent: OK")

# a mod 12 / n mod 3 along ell=1 runs (after the first ell=1 block):
# a'=(3^k a+1)/2^(k'+1) => a' mod 3 determined by k' parity; with ell'=1,
# a' = 1 mod 12 if k' odd, 11 mod 12 if k' even; hence n' = 1 mod 3.
checked = 0
for start in range(3, 50000, 2):
    n, prev_ell1 = start, False
    for _ in range(200):
        if n == 1:
            break
        k, a, ell, n_next = block(n)
        if prev_ell1 and ell == 1:
            assert a % 12 == (1 if k % 2 == 1 else 11), (n, k, a)
            assert n % 3 == 1
            checked += 1
        prev_ell1 = (ell == 1)
        n = n_next
print(f"consecutive ell=1 block pairs checked in actual orbits: {checked}; "
      "a=+-1 mod 12 by k parity, n=1 mod 3: OK")

# k=1, ell>=2: merging predecessor p=(n-1)/4 (odd), accel(p)=accel(n).
# Hence ell>=2 below threshold is still excluded by minimality even for k=1
# (in fact up to n<4*x0+1); only the growth/bound-6 step breaks.
cnt_p = 0
for n in range(5, 200000, 2):
    k, a, ell, n_next = block(n)
    if k == 1 and ell >= 2:
        p = (n - 1) // 4
        assert p % 2 == 1 and 0 < p < n
        assert accel_exponents(p)[0] == accel_exponents(n)[0] == n_next
        cnt_p += 1
print(f"k=1,ell>=2 merging predecessor p=(n-1)/4 verified: {cnt_p} cases")

print("\n=== 2. Audit: long ell=1 segments in [x0,2x0) with k=1 blocks ===")
# Greedy k in {1,2}: partial product p of (3/2)^k/2 stays in [1,3/2):
# choose k=1 (x3/4) only if p>=4/3, else k=2 (x9/8).
ks, p = [], Fraction(1)
for _ in range(40):
    if p >= Fraction(4, 3):
        ks.append(1); p *= Fraction(3, 4)
    else:
        ks.append(2); p *= Fraction(9, 8)
    assert 1 <= p < Fraction(3, 2)
print(f"greedy k pattern (40 blocks): {ks}")
print(f"partial products stay in [1,3/2); final p={float(p):.4f}")
x0 = realise_exponents(exponents_of_blocks(ks), extra_multiple=10**6)
n, vals = x0, [x0]
for k_expect in ks:
    k, a, ell, n_next = block(n)
    assert (k, ell) == (k_expect, 1), (n, k, ell, k_expect)
    n = n_next
    vals.append(n)
assert all(x0 <= v < 2 * x0 for v in vals), (min(vals), max(vals), x0)
print(f"constructed x0 with {len(str(x0))} digits; all {len(ks)} block minima "
      f"ell=1 and in [x0,2x0): min/x0={float(Fraction(min(vals),x0)):.6f}, "
      f"max/x0={float(Fraction(max(vals),x0)):.6f}")
print("=> 'at most 6 blocks below 2x0+1' fails for shortcut blocks: "
      "k=1 descent blocks are not excluded by ell=1 + minimality alone.")

# (3,1) periodic pattern: net growth (27/16)(3/4)=81/64>1, k=1 i.o.
ks31 = [3, 1] * 15
x0 = realise_exponents(exponents_of_blocks(ks31), extra_multiple=10**6)
n = x0
for k_expect in ks31:
    k, a, ell, n = block(n)
    assert (k, ell) == (k_expect, 1)
print(f"(3,1)^15 segment realised, growth x{float(Fraction(n,x0)):.3f} "
      f"vs (81/64)^15={float(Fraction(81,64)**15):.3f}: "
      "k=1 i.o. sub-branch has no finite obstruction")

print("\n=== 3. Pure k=2, ell=1: valuation depletion; 3n-1 control ===")
# 3n+1: n=(4a-1), a=3 mod4 => n'=(9n+5)/8, n'+5 = 9(n+5)/8.
for M in range(4, 40):
    n = 2**M - 5
    run = 0
    while True:
        k, a, ell, n_next = block(n)
        if (k, ell) != (2, 1):
            break
        assert n_next + 5 == 9 * (n + 5) // 8
        assert v2(n_next + 5) == v2(n + 5) - 3
        n, run = n_next, run + 1
    # blocks j=0.. while v2(n0+5)-3j>=4 (n_j = 11 mod 16)
    assert run == (M - 4) // 3 + 1, (M, run)
print("n=2^M-5: k=2,ell=1 run length = floor((M-4)/3)+1 exactly; "
      "v2(n+5) drops by 3 per block => no infinite run for n!=-5")
# 3n-1 control: exponent word (1,2) repeated is the {5,7} cycle.
x = 5
for _ in range(500):
    x, e1 = accel_exponents(x, sign=-1); assert e1 == 1
    x, e2 = accel_exponents(x, sign=-1); assert e2 == 2
    assert x == 5
print("3n-1: n=5 realises (1,2)^500 exactly; map (9n-5)/8 fixed point +5 "
      "(positive) vs 3n+1 fixed point -5 (negative): sign glue located")
for M in range(4, 25):
    n, run = 2**M + 5, 0
    while True:
        x, e1 = accel_exponents(n, sign=-1)
        if e1 != 1:
            break
        x2, e2 = accel_exponents(x, sign=-1)
        if e2 != 2:
            break
        assert x2 - 5 == 9 * (n - 5) // 8
        n, run = x2, run + 1
    assert run == (M - 4) // 3 + 1 or run == (M - 1) // 3, (M, run)
print("3n-1: n=2^M+5 runs are finite with same valuation depletion; "
      "only n=5 itself runs forever")

print("\n=== 4. Eventually periodic k-word: 2-adic depletion ===")
def word_affine(ks):
    """Composition of ell=1 block maps f_k(n)=(3^k*(n+1)/2^k-1)/2.
    Returns (R, B, K, A) with F(n)=R*n+B, R=3^K/2^A, A=sum(k+1)."""
    R, B, K, A = Fraction(1), Fraction(0), 0, 0
    for k in ks:
        r_k = Fraction(3**k, 2 ** (k + 1))
        b_k = Fraction(3**k - 2**k, 2 ** (k + 1))
        R, B = r_k * R, r_k * B + b_k
        K += k; A += k + 1
    assert R == Fraction(3**K, 2**A)
    return R, B, K, A

for word in ([2], [3], [2, 3], [3, 1], [2, 2, 1], [1], [4, 2, 3]):
    R, B, K, A = word_affine(word)
    xi = B / (1 - R)
    assert xi.denominator % 2 == 1  # odd denominator: xi in Z_2
    # realise N=6 periods, check v2(n0-xi) >= 6*A
    N = 6
    x0 = realise_exponents(exponents_of_blocks(word * N))
    diff = Fraction(x0) - xi
    if diff == 0:
        print(f"word {word}: R={float(R):.4f}, xi={xi} is a positive integer "
              f"realised exactly (periodic orbit, e.g. trivial cycle)")
        continue
    assert v2(diff.numerator) - v2(diff.denominator) >= N * A, (word, diff)
    print(f"word {word}: R={float(R):.4f}, xi={xi} (~{float(xi):.4f}), "
          f"A={A}; 6 periods => v2(n0-xi)>={N*A} verified")
print("=> eventually periodic k (ell=1) forces n=xi in Z_2; xi<0 when all "
      "k>=2 (B>0,R>1) so no positive orbit; mixed words give bounded "
      "periodic orbit n=xi or contradiction. Escaping => k not eventually "
      "periodic.")

print("\n=== 5. Longest ell=1 runs in actual orbits (finite statistic) ===")
best = best_k2 = 0
best_n = best_k2_n = None
for start in range(3, 50000, 2):
    n, run, run_k2 = start, 0, 0
    for _ in range(1000):
        if n == 1:
            break
        k, a, ell, n = block(n)
        run = run + 1 if ell == 1 else 0
        run_k2 = run_k2 + 1 if (k, ell) == (2, 1) else 0
        if run > best:
            best, best_n = run, start
        if run_k2 > best_k2:
            best_k2, best_k2_n = run_k2, start
print(f"n<50000: longest ell=1 block run = {best} (start {best_n}); "
      f"longest (k=2,ell=1) run = {best_k2} (start {best_k2_n})")
print("\nALL CHECKS PASSED")
