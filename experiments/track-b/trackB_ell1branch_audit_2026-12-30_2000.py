#!/usr/bin/env python3
"""Independent adversarial audit checks for the ell=1 branch report
(trackB_ell1branch_2026-12-30_extra_eve).  Finite checks only;
paper arguments are in the companion audit report."""
from fractions import Fraction
from itertools import product
import math, random

def v2(n):
    assert n != 0
    n = abs(n); c = 0
    while n % 2 == 0:
        n //= 2; c += 1
    return c

def block(n):
    """Shortcut block, odd n != -1 (works for n < -1 too)."""
    assert n % 2 == 1 and n != -1
    k = v2(n + 1); a = (n + 1) // 2**k
    ell = v2(3**k * a - 1); n_next = (3**k * a - 1) // 2**ell
    return k, a, ell, n_next

def accel(n, sign=+1):
    y = 3 * n + sign; e = v2(y)
    return y // 2**e, e

def word_affine(ks):
    R, B, K, A = Fraction(1), Fraction(0), 0, 0
    for k in ks:
        r = Fraction(3**k, 2**(k + 1)); b = Fraction(3**k - 2**k, 2**(k + 1))
        R, B = r * R, r * B + b; K += k; A += k + 1
    return R, B, K, A

def xi_of(ks):
    R, B, K, A = word_affine(ks)
    return B / (1 - R), R, K, A

print("=== A. Wording counterexamples / proper examples ===")
# Report example 11->13->5: landing 13 has k'=1 but its block has ell=2,
# so it is NOT an example inside the ell=1-always branch.
assert block(11) == (2, 3, 1, 13) and block(13) == (1, 7, 2, 5)
# First ell=1 block need not satisfy a=+-1 mod 12 / n=1 mod 3 (n=11: a=3).
assert block(11)[1] % 12 == 3 and 11 % 3 == 2
# Proper in-branch examples: consecutive ell=1 blocks with k'=1.
found = {}
for n in range(3, 200000, 2):
    k, a, ell, m = block(n)
    if ell == 1:
        k2, a2, ell2, _ = block(m)
        if ell2 == 1 and (k, k2) not in found:
            found[(k, k2)] = (n, m)
    if (2, 1) in found and (3, 1) in found and (1, 1) in found:
        break
print("first consecutive ell=1 block pairs by (k,k'):", 
      {kk: found[kk] for kk in [(2,1),(3,1),(1,1)] if kk in found})
assert (3, 1) in found  # k=1 inside the branch really occurs

print("\n=== B. Exact ratio factor and epsilon -> 0 uniformly ===")
# ratio/r_k = (3^k a - 1)/(3^k a - (3/2)^k); factor-1 bounds:
# k>=2: < 1/(2^k-1);  k=1: = 1/(6a-3).  Hence eps_i -> 0 as n_i -> inf
# (either k -> inf or a -> inf along subsequences; n=2^k a - 1).
for k in range(1, 12):
    for a in range(1, 2000, 2):
        if v2(3**k * a - 1) != 1:
            continue
        n = 2**k * a - 1; n_next = (3**k * a - 1) // 2
        ratio = Fraction(n_next, n); r_k = Fraction(3**k, 2**(k + 1))
        t = Fraction(3**k, 2**k)
        assert ratio / r_k == (3**k * a - 1) / (3**k * a - t)
        excess = ratio / r_k - 1
        if k >= 2:
            assert excess < Fraction(1, 2**k - 1)
        else:
            assert excess == Fraction(1, 6 * a - 3)
print("exact factor + uniform epsilon bounds: OK")
thr = math.log(2) / math.log(1.5)
print(f"average-k threshold log2/log(3/2) = {thr:.10f}")
print(f"exponent bound all k>=2: 1.5/log2(3) = {1.5/math.log2(3):.10f}")
assert abs((1 + 1/thr) - math.log2(3)) < 1e-12  # exponent -> 1 at threshold

print("\n=== C. Bound-6 constant ===")
g6 = Fraction(9, 8)**6
print(f"(9/8)^6 = {g6} = {float(g6):.6f}; need x0 > "
      f"{float(Fraction(1,1)/(g6-2)):.4f}, so x0>=37 suffices (report: 38)")
assert g6 > 2 and Fraction(9, 8)**5 < 2

print("\n=== D. Merging predecessor: exact mechanism, ell=1 contrast ===")
# ell>=2, k>=2: q=(n-1)/2 has ell_q=1, lands q'=(3^(k-1)a-1)/2,
# then accel(q')=n' with exponent ell-1.  ell=1, k>=2: ell_q>=2.
# k=1, ell=1: q=(n-1)/2 is even (not an odd predecessor at all).
cnt_merge = cnt_ell1 = 0
for n in range(3, 200000, 2):
    k, a, ell, n_next = block(n)
    if k >= 2:
        q = (n - 1) // 2
        kq, aq, ellq, q_next = block(q)
        assert (kq, aq) == (k - 1, a)
        if ell >= 2:
            assert ellq == 1 and q_next == (3**(k-1) * a - 1) // 2
            assert accel(q_next) == (n_next, ell - 1)
            cnt_merge += 1
        else:
            assert ellq >= 2
            cnt_ell1 += 1
    if k == 1 and ell == 1 and n > 1:
        assert (n - 1) // 2 % 2 == 0
print(f"ell>=2 merging via q verified: {cnt_merge}; "
      f"ell=1,k>=2 ell_q>=2 verified: {cnt_ell1}; k=1,ell=1 q even: OK")

print("\n=== E. mod 3 predecessors / internal points ===")
for n in range(3, 50000, 2):
    k, a, ell, n_next = block(n)
    if ell != 1:
        continue
    # internal accel points x_1..x_{k-1} and x_k=n_next; x_j=2 mod 3 for j<k
    x = n
    for j in range(1, k):
        x, e = accel(x); assert e == 1 and x % 3 == 2
        p = (2 * x - 1) // 3  # smallest accel predecessor, exponent 1
        assert accel(p) == (x, 1) and p < x
    # smallest predecessor of a point m=1 mod 3 has exponent 2: (4m-1)/3
    if n_next % 3 == 1 and n_next > 1:
        p = (4 * n_next - 1) // 3
        assert accel(p) == (n_next, 2) and p > n_next
print("internal points 2 mod 3 with predecessor (2m-1)/3; "
      "1 mod 3 smallest predecessor (4m-1)/3 > m: OK")

print("\n=== F. Finite patterns: independent construction + density ===")
# Construction: n0 = xi_W mod 2^(A+1) (denominator odd), large positive
# representative; verify it realises the word.  Random words, seeded.
rng = random.Random(20261230)
for trial in range(300):
    ks = [rng.randint(1, 5) for _ in range(rng.randint(1, 25))]
    xi, R, K, A = xi_of(ks)
    mod = 2**(A + 1)
    n0 = (xi.numerator * pow(xi.denominator, -1, mod)) % mod
    n0 += 10**6 * mod
    assert n0 % 2 == 1
    n = n0
    for k_expect in ks:
        k, a, ell, n = block(n)
        assert (k, ell) == (k_expect, 1), (ks, n0)
print("300 random finite k-words realised via xi_W residue construction: OK")
# Density: exactly one odd residue mod 2^(A+1) per exponent word.
for ks in ([2], [1], [3, 1], [2, 2, 1]):
    exps = []
    for k in ks:
        exps += [1] * (k - 1) + [2]
    A = sum(exps); mod = 2**(A + 1); hits = []
    for n0 in range(1, mod, 2):
        x, ok = n0, True
        for e in exps:
            x, got = accel(x)
            if got != e:
                ok = False; break
        if ok:
            hits.append(n0)
    assert len(hits) == 1, (ks, hits)
    print(f"word {ks}: A={A}, unique odd residue {hits[0]} mod {mod}, "
          f"density among odds 2^-{A}: OK")

print("\n=== G. Integer xi search (periodic words) ===")
# If xi_W is a positive integer it must realise W repeated (cylinder
# intersection); search small words for integer xi and test realisation.
int_xi = []
for length in range(1, 7):
    for ks in product(range(1, 5), repeat=length):
        xi, R, K, A = xi_of(list(ks))
        if xi.denominator == 1:
            int_xi.append((ks, int(xi)))
print("words len<=6, k<=4 with integer xi:", int_xi)
for ks, val in int_xi:
    if val > 0:
        n = val
        for k_expect in list(ks) * 3:
            k, a, ell, n = block(n)
            assert (k, ell) == (k_expect, 1)
        assert n == val
    elif val < -1:
        n = val
        for k_expect in list(ks) * 3:
            k, a, ell, n = block(n)
            assert (k, ell) == (k_expect, 1), (ks, val)
        assert n == val
print("every integer xi found is realised (positive: trivial cycle; "
      "negative: -5 type): OK")

print("\n=== H. Negative cycles and 3n-1 control, exact formulas ===")
# 3n+1 negative cycle {-5,-7}: block of -5 is k=2, ell=1, fixed.
assert block(-5) == (2, -1, 1, -5)
assert accel(-5) == (-7, 1) and accel(-7) == (-5, 2)
# -1 is degenerate for blocks: n+1=0, v2 infinite. accel(-1)=-1 (exp 1).
assert accel(-1) == (-1, 1)
# -17 cycle: block ell pattern is (1,3), not all ell=1.
assert block(-17)[:1] + block(-17)[2:] == (4, 1, -41)
assert block(-41)[0] == 3 and block(-41)[2] == 3 and block(-41)[3] == -17
print("3n+1: -5 fixed by f_2 (k=2,ell=1 forever, positivity essential); "
      "-1 block-degenerate; -17 cycle has ell pattern (1,3): OK")
# 3n-1: exact run length from 2^M+5 is floor((M-4)/3)+1 (M>=4),
# sharper than the original script's disjunction.
for M in range(4, 40):
    n, run = 2**M + 5, 0
    while True:
        x, e1 = accel(n, sign=-1)
        if e1 != 1:
            break
        x2, e2 = accel(x, sign=-1)
        if e2 != 2:
            break
        n, run = x2, run + 1
    assert run == (M - 4) // 3 + 1, (M, run)
assert accel(5, -1) == (7, 1) and accel(7, -1) == (5, 2)
assert accel(1, -1) == (1, 1)
print("3n-1: {5,7} cycle, exact depletion run floor((M-4)/3)+1: OK")
# Cycle average-k is strictly below threshold (eps>0): check on the
# trivial cycle and on 3n-1 {5,7} analogue exponents (1,2): R=9/8>1.
xi, R, K, A = xi_of([1]); assert xi == 1 and K / 1 < thr

print("\n=== I. Height of xi_W: the report's approx is FALSE uniformly ===")
# Repeated word (2,...,2): xi=-5 exactly, height 5, while
# max(2^A,3^K) grows exponentially.  Same for any prefix that is a
# long constant stretch of a non-periodic sequence.
for N in (1, 5, 10, 30):
    xi, R, K, A = xi_of([2] * N)
    assert xi == -5
    print(f"W=(2)^{N}: xi={xi}, height=5, max(2^A,3^K)={max(2**A,3**K)}")
# (3,1) repeated: xi constant too.
xi1, *_ = xi_of([3, 1]); xi10, R, K, A = xi_of([3, 1] * 10)
assert xi1 == xi10 == Fraction(-73, 17)
print(f"W=(3,1)^10: xi={xi10}, height={max(abs(xi10.numerator),xi10.denominator)}"
      f", max(2^A,3^K)={max(2**A,3**K)}")
print("=> height ~ max(2^A,3^K) needs a non-near-periodic hypothesis; "
      "approximation exponent 0.946 is not uniform as stated")

print("\n=== J. Statistic recomputed via accel-exponent grouping ===")
# Independent grouping: a block ends at the first accel exponent >=2;
# ell=1 iff terminating exponent == 2; k = number of accel steps.
best = best_k2 = 0; best_n = best_k2_n = None
for start in range(3, 50000, 2):
    x, run, run_k2, steps = start, 0, 0, 0
    while x != 1:
        x, e = accel(x); steps += 1
        if e >= 2:
            run = run + 1 if e == 2 else 0
            run_k2 = run_k2 + 1 if (steps, e) == (2, 2) else 0
            steps = 0
            if run > best: best, best_n = run, start
            if run_k2 > best_k2: best_k2, best_k2_n = run_k2, start
print(f"longest ell=1 run {best} (start {best_n}); "
      f"longest (k=2,ell=1) run {best_k2} (start {best_k2_n})")
assert (best, best_n, best_k2, best_k2_n) == (14, 34569, 4, 8187)

print("\n=== K. Greedy segment: analytic ratio check ===")
ks, p = [], Fraction(1)
for _ in range(40):
    if p >= Fraction(4, 3):
        ks.append(1); p *= Fraction(3, 4)
    else:
        ks.append(2); p *= Fraction(9, 8)
    assert 1 <= p < Fraction(3, 2)
print(f"greedy partial products in [1,3/2) for 40 blocks; "
      f"each ratio > r_k so minima/x0 > partial product >= 1: OK")
# (3,1)^15 exact growth exceeds (81/64)^15 strictly (eps>0).
xi, R, K, A = xi_of([3, 1] * 15)
mod = 2**(A + 1)
n0 = (xi.numerator * pow(xi.denominator, -1, mod)) % mod + 10**6 * mod
n = n0
for k_expect in [3, 1] * 15:
    k, a, ell, n = block(n); assert (k, ell) == (k_expect, 1)
growth = Fraction(n, n0)
assert growth > Fraction(81, 64)**15
print(f"(3,1)^15 growth {float(growth):.6f} > (81/64)^15="
      f"{float(Fraction(81,64)**15):.6f} strictly: OK")

print("\nALL AUDIT CHECKS PASSED")
