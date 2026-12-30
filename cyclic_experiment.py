#!/usr/bin/env python3
"""
Cyclic constraint system experiment (Track B, 29 Dec 2026).

For an exponent vector a = (a_1,...,a_m), a_i >= 1, consider the cyclic
linear system over Q:
    2^{a_i} x_{i+1} - 3 x_i = 1        (indices mod m)
i.e. x_{i+1} = (3 x_i + 1) / 2^{a_i}.  A genuine accelerated Collatz cycle
is a solution that is additionally integral (then automatically odd with
exact v2, see checks below).

Exact arithmetic only (int / Fraction).  No claim of proof of Collatz and
no claim of novelty: the closed form x_1 = C/(2^A - 3^m) is already in
proof_notes.md.  This script tests what the matrix reformulation does and
does not give: sign, integrality collapse, rotation relations, denominator
invariance, order-dependence, and candidate descent transformations
(rotation / merge / delete / split / subsequence / repetition), each
adversarially tested for counterexamples.
"""
from fractions import Fraction
from itertools import product
from math import gcd, log2, log10
import random

random.seed(20261229)


# ---------- core exact solver ----------
def D_of(a):
    return 2 ** sum(a) - 3 ** len(a)


def C_of(a, start=0):
    """Numerator for x_{start}: x = C/D.  C = sum_j 3^{m-1-j} 2^{prefix_j}
    over the rotation of a starting at `start`."""
    m = len(a)
    rot = [a[(start + j) % m] for j in range(m)]
    C, prefix = 0, 0
    for j in range(m):
        C += 3 ** (m - 1 - j) * 2 ** prefix
        prefix += rot[j]
    return C


def solve(a):
    """Exact rational solution list, or None if singular (D=0, impossible
    for m>=1 since 2^A != 3^m, but keep the guard)."""
    D = D_of(a)
    if D == 0:
        return None
    return [Fraction(C_of(a, i), D) for i in range(len(a))]


def solve_matrix(a):
    """Independent check: build the cyclic matrix and do exact Gaussian
    elimination with Fractions."""
    m = len(a)
    M = [[Fraction(0)] * (m + 1) for _ in range(m)]
    for i in range(m):
        M[i][i] -= 3
        M[i][(i + 1) % m] += 2 ** a[i]
        M[i][m] = Fraction(1)
    for col in range(m):
        piv = next(r for r in range(col, m) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(m):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [v - f * w for v, w in zip(M[r], M[col])]
    return [M[i][m] for i in range(m)]


def det_matrix(a):
    """Exact determinant via Fraction Gaussian elimination (small m)."""
    m = len(a)
    M = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        M[i][i] -= 3
        M[i][(i + 1) % m] += 2 ** a[i]
    det = Fraction(1)
    for col in range(m):
        piv = next((r for r in range(col, m) if M[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        det *= M[col][col]
        pv = M[col][col]
        for r in range(col + 1, m):
            if M[r][col] != 0:
                f = M[r][col] / pv
                M[r] = [v - f * w for v, w in zip(M[r], M[col])]
    return det


def v2(n):
    n = abs(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def orbit_exponents(x):
    """Exponent vector of the accelerated orbit of odd x until repeat."""
    seen, a, cur = {}, [], x
    while cur not in seen:
        seen[cur] = len(a)
        t = 3 * cur + 1
        e = v2(t)
        a.append(e)
        cur = t // 2 ** e
    return a[seen[cur]:], [k for k, _ in sorted(seen.items(), key=lambda kv: kv[1])][seen[cur]:]


def fmt(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


print("=" * 72)
print("0. KNOWN INTEGER CYCLES (positive trivial + three negative)")
print("=" * 72)
for x0 in (1, -1, -5, -17):
    a, cyc = orbit_exponents(x0)
    xs = solve(a)
    print(f"x0={x0:4d}  a={a}  m={len(a)} A={sum(a)} D={D_of(a)}  "
          f"solve={fmt(xs)}  matches orbit: {xs == [Fraction(c) for c in cyc]}")

print()
print("=" * 72)
print("1. FORMULA vs MATRIX, DETERMINANT, ROTATION RELATIONS (exact asserts)")
print("=" * 72)
ntest = 0
for m in range(1, 7):
    for a in product((1, 2, 3), repeat=m):
        a = list(a)
        xs = solve(a)
        assert xs == solve_matrix(a), a
        # det = (-1)^{m-1} (2^A - 3^m)
        assert det_matrix(a) == (-1) ** (m - 1) * D_of(a), a
        D = D_of(a)
        for i in range(m):
            # defining equation / rotation recurrence
            assert 2 ** a[i] * xs[(i + 1) % m] - 3 * xs[i] == 1
            # numerator C_i positive and odd
            Ci = C_of(a, i)
            assert Ci > 0 and Ci % 2 == 1
            # numerator recurrence C_{i+1} = (3 C_i + D) / 2^{a_i}
            assert 2 ** a[i] * C_of(a, (i + 1) % m) == 3 * Ci + D
        # all x_i same sign = sign(D); reduced denominator rotation-invariant
        assert all((x > 0) == (D > 0) for x in xs)
        dens = {x.denominator for x in xs}
        assert len(dens) == 1, (a, dens)
        # integrality of one <=> all; integer => odd + exact v2 automatically
        ints = [x.denominator == 1 for x in xs]
        assert all(ints) or not any(ints), a
        if all(ints):
            for i in range(m):
                xi = int(xs[i])
                assert xi % 2 == 1 and v2(3 * xi + 1) == a[i], (a, xs)
        ntest += 1
print(f"vectors a_i in {{1,2,3}}, m<=6: {ntest} vectors, all asserts passed")
print("=> sign(x_i) = sign(2^A-3^m) for ALL i (order irrelevant to sign);")
print("   C_i > 0 odd; reduced denominator identical for every rotation;")
print("   integrality is all-or-nothing across rotations, and an integral")
print("   solution is automatically odd with v2(3x_i+1)=a_i exactly.")
print("   (Proof sketch: C_i>0 by formula; D odd, gcd(D,3)=1, and")
print("    2^{a_i} C_{i+1}=3C_i+D gives the gcd/divisibility invariance;")
print("    x_i even would make 3x_i+1 odd but 2^{a_i}x_{i+1} even.)")

# random larger vectors, same invariants
for _ in range(3000):
    m = random.randint(1, 60)
    a = [random.randint(1, 4) for _ in range(m)]
    xs = solve(a)
    D = D_of(a)
    assert all((x > 0) == (D > 0) for x in xs)
    assert len({x.denominator for x in xs}) == 1
    for i in range(m):
        assert 2 ** a[i] * xs[(i + 1) % m] - 3 * xs[i] == 1
print("random vectors m<=60, a_i in 1..4: 3000 vectors, invariants hold")

print()
print("=" * 72)
print("2. EXHAUSTIVE SMALL VECTORS: positivity / integrality census")
print("=" * 72)
for alphabet, mmax in (((1, 2, 3), 9), ((1, 2, 3, 4), 7)):
    tot = pos = neg = integ = 0
    int_examples = []
    pos_min_lt1 = pos_all_ge1 = pos_all_ge3 = 0
    for m in range(1, mmax + 1):
        for a in product(alphabet, repeat=m):
            a = list(a)
            tot += 1
            xs = solve(a)
            if D_of(a) > 0:
                pos += 1
                if min(xs) < 1:
                    pos_min_lt1 += 1
                if min(xs) >= 1:
                    pos_all_ge1 += 1
                if min(xs) >= 3:
                    pos_all_ge3 += 1
            else:
                neg += 1
            if all(x.denominator == 1 for x in xs):
                integ += 1
                int_examples.append((tuple(a), tuple(int(x) for x in xs)))
    print(f"a_i in {alphabet}, m<={mmax}: total={tot} positive={pos} "
          f"negative={neg} integral={integ}")
    print(f"   positive with min<1: {pos_min_lt1}; min>=1: {pos_all_ge1}; "
          f"min>=3: {pos_all_ge3}")
    prim = sorted({(a, x) for a, x in int_examples
                   if len(set(x)) == len(x)})
    print(f"   integral with all-distinct x (primitive cycles): {prim}")
    print(f"   integral examples (incl. repetitions): "
          f"{sorted(set(int_examples))[:12]}")

print()
print("=" * 72)
print("3. ADVERSARIAL PATTERN TESTS (exact counterexamples)")
print("=" * 72)
def show(label, a):
    xs = solve(list(a))
    print(f"{label}: a={list(a)} A/m={sum(a)}/{len(a)} D={D_of(list(a))} "
          f"x={fmt(xs)}")

print("P1 'positive => some a_i=1' FALSE:")
show("   ", (2, 2)); show("   ", (3, 3)); show("   ", (4,))
print("P2 'positive => some a_i>=2' TRUE (proved: all-ones gives A=m,")
print("   D=2^m-3^m<0). Stronger: sum(a_i-1) > m*(log2 3 - 1) ~ 0.585m.")
print("P3 'positive => min x_i >= 1' FALSE:")
show("   ", (3,)); show("   ", (3, 1)); show("   ", (10,))
print("P4 'A/m <= 2 => min>=1' FALSE: a=(3,1) above has A/m=2, min=5/7.")
print("P5 'A/m <= log2(10/3) (~1.737, the min>=3 window) => min>=3' FALSE:")
show("   ", (1, 1, 1, 1, 3, 3))  # A/m=10/6=1.667, min=761/295<3
print("P6 'max x_i preceded by a=1' FALSE in general (needs min>1):")
show("   ", (3, 2))      # max=11/23 preceded by a_2=2, min=7/23<1
print("   But if all x_i>1: a_i=1 => x_{i+1}>x_i; a_i>=2 => x_{i+1}<x_i")
print("   (x_{i+1}-x_i = ((3-2^{a_i})x_i+1)/2^{a_i}); so then max is")
print("   preceded by a=1 and min by a>=2. Checked exhaustively below.")
bad = 0; checked = 0
for m in range(1, 10):
    for a in product((1, 2, 3), repeat=m):
        a = list(a); xs = solve(a)
        if D_of(a) > 0 and min(xs) > 1:
            checked += 1
            imax = max(range(m), key=lambda i: xs[i])
            imin = min(range(m), key=lambda i: xs[i])
            if len(set(xs)) > 1:
                if a[imax - 1] != 1 or a[imin - 1] < 2:
                    bad += 1
print(f"   exhaustive a_i in {{1,2,3}}, m<=9, positive & min>1: "
      f"{checked} vectors, violations={bad}")
print("P7 'positive => some a_i=1 AND some a_i>=2 (mixed)' FALSE: (2,2),(3,3).")
print("P8 'denominator depends on rotation' FALSE: invariant (Sec.1).")
print("   But gcd(C,D) DOES depend on permutation (not rotation):")
seen = {}
for a in product((1, 2, 3), repeat=5):
    a = list(a)
    key = (tuple(sorted(a)), D_of(a))
    g = gcd(C_of(a), abs(D_of(a)))
    if key in seen and seen[key][1] != g:
        print(f"   a={seen[key][0]} gcd={seen[key][1]} vs a={a} gcd={g} "
              f"(same multiset, same D={D_of(a)})")
        break
    seen.setdefault(key, (a, g))

print()
print("=" * 72)
print("4. ORDER MATTERS FOR SIZE, NOT SIGN: near-critical (A,m) convergents")
print("=" * 72)
print("log2(3) =", log2(3))
for A, m in [(8, 5), (19, 12), (65, 41), (84, 53), (485, 306)]:
    n2 = A - m  # number of 2's if exponents are 1/2 only (needs m<=A<=2m)
    if not (0 <= n2 <= m):
        continue
    clustered = [2] * n2 + [1] * (m - n2)
    # spread the 2's as evenly as possible (Bresenham)
    spread = [2 if (i + 1) * n2 // m > i * n2 // m else 1 for i in range(m)]
    for name, a in (("clustered", clustered), ("spread   ", spread)):
        xs = solve(a)
        mn, mx = min(xs), max(xs)
        print(f"A/m={A}/{m}={A/m:.6f} D sign={' +' if D_of(a)>0 else ' -'} "
              f"{name}: min~10^{log10(abs(mn.numerator))-log10(mn.denominator):.2f} "
              f"max~10^{log10(abs(mx.numerator))-log10(mx.denominator):.2f} "
              f"integral={mn.denominator==1}")
print("=> Same (A,m,D): order changes min/max by orders of magnitude;")
print("   near-critical A/m from above => huge positive rationals;")
print("   from below (84/53) => huge negative rationals. Size is governed")
print("   by Diophantine approximation quality of A/m to log2(3): the")
print("   reformulation again, not a new constraint.")

print()
print("=" * 72)
print("5. DESCENT TRANSFORMATIONS: rotation/merge/delete/split/subseq/repeat")
print("=" * 72)
print("Rotation: identical multiset {x_i}, min, sum, denominator. No descent")
print("possible; it is relabelling. Exact relation: x_{i+1}=(3x_i+1)/2^{a_i},")
print("C_{i+1}=(3C_i+D)/2^{a_i}.")
print()
print("Repetition a -> a+a: same solution values repeated, but")
a = [2, 1, 2, 2, 1]
print(f"   a={a} D={D_of(a)} x={fmt(solve(a))}")
print(f"   a+a D={D_of(a+a)} x={fmt(solve(a+a))}")
print("   => |D| (and m, A) grow under repetition with identical solution:")
print("   D, m, A are not intrinsic measures unless primitivised. E.g.")
print("   (2,),(2,2),(2,2,2) all give x=1; (1,),(1,1) give x=-1.")
print()
print("Merge adjacent pair (a_i,a_{i+1}) -> (a_i+a_{i+1}), delete a step,")
print("split a_i -> (1,a_i-1) / contiguous subsequence: sign of the result")
print("depends ONLY on its own A'/m' vs log2(3), so all outcomes occur:")
show("merge (2,2)->(4): min 1 -> 1/13, integrality destroyed", (4,))
show("merge (1,2)->(3): negative cycle (-5,-7) -> positive 1/5", (3,))
show("merge (2,1)->(3): (-7,-5) -> positive 1/5 (sign flip)", (3,))
# search: merge that INCREASES min among positive solutions; merge sign flips
inc = flip = dec = None
for m in range(2, 8):
    for a in product((1, 2, 3), repeat=m):
        a = list(a); xs = solve(a)
        for i in range(m - 1):
            b = a[:i] + [a[i] + a[i + 1]] + a[i + 2:]
            ys = solve(b)
            if D_of(a) > 0 and D_of(b) > 0:
                if min(ys) > min(xs) and inc is None:
                    inc = (a, b, min(xs), min(ys))
                if min(ys) < min(xs) and dec is None:
                    dec = (a, b, min(xs), min(ys))
            if (D_of(a) > 0) != (D_of(b) > 0) and flip is None:
                flip = (a, b)
print(f"merge decreases min (positive->positive): {dec}")
print(f"merge INCREASES min (positive->positive): {inc}")
print(f"merge flips sign: {flip}")
# delete / split / subsequence examples
show("delete from (2,2,2,1,1) [A/m=8/5] -> (2,2,1,1)", (2, 2, 1, 1))
show("split (4,) -> (1,3)", (1, 3))
show("split (4,) -> (2,2) recovers x=1 (the trivial cycle!)", (2, 2))
show("subsequence of -17 vector, first 3 exponents", orbit_exponents(-17)[0][:3])
print()
print("KEY OBSTRUCTION (proved): positive rational solutions have NO")
print("minimum and no minimal length: a=(k) gives x=1/(2^k-3) > 0 for")
print("every k>=2, -> 0 as k->inf; m=1 already positive. So ANY descent")
print("measure built from (m, A, min x_i, sum, differences, |D|) on")
print("positive rational solutions can decrease forever / reach m=1")
print("without ever hitting an integer cycle. Descent must use")
print("integrality (D | C) essentially; the matrix system alone cannot")
print("supply it. Numerically:")
for k in (2, 3, 4, 6, 10, 20):
    print(f"   a=({k},)  x={solve([k])[0]}")
print()
print("Integrality under transformations of the known cycles:")
for x0 in (1, -1, -5, -17):
    a, _ = orbit_exponents(x0)
    merges = []
    for i in range(len(a) if len(a) >= 2 else 0):
        b = a[:i] + [a[i] + a[(i + 1) % len(a)]] + \
            [a[j] for j in range(len(a)) if j not in (i, (i + 1) % len(a))]
        if len(b) >= 1:
            merges.append(all(y.denominator == 1 for y in solve(b)))
    print(f"   cycle {x0}: a={a}; any single merge integral? "
          f"{any(merges) if merges else 'n/a (m=1)'}")

print()
print("=" * 72)
print("5b. MERGE DESCENT: strict, positionwise -- and why it cannot work")
print("=" * 72)
# Claim (positive case, PROVED): merging any adjacent pair strictly
# decreases every aligned coordinate.  Proof: A unchanged, m->m-1, so
# D' = 2^A-3^{m-1} > D > 0.  For each aligned position j, writing the
# rotation from j with the merged pair at offset r, term-by-term
# comparison of C_j and C'_j gives C'_j < C_j (terms at offset <=r lose
# a factor 3, the second merged step's term disappears, later terms are
# unchanged).  Hence y_j = C'_j/D' < C_j/D = x_j.  So min, max and sum
# all strictly decrease under any merge; iterating reaches m=1,
# x = 1/(2^A-3).  Splitting is the exact reverse (strict increase).
# Checked exhaustively/randomly below, including negative->negative
# merges (where y_j<x_j also held in every test, i.e. |y| grows; that
# sign case is checked, not proved here).  Sign-flip merges
# (D<0<D') trivially have y>0>x.
def merge_pairs(a, i):
    b = a[:i] + [a[i] + a[i + 1]] + a[i + 2:]
    xs, ys = solve(a), solve(b)
    pairs = [(ys[j], xs[j]) for j in range(i + 1)] + \
            [(ys[j], xs[j + 1]) for j in range(i + 1, len(b))]
    return b, pairs

tot = viol = 0
for m in range(2, 9):
    for a in product((1, 2, 3), repeat=m):
        a = list(a)
        if D_of(a) <= 0:
            continue
        for i in range(m - 1):
            b, pairs = merge_pairs(a, i)
            tot += 1
            if any(y >= x for y, x in pairs):
                viol += 1
print(f"positive merges, a_i in {{1,2,3}}, m<=8: {tot} merges, "
      f"positionwise-decrease violations={viol}")
tot = viol = 0
for _ in range(20000):
    m = random.randint(2, 40)
    a = [random.randint(1, 6) for _ in range(m)]
    if D_of(a) <= 0:
        continue
    i = random.randrange(m - 1)
    b, pairs = merge_pairs(a, i)
    tot += 1
    if any(y >= x for y, x in pairs):
        viol += 1
print(f"positive merges, random m<=40, a_i<=6: {tot} merges, violations={viol}")
tot = viol = 0
for m in range(2, 9):
    for a in product((1, 2, 3), repeat=m):
        a = list(a)
        if D_of(a) >= 0:
            continue
        for i in range(m - 1):
            b, pairs = merge_pairs(a, i)
            if D_of(b) >= 0:
                continue
            tot += 1
            if any(y >= x for y, x in pairs):
                viol += 1
print(f"negative->negative merges, a_i in {{1,2,3}}, m<=8: {tot} merges, "
      f"y<x violations={viol} (checked, not proved)")
print("Iterating merges from a near-critical positive vector:")
a = [2, 2, 2, 1, 1]
while len(a) > 1:
    xs = solve(a)
    print(f"   a={a} min={min(xs)} max={max(xs)}")
    a = [a[0] + a[1]] + a[2:]
print(f"   a={a} x={solve(a)}  (=1/(2^8-3)=1/253)")
print("=> A strict descent on (min,max,sum,m) EXISTS in the rational")
print("   system, but it does not preserve integrality: (2,2)->(4) sends")
print("   x=1 to x=1/13, and no single merge of the -5/-17 cycles is")
print("   integral.  If merge preserved integrality+positivity, iterating")
print("   to m=1 would rule out nontrivial positive cycles -- so")
print("   'integrality is preserved' is exactly as hard as the cycle")
print("   problem itself.  The descent is real and useless; מישאל's")
print("   caveat (reformulation, not breakthrough) is confirmed sharply.")
print()
print("=" * 72)
print("6. SUM / PRODUCT IDENTITIES (exact, checked; all are reformulations)")
print("=" * 72)
for _ in range(2000):
    m = random.randint(1, 30)
    a = [random.randint(1, 4) for _ in range(m)]
    xs = solve(a)
    # product (3 + 1/x_i) = 2^A
    p = Fraction(1)
    for x in xs:
        p *= 3 + 1 / x
    assert p == 2 ** sum(a)
    # weighted sum: sum_i (2^{a_{i-1}} - 3) x_i = m
    assert sum((2 ** a[i - 1] - 3) * xs[i] for i in range(m)) == m
print("prod(3+1/x_i)=2^A and sum(2^{a_{i-1}}-3)x_i=m: 2000 random vectors OK")
print("These are immediate from the defining equations; no new constraint.")
print()
print("Done. All asserts passed.")
