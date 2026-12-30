#!/usr/bin/env python3
"""Exact checks for Track A signature report, 2026-12-30.

Run: python3 ~/workspace/collatz/experiments/track-a/trackA_signature_2026-12-30.py
All arithmetic is exact integer arithmetic.
"""
from itertools import product
from fractions import Fraction


def signature(a):
    """Return (m, A, C) for exponent vector a, C=sum 3^(m-1-j) 2^(S_j)."""
    m = len(a)
    A = sum(a)
    S = 0
    C = 0
    for j, aj in enumerate(a):
        C += 3 ** (m - 1 - j) * 2 ** S
        S += aj
    return m, A, C


def step(x, eps):
    """Accelerated map T_eps(x) = (3x+eps)/2^v2(3x+eps), x odd nonzero."""
    y = 3 * x + eps
    assert y != 0 and x % 2 == 1
    a = (y & -y).bit_length() - 1 if y > 0 else ((-y) & y).bit_length() - 1
    # v2 for possibly negative y, computed directly:
    a = 0
    z = y
    while z % 2 == 0:
        z //= 2
        a += 1
    return z, a


def orbit_segment(x, m, eps):
    xs, a = [x], []
    for _ in range(m):
        x, ai = step(x, eps)
        xs.append(x)
        a.append(ai)
    return xs, a


def realize(a, eps):
    """Constructive positive realizer from the report's induction.

    Realize the tail by y, shift y by multiples of 2^(A_tail+1)
    (preserves the tail exponents) until 3 | 2^(a0)*y - eps,
    then x = (2^(a0)*y - eps)/3 is an odd positive predecessor.
    """
    if not a:
        return 1
    y = realize(a[1:], eps)
    A_tail = sum(a[1:])
    for t in range(3):
        yy = y + t * 2 ** (A_tail + 1)
        if (2 ** a[0] * yy - eps) % 3 == 0:
            x = (2 ** a[0] * yy - eps) // 3
            assert x > 0 and x % 2 == 1
            return x
    raise AssertionError("no shift worked")


def decode(m, A, C):
    """Recover exponent vector from (m, A, C), or None if inadmissible."""
    if m == 0:
        return [] if A == 0 and C == 0 else None
    if A < m or C <= 0 or C % 2 == 0:
        return None
    d = C - 3 ** (m - 1)
    if d <= 0:
        # For m >= 2, C = 3^(m-1) + 2^a0 * C_tail with C_tail >= 1, so d > 0.
        # For m == 1, C = 1 directly and a0 = A.
        return [A] if (m == 1 and C == 1) else None
    a0 = 0
    z = d
    while z % 2 == 0:
        z //= 2
        a0 += 1
    if a0 < 1 or a0 > A - (m - 1):
        return None
    tail = decode(m - 1, A - a0, z)
    if tail is None:
        return None
    return [a0] + tail


def all_vectors(Amax):
    """All exponent vectors with total A <= Amax (m >= 1)."""
    out = []

    def rec(remaining, prefix):
        if prefix:
            out.append(tuple(prefix))
        for a in range(1, remaining + 1):
            rec(remaining - a, prefix + [a])

    rec(Amax, [])
    return out


def main():
    vecs = all_vectors(12)
    print(f"exponent vectors with A<=12: {len(vecs)} (expect 4095)")

    # 1. Realizability in both signs + affine equation + residue stability.
    for a in vecs:
        m, A, C = signature(a)
        assert decode(m, A, C) == list(a)
        # automatic constraints
        assert A >= m and C % 2 == 1 and C % 3 != 0
        cmin = 3 ** m - 2 ** m
        cmax = 3 ** (m - 1) * (1 + 2 ** (A - m + 1)) - 2 ** A
        assert cmin <= C <= cmax
        for eps in (+1, -1):
            x0 = realize(list(a), eps)
            xs, got = orbit_segment(x0, m, eps)
            assert got == list(a), (a, eps, x0, got)
            assert 2 ** A * xs[-1] == 3 ** m * x0 + eps * C
            # stability: same residue mod 2^(A+1) -> same exponents
            _, got2 = orbit_segment(x0 + 2 ** (A + 1), m, eps)
            assert got2 == list(a)
    print("1. realizability both signs, decode, bounds, stability: OK")

    # Sharpness of C bounds for every (m, A) with A <= 12.
    for m in range(1, 13):
        for A in range(m, 13):
            lo = [1] * (m - 1) + [A - m + 1]
            hi = [A - m + 1] + [1] * (m - 1)
            assert signature(lo)[2] == 3 ** m - 2 ** m
            assert signature(hi)[2] == 3 ** (m - 1) * (1 + 2 ** (A - m + 1)) - 2 ** A
    print("2. C bounds sharp: OK")

    # Bounds + odd + coprime to 3 are NOT sufficient: (m,A,C)=(2,4,9).
    poss = sorted({signature(a)[2] for a in vecs if len(a) == 2 and sum(a) == 4})
    assert poss == [5, 7, 11] and decode(2, 4, 9) is None
    print(f"3. (m,A)=(2,4) possible C values {poss}; C=9 inadmissible: OK")

    # 4. All-ones arbitrarily long growth segment (m=100).
    m = 100
    x0 = 2 ** (m + 1) - 1
    xs, got = orbit_segment(x0, m, +1)
    assert got == [1] * m and xs[-1] > x0
    print(f"4. all-ones m=100: x0=2^101-1, x_100 > x0, ratio ~ (3/2)^100: OK")

    # 5. Endpoint threshold: ascent despite 2^A > 3^m (eps=+1) is possible,
    #    but needs a close Diophantine approximation: x0=165, m=17, A=27.
    xs, a = orbit_segment(165, 17, +1)
    mm, A, C = signature(a)
    assert (mm, A) == (17, 27) and 2 ** A > 3 ** mm and xs[-1] == 167 > 165
    thr = Fraction(C, 2 ** A - 3 ** mm)
    assert thr > 165  # ascent iff x0 < C/(2^A-3^m)
    print(f"5. ascent despite 2^A>3^m: x0=165, a={a}, A={A}, C={C}, "
          f"threshold C/(2^A-3^m)={thr} > 165, x_17={xs[-1]}")

    # 6. Negative 3n+1 cycles = positive 3n-1 cycles, same signatures.
    for start in (-1, -5, -17):
        xs, a = [start], []
        x = start
        while True:
            x, ai = step(x, +1)
            a.append(ai)
            if x == start:
                break
            xs.append(x)
        mm, A, C = signature(a)
        assert start * (2 ** A - 3 ** mm) == C
        assert 2 ** A < 3 ** mm
        # mirror: -start is a positive cycle of T_-
        ys, b = orbit_segment(-start, mm, -1)
        assert b == a and ys[-1] == -start
        print(f"6. cycle {start}: a={a}, m={mm}, A={A}, C={C}, "
              f"2^A={2**A} < 3^m={3**mm}, x=C/(2^A-3^m)={Fraction(C, 2**A - 3**mm)}")

    # Positive 3n+1 cycle 1.
    xs, a = orbit_segment(1, 1, +1)
    assert a == [2] and xs[-1] == 1
    print("   cycle +1 (eps=+1): a=[2], m=1, A=2, C=1, x=1/(4-3)=1")

    # 7. Closure divisibility can fail while segment is realizable.
    a = [3, 1]
    mm, A, C = signature(a)
    x0 = realize(a, +1)
    xs, got = orbit_segment(x0, mm, +1)
    assert got == a
    print(f"7. a={a}: (m,A,C)=({mm},{A},{C}), Delta=2^A-3^m={2**A-3**mm}, "
          f"C/Delta={Fraction(C, 2**A-3**mm)} not integer; segment from x0={x0} -> {xs[-1]}")

    # 8. Cumulative pair: each admissible alone, jointly incompatible.
    # Sigma_s from a=(1): (1,1,1). Sigma_t from a=(2,1): (2,3,7).
    s_sig = signature([1])
    t_sig = signature([2, 1])
    mm = t_sig[0] - s_sig[0]
    A_seg = t_sig[1] - s_sig[1]
    C_seg = Fraction(t_sig[2] - 3 ** mm * s_sig[2], 2 ** s_sig[1])
    print(f"8. cumulative pair {s_sig} -> {t_sig}: derived segment "
          f"(m,A,C)=({mm},{A_seg},{C_seg}); C even => incompatible, "
          f"decode={decode(mm, A_seg, int(C_seg))}")
    assert decode(mm, A_seg, int(C_seg)) is None

    # 9. Composition law check on random-ish fixed vectors.
    for a1 in ([1, 2], [3], [1, 1, 2]):
        for a2 in ([2, 1], [1], [4, 1, 1]):
            m1, A1, C1 = signature(a1)
            m2, A2, C2 = signature(a2)
            m, A, C = signature(list(a1) + list(a2))
            assert (m, A) == (m1 + m2, A1 + A2)
            assert C == 3 ** m2 * C1 + 2 ** A1 * C2
    print("9. composition C = 3^m2*C1 + 2^A1*C2: OK")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
