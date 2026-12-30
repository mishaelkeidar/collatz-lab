#!/usr/bin/env python3
"""
Computational certificate for reports/track-c/trackC_cycle_bound_formalization.md.

What this script does (and does not) establish:
  1. EXACT integer arithmetic: the threshold step 4*42*3^42 < 9*2^71 <= 4*43*3^43,
     and monotonicity of f(m) = 4*m*3^m on a finite range (sanity check;
     the general monotonicity is proved analytically in the .md file).
  2. FLOAT sanity check of the elementary chain (1+u)^m <= 1/(1-m*u)
     for u = 1/(3*x_min), m*u < 1 (the proof in the .md file is analytic,
     via Bernoulli; floats here prove nothing).
  3. Exhaustive search for accelerated-map cycles with m <= 8 odd elements
     (excluding the trivial cycle x=1), by enumerating exponent compositions
     a_1+...+a_m = A in the range forced by 3^m < 2^A <= (10/3)^m, solving
     for the fixed point exactly with Fractions, and testing integrality,
     oddness, and closure. For every cycle found, the bound
     9*x_min <= 4*m*3^m is asserted. This is a finite check, not a proof
     for general m.

Run: python3 experiments/track-c/trackC_cycle_bound_certificate.py
Exit code 0 and final line "ALL CHECKS PASSED" iff every assertion holds.
"""

import math
from fractions import Fraction
from itertools import combinations


def f(m: int) -> int:
    return 4 * m * 3**m


def check_threshold() -> None:
    lhs = 9 * 2**71
    assert f(42) < lhs, "f(42) must be < 9*2^71"
    assert lhs <= f(43), "9*2^71 must be <= f(43)"
    # Sanity: f strictly increasing on 1..200 (general proof: ratio 3(m+1)/m > 1).
    assert all(f(m + 1) > f(m) for m in range(1, 200))
    print(f"[exact] 4*42*3^42 = {f(42)}")
    print(f"[exact] 9*2^71    = {lhs}")
    print(f"[exact] 4*43*3^43 = {f(43)}")
    print("[exact] f(42) < 9*2^71 <= f(43)  ->  m >= 43 if x_min >= 2^71")
    print(f"[exact] max x_min allowed at m=42: floor(4*42*3^42/9) = {f(42)//9}")
    print(f"[exact] 2^71 = {2**71}")


def check_bernoulli_chain_sanity() -> None:
    worst = math.inf
    for m in range(1, 200):
        for x_min in range(1, 500):
            u = 1.0 / (3 * x_min)
            if m * u < 1:
                worst = min(worst, 1.0 / (1 - m * u) - (1 + u) ** m)
    assert worst >= -1e-12
    print(f"[float sanity] min of 1/(1-m*u)-(1+u)^m over grid: {worst:.3e} (>= 0)")


def compositions(total: int, parts: int):
    """All tuples of `parts` positive integers summing to `total`."""
    if parts == 1:
        yield (total,)
        return
    for cuts in combinations(range(1, total), parts - 1):
        prev, out = 0, []
        for c in cuts + (total,):
            out.append(c - prev)
            prev = c
        yield tuple(out)


def fixed_point(a: tuple) -> Fraction:
    """Solve x = T_{a_m} o ... o T_{a_1}(x), T_a(x) = (3x+1)/2^a, exactly."""
    alpha, beta = Fraction(1), Fraction(0)  # current map x -> alpha*x + beta
    for ai in a:
        alpha, beta = 3 * alpha / 2**ai, (3 * beta + 1) / 2**ai
    return beta / (1 - alpha)


def accelerated(x: int):
    y = 3 * x + 1
    a = (y & -y).bit_length() - 1  # v2(y)
    return y >> a, a


def check_small_cycles(m_max: int = 8) -> None:
    # Trivial cycle satisfies the cycle equation and the bound.
    assert 2**2 == 3 + 1  # x=1, a=2: 2^A = 3 + 1/x
    assert 9 * 1 <= f(1)
    print("[exact] trivial cycle x=[1], a=[2]: 2^2 = 3 + 1/1, bound 9 <= 12 holds")

    total_tested = 0
    nontrivial = []
    for m in range(1, m_max + 1):
        # A range for a cycle with all x_i >= 3 (odd, != 1):
        # 3^m < 2^A <= (10/3)^m, checked with exact integer comparisons.
        A = 1
        while 2**A <= 3**m:
            A += 1
        while 3**m * 2**A <= 10**m:  # 2^A <= (10/3)^m  <=>  3^m 2^A <= 10^m
            for a in compositions(A, m):
                total_tested += 1
                x1 = fixed_point(a)
                if x1.denominator != 1 or x1 < 3 or x1 % 2 == 0:
                    continue
                # Walk the accelerated map; require exact closure in m steps
                # with the prescribed exponents.
                x, ok, xs = int(x1), True, []
                for ai in a:
                    xs.append(x)
                    x, a_actual = accelerated(x)
                    if a_actual != ai:
                        ok = False
                        break
                if ok and x == int(x1):
                    assert 9 * min(xs) <= f(m), "bound violated!"
                    nontrivial.append((m, tuple(xs), a))
            A += 1
    print(f"[exhaustive m<={m_max}] exponent compositions tested: {total_tested}")
    print(f"[exhaustive m<={m_max}] nontrivial cycles found: {len(nontrivial)} {nontrivial}")
    assert not nontrivial


if __name__ == "__main__":
    check_threshold()
    check_bernoulli_chain_sanity()
    check_small_cycles()
    print("ALL CHECKS PASSED")
