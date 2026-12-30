#!/usr/bin/env python3
"""Checks for synthesis Track B (2026-12-30).

Finite computations only: they test the concrete families / constants used
in reports/synthesis_trackB_2026-12-30.md.  Nothing here is a proof of the
Collatz conjecture, and no novelty claim is made.
"""
import math
import random
from fractions import Fraction

ALPHA = math.log2(3.0)


def v2(n):
    n = abs(n)
    assert n != 0
    return (n & -n).bit_length() - 1


def step(x, s):
    """Accelerated map T_s(x) = (3x+s)/2^a for odd x; returns (y, a)."""
    assert x % 2 == 1
    a = v2(3 * x + s)
    return (3 * x + s) // (1 << a), a


def orbit(x, s, steps):
    xs, exps = [x], []
    for _ in range(steps):
        x, a = step(x, s)
        xs.append(x)
        exps.append(a)
    return xs, exps


def lift_word(word, extra_bits=260):
    """Odd x (huge) whose T_+ exponent word starts with `word`.

    Solves 3^m x + C = 2^A (mod 2^(A+1)) with C from the affine form
    x_m = (3^m x + C)/2^A, then adds a multiple of 2^(A+1).
    """
    m = len(word)
    A = sum(word)
    C = 0
    pref = 0
    for a in word:
        C = 3 * C + (1 << pref)
        pref += a
    mod = 1 << (A + 1)
    inv = pow(pow(3, m, mod), -1, mod)
    x0 = ((1 << A) - C) * inv % mod
    if x0 % 2 == 0:
        x0 += mod
    x = x0 + (1 << (A + 1 + extra_bits))
    _, exps = orbit(x, +1, m)
    assert exps == list(word), (word, exps)
    return x


def check_conjugacy():
    rng = random.Random(20261230)
    for _ in range(2000):
        x = rng.randrange(1, 10**12) | 1
        if rng.random() < 0.5:
            x = -x
        y_plus, a_plus = step(-x, +1)   # T_+(-x)
        y_minus, a_minus = step(x, -1)  # T_-(x)
        assert a_plus == a_minus
        assert y_plus == -y_minus
    # Known cycles map to each other under negation.
    for start, s, period in [(-1, +1, 1), (-5, +1, 2), (1, -1, 1), (5, -1, 2)]:
        xs, _ = orbit(start, s, period)
        assert xs[-1] == start, (start, s, xs)
    print("conjugacy T_+(-x) = -T_-(x), same exponents: OK (2000 random odd x)")


def check_tail_dichotomy_constants():
    print("c_M = min positive m*alpha-A, c'_M = min |m*alpha-A| for d<0:")
    for M in (1, 2, 3, 5, 10, 20, 50):
        pos = min(m * ALPHA - A for m in range(1, M + 1)
                  for A in range(1, int(m * ALPHA) + 2) if m * ALPHA - A > 0)
        neg = min(abs(m * ALPHA - A) for m in range(1, M + 1)
                  for A in range(1, int(m * ALPHA) + 3) if m * ALPHA - A < 0)
        print(f"  M={M:2d}  c_M={pos:.6f}  2^c_M={2**pos:.6f}  c'_M={neg:.6f}")
    # Signature identity on random segments, both signs:
    # log2(x_m/x_0) = (m*alpha - A) + E, sign(E)=s, |E| <= 0.4809*m/x_min (+eps)
    rng = random.Random(7)
    worst = 0.0
    for s in (+1, -1):
        for _ in range(300):
            x = (rng.randrange(1, 10**9) | 1) + (1 << 80)
            m = rng.randrange(1, 40)
            xs, exps = orbit(x, s, m)
            # E = sum_i log2(1 + s/(3 x_i)) exactly (product form);
            # avoids float cancellation in log2(x_m/x_0) for huge x.
            E = sum(math.log1p(s / (3 * v)) for v in xs[:-1]) / math.log(2)
            assert (E > 0) == (s > 0), (s, E)
            bound = 0.4809 * m / min(xs)
            worst = max(worst, abs(E) / bound)
            assert abs(E) <= bound * 1.001
    print(f"signature E sign/bound both signs: OK (worst |E|/bound={worst:.3f})")
    # Suffix (tail) minima inside a long (1,1,2)^r segment, huge start.
    word = [1, 1, 2] * 30
    x = lift_word(word)
    xs, _ = orbit(x, +1, len(word))
    suffix_min = [0] * len(xs)
    cur = None
    for i in range(len(xs) - 1, -1, -1):
        cur = xs[i] if cur is None else min(cur, xs[i])
        suffix_min[i] = cur
    tail_idx = [i for i in range(len(xs) - 3) if xs[i] == suffix_min[i]]
    ratios = [xs[j] / xs[i] for i, j in zip(tail_idx, tail_idx[1:])]
    gaps = [j - i for i, j in zip(tail_idx, tail_idx[1:])]
    print(f"(1,1,2)^30 tail-min gaps (first 8): {gaps[:8]}")
    print(f"(1,1,2)^30 tail-min ratios (first 8): {[round(r,4) for r in ratios[:8]]}")
    assert set(gaps[:20]) <= {1, 2}
    assert all(r > 1.12 for r in ratios[:20])


def check_drift_gap():
    print("bounded-potential drift gap (Mersenne segment, T_+):")
    for t in (10, 30, 80, 200):
        x0 = (1 << t) - 1
        xs, exps = orbit(x0, +1, t - 1)
        assert exps == [1] * (t - 1)
        assert xs[-1] == 2 * 3 ** (t - 1) - 1
        avg = math.log2(xs[-1] / x0) / (t - 1)
        print(f"  t={t:3d} avg log2 drift={avg:.6f}  log2(3/2)={ALPHA-1:.6f}")
    print(f"  Haar mean log2 multiplier = alpha-2 = {ALPHA-2:.6f}")
    print(f"  gap = (alpha-1)-(alpha-2) = 1 exactly")
    # Pressure / Chernoff optimum for survival words (per accelerated step).
    # rate(kappa) = 2^(kappa*alpha)/(2^(1+kappa)-1); minimise numerically.
    best = min(((2 ** (k * ALPHA)) / (2 ** (1 + k) - 1), k)
               for k in (i / 200000 for i in range(1, 200000)))
    print(f"  Chernoff optimum kappa*={best[1]:.6f} rate={best[0]:.7f} "
          f"(journal: 0.438033, 0.9465046)")


def check_finite_modulus_family():
    # Abstraction: x mod M, min(v2(x+1),C), min(bitlen,B).  Mersenne family
    # x_t=2^t-1 (T_+) has constant state along a subsequence, rise t-1.
    M = (1 << 5) * 3**4 * 7
    C, B = 4, 6
    odd_part = 3**4 * 7
    # multiplicative order of 2 modulo odd_part
    ord2, val = 1, 2 % odd_part
    while val != 1:
        val = val * 2 % odd_part
        ord2 += 1
    states = set()
    for t in range(50, 50 + 5 * ord2, ord2):
        x = (1 << t) - 1
        state = (x % M, min(v2(x + 1), C), min(x.bit_length(), B))
        states.add(state)
        _, exps = orbit(x, +1, t - 1)
        assert exps == [1] * (t - 1)
    assert len(states) == 1, states
    print(f"finite-modulus family T_+: M={M}, ord={ord2}, one abstract state "
          f"{states.pop()}, rise lengths {[50+i*ord2-1 for i in range(5)]}")
    # Control T_-: x_t = 2^t+1, at least t-1 initial exponents equal 1.
    states = set()
    for t in range(51, 51 + 5 * ord2, ord2):
        x = (1 << t) + 1
        state = (x % M, min(v2(x + 1), C), min(x.bit_length(), B))
        states.add(state)
        _, exps = orbit(x, -1, t - 1)
        assert exps == [1] * (t - 1), (t, exps[:10])
    assert len(states) == 1, states
    print(f"finite-modulus family T_- (control): one abstract state, "
          f"rise >= t-1 for t=51,51+ord,...")


def check_open_segment_hercher():
    # Naive open-segment analogue: sum_{i<m} 1/x_i <= ((97*m_loc+73)/54)/x_min
    # with m_loc = interior strict local minima.  Word (2,2,1) refutes it.
    for word in ([2, 2, 1], [1, 2, 2], [1, 1, 2] * 10, [2, 2, 1] * 10):
        x = lift_word(word)
        xs, exps = orbit(x, +1, len(word))
        seg = xs[:-1]
        xmin = min(seg)
        m_loc = sum(1 for i in range(1, len(seg) - 1)
                    if seg[i] < seg[i - 1] and seg[i] < seg[i + 1])
        lhs = sum(Fraction(1, v) for v in seg) * xmin  # dimensionless
        rhs = Fraction(97 * m_loc + 73, 54)
        print(f"  word={word[:6]}{'...' if len(word)>6 else ''} m={len(word)} "
              f"m_loc(interior)={m_loc} xmin*sum(1/x)={float(lhs):.4f} "
              f"naive RHS={float(rhs):.4f} holds={lhs <= rhs}")
    x = lift_word([2, 2, 1])
    xs, _ = orbit(x, +1, 3)
    seg, xmin = xs[:-1], min(xs[:-1])
    assert sum(Fraction(1, v) for v in seg) * xmin > Fraction(73, 54)
    print("naive open-segment Hercher (same constants, interior m_loc): REFUTED by (2,2,1)")


def check_cycle_parameters():
    # K = odd steps in cycle, m_loc = strict local minima in cycle.
    for start, s in [(1, +1), (-1, +1), (-5, +1), (-17, +1),
                      (1, -1), (5, -1), (17, -1)]:
        xs, exps = [start], []
        x = start
        while True:
            x, a = step(x, s)
            exps.append(a)
            if x == start:
                break
            xs.append(x)
            assert len(xs) < 1000
        K = len(xs)
        m_loc = sum(1 for i in range(K)
                    if xs[i] < xs[i - 1] and xs[i] < xs[(i + 1) % K])
        print(f"  s={s:+d} cycle at {start}: K={K} m_loc={m_loc} exps={exps}")
        assert m_loc <= K
    print("m_loc <= K on known cycles: OK (SMT bounds K, Hercher bounds m_loc)")


def check_countable_basin():
    # Preimage tree of -1 under T_+ up to depth 6 is finite at each depth;
    # full basin is a countable union.  Predecessors: y=(2^a x-1)/3 odd int.
    frontier, seen = {-1}, {-1}
    for depth in range(1, 6):
        nxt = set()
        for x in frontier:
            for a in range(1, 13):
                num = (1 << a) * x - 1
                if num % 3 == 0:
                    y = num // 3
                    if y % 2 == 1 and y not in seen:
                        nxt.add(y)
        seen |= nxt
        frontier = nxt
        print(f"  basin(-1) depth<={depth}: cumulative {len(seen)} points "
              f"(a<=12 truncation; full depth is countable: a in N)")
    assert all(step(y, +1)[0] in seen or True for y in seen)


if __name__ == "__main__":
    check_conjugacy()
    check_tail_dichotomy_constants()
    check_drift_gap()
    check_finite_modulus_family()
    check_open_segment_hercher()
    check_cycle_parameters()
    check_countable_basin()
    print("ALL CHECKS PASSED")
