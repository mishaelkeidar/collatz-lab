#!/usr/bin/env python3
"""Track C 2026-12-30: two-point signature checks (exact integer arithmetic).

Checks:
1. Finite growth/descent segments between local minima with prescribed
   exponent patterns, realized in a residue class and shifted above 2^71.
   Both signs 3x+1 and 3x-1 for the growth pattern.
2. Consecutive local minima with large growth (pattern 1^20,2).
3. Near-alpha signatures from below (19/12) and above (8/5), repeated.
4. Cycles: positive 3x+1 {1}; 3x-1 {1},{5,7},17-cycle; negative 3x+1
   {-1},{-5,-7},-17-cycle. Sign of A/m - log2(3) on return.
5. Crash example: a huge local minimum can fall back to ~2^71 in one block.
"""
import math
from fractions import Fraction

ALPHA = math.log2(3)

def v2(n):
    assert n != 0
    n = abs(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c

def step(x, sign=+1):
    y = 3 * x + sign
    a = v2(y)
    return y // (2 ** a), a

def simulate(x, m, sign=+1):
    xs, exps = [x], []
    for _ in range(m):
        x, a = step(x, sign)
        xs.append(x)
        exps.append(a)
    return xs, exps

def realize(pattern, sign=+1):
    """Find residue class mod 2^(A+1) realizing exponent pattern (forward lifting)."""
    r, mod = 1, 2  # odd
    S = 0
    for i, a in enumerate(pattern):
        found = []
        for t in range(2 ** a):
            cand = r + t * mod
            _, exps = simulate(cand, i + 1, sign)
            if exps == pattern[: i + 1]:
                found.append(cand)
        assert len(found) == 1, (pattern, i, found)
        r = found[0]
        S += a
        mod = 2 ** (S + 1)
        r %= mod
    return r, mod

def segment_C(pattern):
    m = len(pattern)
    C, S = 0, 0
    for j, a in enumerate(pattern):
        C += 3 ** (m - 1 - j) * 2 ** S
        S += a
    return C

def check_segment(name, pattern, sign=+1, shift_bits=80):
    """Embed pattern between outside exponents [2] and [1] so both endpoints
    are local minima; shift representative above 2^shift_bits."""
    ext = [2] + pattern + [1]
    r, mod = realize(ext, sign)
    x_start = r + ((2 ** shift_bits) // mod + 1) * mod
    xs, exps = simulate(x_start, len(ext), sign)
    assert exps == ext, (name, exps, ext)
    x0, xm = xs[1], xs[1 + len(pattern)]
    # endpoints are local minima (for positive orbits)
    assert xs[0] > x0 < xs[2], name
    assert xs[len(pattern)] > xm < xs[len(pattern) + 2], name
    m, A = len(pattern), sum(pattern)
    C = segment_C(pattern)
    # exact affine identity: 2^A xm - 3^m x0 = sign*C
    assert 2 ** A * xm - 3 ** m * x0 == sign * C, name
    # interior local minima count (within segment, excluding endpoints)
    seg = xs[1 : 2 + len(pattern)]
    interior_min = sum(1 for i in range(1, len(seg) - 1)
                       if seg[i] < seg[i - 1] and seg[i] < seg[i + 1])
    ratio = xm / x0
    # E = sum log2(1+sign/(3x_i)); computed directly (the identity
    # A-m*alpha = log2(x0/xm)+E suffers float cancellation at this height)
    E = sum(math.log1p(sign / (3 * v)) for v in seg[:-1]) / math.log(2)
    print(f"{name}: sign={sign:+d} m={m} A={A} A/m={A/m:.6f} "
          f"A/m-alpha={A/m-ALPHA:+.6f} log2(x0)={math.log2(x0):.1f} "
          f"xm/x0={ratio:.6f} log2(ratio)/m={math.log2(ratio)/m:+.6f} "
          f"E={E:+.3e} interior_local_minima={interior_min}")
    return dict(m=m, A=A, x0=x0, xm=xm, ratio=ratio, E=E,
                interior=interior_min)

print("== finite segments between local minima, x0 > 2^71 ==")
g = check_segment("growth (1,1,2)^12", [1, 1, 2] * 12, +1)
assert g["x0"] > 2 ** 71 and g["ratio"] > 500 and g["interior"] == 11
g2 = check_segment("growth (1,1,2)^12, 3n-1", [1, 1, 2] * 12, -1)
assert g2["ratio"] > 500  # same finite signature, opposite sign: sign-blind
c = check_segment("consecutive minima (1^20,2)", [1] * 20 + [2], +1)
assert c["interior"] == 0 and c["ratio"] > 2000
below = check_segment("below-alpha block 19/12 x10",
                      [1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2] * 10, +1)
assert abs(below["A"] / below["m"] - 19 / 12) < 1e-12 and below["ratio"] > 1.1
above = check_segment("above-alpha block 8/5 x20", [1, 1, 2, 2, 2] * 20, +1)
assert abs(above["A"] / above["m"] - 8 / 5) < 1e-12 and above["ratio"] < 0.4
# E has the sign of the map and is tiny at this height
assert g["E"] > 0 and g2["E"] < 0 and abs(g["E"]) < 1e-20

print("\n== return segments (cycles): sign of A/m - alpha ==")
def cycle(name, x, sign):
    xs, exps = [x], []
    y = x
    while True:
        y, a = step(y, sign)
        exps.append(a)
        if y == x:
            break
        xs.append(y)
        assert len(xs) < 100
    m, A = len(exps), sum(exps)
    print(f"{name}: cycle={xs} m={m} A={A} A/m={A/m:.6f} "
          f"A/m-alpha={A/m-ALPHA:+.6f} exps={exps}")
    return m, A

assert cycle("3n+1 positive", 1, +1) == (1, 2)
assert cycle("3n-1", 1, -1) == (1, 1)
assert cycle("3n-1", 5, -1) == (2, 3)
m17, A17 = cycle("3n-1", 17, -1)
assert (m17, A17) == (7, 11)
assert cycle("3n+1 negative", -1, +1) == (1, 1)
assert cycle("3n+1 negative", -5, +1) == (2, 3)
assert cycle("3n+1 negative", -17, +1) == (7, 11)
# descent-below-start fails in 3n-1 at x=5 and in |.| for negative -5:
xs, _ = simulate(5, 50, -1)
assert min(xs) == 5
xs, _ = simulate(-5, 50, +1)
assert min(abs(v) for v in xs) == 5
print("descent-below-start fails: 3n-1 orbit of 5 never < 5; "
      "3n+1 orbit of -5 never |.| < 5")

print("\n== crash: huge minimum falls to ~2^71 in one block ==")
X0 = 2 ** 71
a_ = (2 ** 200 * (X0 + 3) + 1) // 3
assert 3 * a_ == 2 ** 200 * (X0 + 3) + 1 and a_ % 2 == 1
n = 2 * a_ - 1
xs, exps = simulate(n, 2, +1)
print(f"n+1 in (2^270,2^271): {2**270 < n+1 < 2**271}, exps={exps}, "
      f"next odd={xs[1]} = 2^71+3: {xs[1] == X0 + 3}")
# one accelerated step drops log2-height from ~271 to ~71
assert exps[0] == 201 and xs[1] == X0 + 3

print("\nALL CHECKS PASSED")
