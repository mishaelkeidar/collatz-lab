#!/usr/bin/env python3
"""
Adversarial attack 2: fingerprint / no forbidden exponent patterns.

Journal claim (status: PROVED in journal, elementary; computationally
checked there for all vectors with A<=12):
  Every exponent vector a=(a_0,...,a_{m-1}), a_i>=1, A=sum a_i, is realized
  by the accelerated map T(x)=(3x+1)/2^{v2(3x+1)} for exactly one odd
  residue class x mod 2^{A+1}; same for the 3x-1 map (same C).
  Affine fingerprint F2=(m,A,C), C=sum_j 3^{m-1-j} 2^{S_j}, S_j=a_0+..+a_{j-1},
  determines F1=(a_i) via a_0=v2(C-3^{m-1}) and recursion.

Attack: exhaustive A<=18 (262,143 vectors; journal had A<=12), uniqueness
by brute force over all odd residues mod 2^{A+1} for A<=16, adversarial
large patterns (all-ones length 200, single a=500, alternating 1/500,
random m=1000). Then attack STRONGER naive variants:
  (i)   same x realizes same pattern for both 3x+1 and 3x-1;
  (ii)  F0=(m,A) determines C / landing value;
  (iii) pattern realizable with x < 2^A;
  (iv)  pattern realizable with landing y < x (descent) for every pattern.
Construction used: x_m=(3^m x +/- C)/2^A odd  <=>  3^m x +/- C = 2^A (mod 2^{A+1}),
so x = (2^A -/+ C) * (3^m)^{-1} mod 2^{A+1}. Verified by direct simulation.
"""
import random
from collections import Counter


def v2(n):
    return (n & -n).bit_length() - 1


def simulate(x, m, sign=+1):
    """Exponents of first m accelerated steps of (3x+sign)/2^a."""
    out = []
    for _ in range(m):
        t = 3 * x + sign
        a = v2(t)
        out.append(a)
        x = t >> a
    return out, x


def affine_C(a):
    m = len(a)
    C, S = 0, 0
    for j in range(m):
        C += 3**(m - 1 - j) * 2**S
        S += a[j]
    return C


def realize(a, sign=+1):
    """Unique odd residue mod 2^{A+1} realizing pattern a for 3x+sign."""
    m, A = len(a), sum(a)
    C = affine_C(a)
    mod = 1 << (A + 1)
    r = ((1 << A) - sign * C) * pow(3, -m, mod) % mod
    return r, C, mod


def reconstruct(C, m):
    """F2 -> F1: a_0 = v2(C - 3^{m-1}), C_tail = (C-3^{m-1})/2^{a_0}, recurse."""
    out = []
    while m > 1:
        a0 = v2(C - 3**(m - 1))
        out.append(a0)
        C = (C - 3**(m - 1)) >> a0
        m -= 1
    # m=1: C=1 always; last exponent not in C -- journal claim needs A too.
    return out


def compositions(A):
    """All compositions of A (tuples of positive ints)."""
    if A == 0:
        yield ()
        return
    for first in range(1, A + 1):
        for rest in compositions(A - first):
            yield (first,) + rest


def main():
    # --- exhaustive attack, A<=18, both signs ---
    total = 0
    same_x_both_signs = 0
    r_ge_2A = 0
    f0_to_C = {}
    f0_collision_example = None
    for A in range(1, 19):
        for a in compositions(A):
            total += 1
            m = len(a)
            r_plus, C, mod = realize(list(a), +1)
            r_minus, C2, _ = realize(list(a), -1)
            assert C == C2 and C % 2 == 1, "C must be odd, sign-independent"
            for r, sign in [(r_plus, +1), (r_minus, -1)]:
                assert r % 2 == 1
                got, y = simulate(r, m, sign)
                assert got == list(a), (a, r, sign, got)
                # same class, larger representative
                got2, _ = simulate(r + mod, m, sign)
                assert got2 == list(a)
                # affine landing formula
                assert (3**m * r + sign * C) == y * (1 << A)
            # F2 -> F1 reconstruction (all but last exponent; A fixes last)
            rec = reconstruct(C, m)
            assert rec == list(a[:-1]), (a, rec)
            assert a[-1] == A - sum(rec)
            if r_plus == r_minus:
                same_x_both_signs += 1
            if r_plus >= (1 << A):
                r_ge_2A += 1
            key = (m, A)
            if key in f0_to_C and f0_to_C[key][1] != C and f0_collision_example is None:
                f0_collision_example = (f0_to_C[key][0], a, f0_to_C[key][1], C)
            f0_to_C.setdefault(key, (a, C))
    print(f"exhaustive A<=18: {total} patterns, both signs, all realized "
          f"exactly as claimed; F2->F1 reconstruction OK (last exponent needs A)")
    print(f"  stronger (i) same x both signs: {same_x_both_signs} of {total} "
          f"(r+ - r- = -2C*3^-m mod 2^(A+1), C odd => never 0)")
    print(f"  stronger (iii) representative r >= 2^A: {r_ge_2A} of {total} "
          f"({r_ge_2A/total:.4f}); those patterns have NO realization with x<2^A, "
          f"e.g. all-ones A: r=2^(A+1)-1")
    print(f"  stronger (ii) F0 collision example: patterns {f0_collision_example[0]} "
          f"and {f0_collision_example[1]} share (m,A) but C={f0_collision_example[2]} "
          f"vs C={f0_collision_example[3]}")

    # --- uniqueness brute force: all odd residues mod 2^{A+1}, A<=16 ---
    for A in range(1, 17):
        mod = 1 << (A + 1)
        seen = Counter()
        overshoot = 0
        for r in range(1, mod, 2):
            x, cum, pat = r, 0, []
            while cum < A:
                t = 3 * x + 1
                a = v2(t)
                pat.append(a)
                cum += a
                x = t >> a
            if cum == A:
                seen[tuple(pat)] += 1
            else:
                overshoot += 1
        n_pat = 1 << (A - 1)
        assert len(seen) == n_pat and all(v == 1 for v in seen.values()), A
        assert overshoot == (1 << A) - n_pat
    print("uniqueness brute force A<=16: each of 2^(A-1) patterns hit by exactly "
          "1 of 2^A odd residues; other half overshoot A (partial sum jumps over)")

    # --- adversarial large patterns ---
    rng = random.Random(20261229)
    tests = {
        "all-ones m=200": [1] * 200,
        "single a=500": [500],
        "alternating 1,500 x20": [1, 500] * 20,
        "decreasing 100..1": list(range(100, 0, -1)),
        "random m=1000 (geom-like)": [1 + int(rng.expovariate(0.6931)) for _ in range(1000)],
        "random m=200, a in 1..50": [rng.randint(1, 50) for _ in range(200)],
    }
    for name, a in tests.items():
        for sign in (+1, -1):
            r, C, mod = realize(a, sign)
            got, y = simulate(r, len(a), sign)
            assert got == a, name
            if sign == +1:
                r_plus, y_plus = r, y
        print(f"  large pattern OK: {name}: m={len(a)} A={sum(a)} "
              f"r(+1) has {r_plus.bit_length()} bits, landing y(+1) has {y_plus.bit_length()} bits")

    # --- stronger (iv): descent for every pattern? all-ones always ascends ---
    a = [1] * 60
    r, C, mod = realize(a, +1)
    got, y = simulate(r, 60, +1)
    print(f"stronger (iv) descent: all-ones m=60 realized by x=2^61-1={r}, "
          f"landing y={y} > x (ratio {y/r:.4f} ~= (3/2)^60={(1.5)**60:.4f}); "
          f"no realization of this pattern descends, since y=(3^60 x+C)/2^60 > x for all x>0")
    # general: pattern descends for some x iff 3^m < 2^A (then large x descends);
    # if 3^m >= 2^A every realization ascends. Count such patterns A<=18.
    asc = sum(1 for A in range(1, 19) for a in compositions(A)
              if 3**len(a) >= 2**A)
    print(f"  patterns A<=18 with 3^m>=2^A (every realization ascends): {asc} of {total}")


if __name__ == "__main__":
    main()
