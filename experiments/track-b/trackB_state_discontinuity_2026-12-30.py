#!/usr/bin/env python3
"""State-discontinuity certificates: exact checks (30 Dec 2026, Track B).

Checks, in exact integer arithmetic only:
 1. Forbidden state (ell>=2 below 2*x0+1): merging predecessor < x0.
 2. Periodic ell=1 state W=(2): fixed point xi=-5, v2(n+5) drops by 3
    per block; exact finite run length.  3n-1 control: xi=+5, cycle {5,7}.
 3. Allowed state S* (x0=n, k=2, ell=1, n=3 mod 4): for every tested
    horizon H a positive realization n0=2^(3H+4)-5 (>2^71 for H>=23)
    survives H+1 blocks k=2, ell=1, strictly increasing, never below x0.
    Hence no uniform finite-horizon / finite-tree certificate exists.
 4. Same abstract state, opposite finite futures: cylinder lifts of the
    word (1,2)^H (survival, endpoint > start) and of (1,2)+(2,)*30
    (descent below start), in both signs 3n+1 and 3n-1.
No proof of Collatz is claimed; this verifies the anti-certificate
constructions and the two positive certificate types.
"""
from fractions import Fraction


def v2(n):
    assert n != 0
    n = abs(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def accel(x, eps=+1):
    """Accelerated map T_eps(x)=(3x+eps)/2^a; returns (next, a)."""
    y = 3 * x + eps
    a = v2(y)
    return y // (2 ** a), a


def block(n):
    """Hercher block for 3n+1: n+1=2^k*a (a odd), ell=v2(3^k*a-1),
    next local minimum n'=(3^k*a-1)/2^ell. Returns (k, a, ell, n')."""
    assert n % 2 == 1 and n != -1
    k = v2(n + 1)
    a = (n + 1) // (2 ** k)
    ell = v2(3 ** k * a - 1)
    return k, a, ell, (3 ** k * a - 1) // (2 ** ell)


# ---------------------------------------------------------------- 1
def check_forbidden_state():
    """ell>=2, n<2*x0+1  =>  merging predecessor q<x0 (sign-sensitive)."""
    cnt = 0
    for n in range(3, 200001, 2):
        k, a, ell, nxt = block(n)
        if ell < 2:
            continue
        cnt += 1
        if k >= 2:
            q = (n - 1) // 2
            assert q % 2 == 1 and q < n
            kq, aq, ellq, nq = block(q)
            # q has parameters (k-1, a, 1) and lands one accel step
            # above n's landing point, then merges into it.
            assert (kq, aq, ellq) == (k - 1, a, 1)
            mid, e = accel(nq)
            assert mid == nxt and e == ell - 1
            # threshold arithmetic: n<2*x0+1 => q=(n-1)/2 < x0
            assert 2 * q + 1 == n
        else:  # k == 1, ell >= 2: p=(n-1)/4 merges in one accel step
            assert (n - 1) % 4 == 0
            p = (n - 1) // 4
            assert p % 2 == 1
            assert accel(p)[0] == nxt
            assert 4 * p + 1 == n  # n<2*x0+1 is weaker than n>=4*x0+1
    print(f"[1] forbidden-state merging predecessor verified on {cnt} "
          f"odd n<200000 with ell>=2")
    return cnt


# ---------------------------------------------------------------- 2
def check_periodic_state():
    # W=(2), ell=1: f(n)=(9n+5)/8, fixed point xi=-5 (3n+1).
    assert Fraction(9 * (-5) + 5, 8) == -5
    for M in range(4, 80):
        n = 2 ** M - 5
        run = 0
        while True:
            k, a, ell, nxt = block(n)
            if (k, ell) != (2, 1):
                break
            assert nxt * 8 == 9 * n + 5
            assert v2(nxt + 5) == v2(n + 5) - 3  # depletion
            n = nxt
            run += 1
        assert run == (M - 4) // 3 + 1, (M, run)
    # Negative cycle {-5,-7} is exactly k=2, ell=1 forever: n=xi.
    assert block(-5) == (2, -1, 1, -5)  # -5 -> -7 -> -5, lands on itself
    print("[2] periodic W=(2): xi=-5, v2(n+5) drops 3/block, "
          "run(2^M-5)=floor((M-4)/3)+1 for M=4..79; {-5,-7} sits at xi")

    # 3n-1 control: exponents (1,2) on {5,7}; affine map (9n-5)/8, xi=+5.
    assert accel(5, -1) == (7, 1) and accel(7, -1) == (5, 2)
    assert Fraction(9 * 5 - 5, 8) == 5
    for M in range(4, 60):
        n = 2 ** M + 5
        run = 0
        while True:
            n1, a1 = accel(n, -1)
            n2, a2 = accel(n1, -1)
            if (a1, a2) != (1, 2):
                break
            assert v2(n2 - 5) == v2(n - 5) - 3
            n = n2
            run += 1
        assert run == (M - 4) // 3 + 1, (M, run)
    print("    3n-1 control: xi=+5 is a positive cycle {5,7}; "
          "run(2^M+5)=floor((M-4)/3)+1 -- certificate fails by sign")


# ---------------------------------------------------------------- 3
def check_allowed_state_survival():
    """S*: x0=n0, k1=2, ell1=1, n0=3 mod 4, n0<2*x0+1 trivially.
    For each H, n0=2^(3H+4)-5 survives H+1 such blocks, increasing."""
    for H in (0, 1, 2, 5, 10, 23, 50, 100, 200):
        n0 = 2 ** (3 * H + 4) - 5
        assert n0 % 4 == 3
        if H >= 23:
            assert n0 > 2 ** 71  # above cited verification threshold
        n = n0
        for _ in range(H + 1):
            k, a, ell, nxt = block(n)
            assert (k, ell) == (2, 1)
            assert a % 4 == 3
            assert nxt * 8 > 9 * n          # growth > 9/8 per block
            assert nxt > n >= n0            # never below x0=n0
            n = nxt
        print(f"[3] H={H:3d}: n0=2^{3*H+4}-5 survives {H+1} blocks "
              f"(k=2,ell=1), strictly increasing, min=x0")


# ---------------------------------------------------------------- 4
def cylinder_lift(word, eps, min_value):
    """Positive odd x>min_value realising exponent word under T_eps.
    Solve 3^m x + eps*C = 2^A (mod 2^(A+1)) for x, then lift by
    multiples of 2^(A+1) (residue stability). Verified by simulation."""
    m = len(word)
    A = sum(word)
    # C = sum_j 3^(m-1-j) 2^(S_j), S_j partial sums before step j
    C, S = 0, 0
    for j, aj in enumerate(word):
        C += 3 ** (m - 1 - j) * 2 ** S
        S += aj
    mod = 2 ** (A + 1)
    inv3m = pow(3 ** m, -1, mod)
    r = (inv3m * (2 ** A - eps * C)) % mod
    assert r % 2 == 1
    x = r
    while x <= min_value:
        x += mod
    # verify word and endpoint identity exactly
    y = x
    for aj in word:
        y, a = accel(y, eps)
        assert a == aj, (word, eps, x)
    assert 2 ** A * y - 3 ** m * x == eps * C
    return x, y


def check_same_state_opposite_futures():
    for eps in (+1, -1):
        # Survival future: (1,2)^40 -- first block is S* (k=2, ell=1
        # for eps=+1), endpoint far above start, never below start.
        word_up = [1, 2] * 40
        x, y = cylinder_lift(word_up, eps, 2 ** 71)
        assert y > x
        yy, mn = x, x
        for _ in word_up:
            yy, _ = accel(yy, eps)
            mn = min(mn, yy)
        assert mn == x  # never below start along the whole segment
        if eps == +1:
            assert block(x)[:3:2] == (2, 1) and x % 4 == 3
        # Descent future from the same abstract first block:
        # (1,2) then thirty 2's -- endpoint below start.
        word_dn = [1, 2] + [2] * 30
        x2, y2 = cylinder_lift(word_dn, eps, 2 ** 71)
        assert y2 < x2
        if eps == +1:
            assert block(x2)[:3:2] == (2, 1) and x2 % 4 == 3
        print(f"[4] eps={eps:+d}: same first block (1,2), x>2^71: "
              f"survival lift endpoint/start>1 (min=start), "
              f"descent lift endpoint<start -- both signs")


def check_odd_modulus_does_not_help():
    """CRT: survival lift of (1,2)^40 also meeting a prescribed odd
    residue condition x = 5 (mod 1001), x>2^71, min along segment = x.
    Finite odd-modulus data cannot rescue a finite-prefix certificate."""
    word = [1, 2] * 40
    x, _ = cylinder_lift(word, +1, 2 ** 71)
    A = sum(word)
    mod2 = 2 ** (A + 1)
    M, target = 1001, 5
    t = ((target - x) * pow(mod2, -1, M)) % M
    x2 = x + t * mod2
    assert x2 % M == target and x2 > 2 ** 71
    y, mn = x2, x2
    for aj in word:
        y, a = accel(y, +1)
        assert a == aj
        mn = min(mn, y)
    assert mn == x2 and y > x2
    print("[5] CRT lift: (1,2)^40 survival with x=5 mod 1001, "
          "x>2^71, min=start -- odd modulus adds nothing")


if __name__ == "__main__":
    check_forbidden_state()
    check_periodic_state()
    check_allowed_state_survival()
    check_same_state_opposite_futures()
    check_odd_modulus_does_not_help()
    print("ALL CHECKS PASSED")
