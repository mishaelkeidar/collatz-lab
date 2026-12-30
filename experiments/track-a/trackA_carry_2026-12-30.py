#!/usr/bin/env python3
"""
Track A (2026-12-30): binary carry constraints for 3x +/- 1 = x + 2x +/- 1.

Exact integer arithmetic only (floats appear only in the clearly-labelled
one-step-potential sign check, where the inequalities are also verified
by exact integer comparisons).

Definitions (see reports/track-a/trackA_carry_2026-12-30.md for proofs):
  x odd positive, bits b_i, b_0 = 1, b_i = 0 for large i.
  Simultaneous addition x + 2x + eps (eps = +1 Collatz, eps = -1 control):
    c_0 = 0
    t_i = b_i + b_{i-1} + eps*[i=0] + c_i      (b_{-1} := 0)
    d_i = t_i mod 2                            (bits of 3x+eps)
    c_{i+1} = (t_i - d_i)/2                    (carry into column i+1)
  For eps=+1: c_1 = c_2 = 1.  For eps=-1: c_1 = 0, c_i in {0,1} for i>=1.
  C(x) = sum_{i>=1} c_i,  s(x) = popcount(x),  a = v2(3x+eps).
"""
from collections import defaultdict
from itertools import product


def carries(x, eps=+1, N=40):
    """Return (c, d) lists indexed 0..N (c[N] is carry into column N)."""
    c = [0] * (N + 1)
    d = [0] * (N + 1)
    for i in range(N):
        b_i = (x >> i) & 1
        b_prev = (x >> (i - 1)) & 1 if i >= 1 else 0
        t = b_i + b_prev + (eps if i == 0 else 0) + c[i]
        d[i] = t & 1
        c[i + 1] = (t - d[i]) // 2
    return c, d


def carry_str(x, eps=+1, N=16):
    c, _ = carries(x, eps, N)
    return "".join(str(v) for v in c[1:N + 1])


def total_carry(x, eps=+1):
    N = x.bit_length() + 6
    c, _ = carries(x, eps, N)
    assert c[N] == 0 and c[N - 1] == 0
    return sum(c[1:])


def accel(x, eps=+1):
    y = 3 * x + eps
    a = 0
    while y % 2 == 0:
        y //= 2
        a += 1
    return a, y


def s(x):
    return bin(x).count("1")


def first_run(c):
    """Length of first run of c[1], c[2], ... (c indexed from 0)."""
    v, L, i = c[1], 0, 1
    while i < len(c) and c[i] == v:
        L += 1
        i += 1
    return L


def check_no_isolated(c, upto):
    """No 010 and no 101 among c[1..upto]."""
    for i in range(1, upto - 1):
        trip = (c[i], c[i + 1], c[i + 2])
        assert trip not in ((0, 1, 0), (1, 0, 1)), (i, trip)


# ---------------------------------------------------------------- plus sign
def test_plus(limit=200_000):
    for x in range(1, limit, 2):
        N = x.bit_length() + 8
        c, d = carries(x, +1, N)
        a, tx = accel(x, +1)
        # output bits really are 3x+1
        assert sum(d[i] << i for i in range(N)) == 3 * x + 1
        # forced initial carries, binary carries, eventual 0
        assert c[0] == 0 and c[1] == 1 and c[2] == 1
        assert all(v in (0, 1) for v in c)
        assert c[N] == 0 and c[N - 1] == 0
        check_no_isolated(c, N - 2)
        # recurrence form for i>=1: c_{i+1} = majority(b_i, b_{i-1}, c_i)
        for i in range(1, N - 1):
            b_i, b_prev = (x >> i) & 1, (x >> (i - 1)) & 1
            assert c[i + 1] == (1 if b_i + b_prev + c[i] >= 2 else 0)
            assert d[i] == (b_i ^ b_prev ^ c[i])
        # threshold formula c_i = floor((3*(x mod 2^i)+1)/2^i) - b_{i-1}
        for i in range(1, N - 1):
            assert c[i] == (3 * (x % (1 << i)) + 1) // (1 << i) - ((x >> (i - 1)) & 1)
        # first carry run vs exponent a
        L1 = first_run(c)
        if a % 2 == 0:
            assert L1 == a, (x, a, L1)
        else:
            assert L1 >= a + 2, (x, a, L1)
        assert c[3] == (0 if a == 2 else 1)
        # popcount / carry-sum identity and bounds
        C = sum(c[1:])
        assert s(tx) == 2 * s(x) + 1 - C
        assert 2 <= C <= 2 * s(x)
        assert C <= x.bit_length() + 1
        assert C >= a  # since C >= L1 >= a
        # first-moment identity: M(3x+1) = 2M(x) + s(x) - P + 2C,
        # M = sum i*b_i, P = sum i*c_i
        M = sum(i for i in range(N) if (x >> i) & 1)
        P = sum(i * c[i] for i in range(N))
        M3 = sum(i for i in range(N) if d[i])
        assert M3 == 2 * M + s(x) - P + 2 * C
    print(f"plus: all checks pass for odd x < {limit}")


# --------------------------------------------------------------- minus sign
def test_minus(limit=200_000):
    for x in range(1, limit, 2):
        N = x.bit_length() + 8
        c, d = carries(x, -1, N)
        a, tx = accel(x, -1)
        assert sum(d[i] << i for i in range(N)) == 3 * x - 1
        assert c[0] == 0 and c[1] == 0
        assert all(v in (0, 1) for v in c[1:])
        assert c[N] == 0 and c[N - 1] == 0
        check_no_isolated(c, N - 2)  # initial 0-run may have length 1
        for i in range(1, N - 1):
            assert c[i] == (3 * (x % (1 << i)) - 1) // (1 << i) - ((x >> (i - 1)) & 1)
        C = sum(c[1:])
        assert s(tx) == 2 * s(x) - 1 - C
    # sign-specific claims that FAIL for 3n-1 (controls):
    # C >= a and c1=c2=1 are false: x=1 (a=1,C=0), x=5 (a=1,C=0)
    assert accel(1, -1) == (1, 1) and total_carry(1, -1) == 0
    assert accel(5, -1) == (1, 7) and total_carry(5, -1) == 0
    print(f"minus: all checks pass for odd x < {limit}; C>=a fails (x=1,5)")


# ------------------------------------------- sufficiency: build x from runs
def construct_from_runs(run_lengths):
    """
    run_lengths: lengths (>=2) of the finite runs of c_1,c_2,...,
    alternating 1,0,1,0,... starting and ending with a 1-run
    (odd number of runs); after them c is 0 forever.
    Returns odd x whose carry sequence is exactly the prescribed one.
    Construction (proof in .md): each run starts in state b_{i-1}=c_i;
    inside a run of value v and length L set b_j=v except the last two
    positions of the run, where b_j=1-v (the second of these flips c).
    """
    assert all(L >= 2 for L in run_lengths) and len(run_lengths) % 2 == 1
    total = sum(run_lengths)
    b = [0] * (total + 4)  # b[0]=1 set below; b[j] for j>=1 by runs
    b[0] = 1
    i = 1  # start index (in c) of current run
    for r, L in enumerate(run_lengths):
        v = 1 if r % 2 == 0 else 0
        for j in range(i, i + L):
            b[j] = v if j <= i + L - 3 else 1 - v
        i += L
    # final infinite 0-run: b_j = 0 for j >= i (already 0)
    x = sum(bit << j for j, bit in enumerate(b))
    # prescribed c
    prescribed = []
    for r, L in enumerate(run_lengths):
        prescribed += [1 if r % 2 == 0 else 0] * L
    prescribed += [0] * 6
    c, _ = carries(x, +1, len(prescribed) + 2)
    assert c[1:len(prescribed) + 1] == prescribed, (run_lengths, x)
    assert x % 2 == 1
    return x


def test_construction():
    count = 0
    # all run-length tuples with 1, 3 or 5 finite runs (last finite run
    # is a 1-run, then 0 forever), lengths 2..4
    for nruns in (1, 3, 5):
        for runs in product(range(2, 5), repeat=nruns):
            construct_from_runs(list(runs))
            count += 1
    print(f"construction: {count} prescribed run patterns realised exactly")


# ------------------------------------------------------- prefix counting
def test_prefix_counts():
    fib = [0, 1]
    for _ in range(20):
        fib.append(fib[-1] + fib[-2])
    for N in range(2, 17):
        seen = set()
        for x in range(1, 1 << N, 2):  # c_1..c_N depends only on b_0..b_{N-1}
            c, _ = carries(x, +1, N + 1)
            seen.add(tuple(c[1:N + 1]))
        assert len(seen) == fib[N], (N, len(seen), fib[N])
    print("prefix counts: #{c_1..c_N} = Fib(N) for N=2..16 "
          "(vs 2^(N-1) odd residues mod 2^N)")


# ---------------------------------------------------------- counterexamples
def test_counterexamples():
    # same full carry sequence, different exponent and successor
    assert carry_str(5, N=20) == carry_str(7, N=20) == "1111" + "0" * 16
    assert accel(5) == (4, 1) and accel(7) == (1, 11)
    # same exponent, different carry sequence
    assert accel(3)[0] == accel(11)[0] == 1
    assert carry_str(3, N=12) != carry_str(11, N=12)
    # same carry sequence AND same exponent, different successor carry
    assert carry_str(1, N=20) == carry_str(9, N=20)
    assert accel(1) == (2, 1) and accel(9) == (2, 7)
    assert carry_str(1, N=12) != carry_str(7, N=12)
    # adding a far isolated bit never changes c or a (infinite fibres)
    for x in [1, 3, 5, 7, 27, 101]:
        for K in range(x.bit_length() + 3, x.bit_length() + 12):
            y = x + (1 << K)
            assert carry_str(y, N=K + 6)[:K + 4] == carry_str(x, N=K + 6)[:K + 4]
            assert total_carry(y) == total_carry(x)
            assert accel(y)[0] == accel(x)[0]
    # minus control: same c (=0), same a, different successor
    assert total_carry(1, -1) == total_carry(5, -1) == 0
    assert accel(1, -1) == (1, 1) and accel(5, -1) == (1, 7)
    # carry sequence depends on decomposition/order: x=7 simultaneous
    # c = 11110...; sequential (x+2x) then +1 gives different carries.
    x = 7
    c_seq = [0] * 8  # carries of x + 2x
    for i in range(7):
        t = ((x >> i) & 1) + (((x >> (i - 1)) & 1) if i else 0) + c_seq[i]
        c_seq[i + 1] = t // 2
    assert carry_str(7, N=6) == "111100"
    assert "".join(map(str, c_seq[1:7])) == "011100"
    print("counterexamples: 5/7 same c diff a; 3/11 same a diff c; "
          "1/9 same c+a diff successor; high-bit fibres; order-dependence")


# ---------------------------------------------- successor-prefix constraints
def test_successor_prefixes():
    # c-prefix 1100 forces a=2.  c'(Tx) prefix of length 8 depends only
    # on b_0..b_9, so enumerating odd x<1024 is exhaustive for prefixes.
    succ_short, succ_long = set(), set()
    all_pref8 = set()
    for x in range(1, 1024, 2):
        c, _ = carries(x, +1, 10)
        cp, _ = carries(accel(x)[1], +1, 10)
        all_pref8.add(tuple(cp[1:9]))
        if tuple(c[1:5]) == (1, 1, 0, 0):
            succ_short.add(tuple(cp[1:9]))
        if tuple(c[1:9]) == (1, 1, 0, 0, 0, 0, 0, 0):
            succ_long.add(tuple(cp[1:9]))
    assert len(all_pref8) == 21  # Fib(8)
    # short c-prefix imposes NO restriction on length-8 successor prefix
    assert succ_short == all_pref8
    # equal-length prefixes DO constrain: 5 successor prefixes impossible
    missing = sorted("".join(map(str, p)) for p in all_pref8 - succ_long)
    assert missing == ["11100000", "11100001", "11100011",
                       "11100110", "11100111"], missing
    print("successor prefixes: c=1100 allows all 21 length-8 c' prefixes; "
          "c=11000000 forbids exactly the 5 with first run exactly 3")


# ------------------------------------------------------------- cycle sums
def test_cycles():
    # plus trivial cycle; minus cycles 1, (5,7), and the 17-cycle
    plus_cycle = [1]
    minus_cycles = [[1], [5, 7], [17, 25, 37, 55, 41, 61, 91]]
    for cyc, eps in [(plus_cycle, +1)] + [(c, -1) for c in minus_cycles]:
        m = len(cyc)
        A = 0
        for j, x in enumerate(cyc):
            a, tx = accel(x, eps)
            assert tx == cyc[(j + 1) % m]
            A += a
        sumC = sum(total_carry(x, eps) for x in cyc)
        sums = sum(s(x) for x in cyc)
        assert sumC == sums + eps * m, (cyc, sumC, sums)
        if eps == +1:
            assert A <= sumC  # from C_j >= a_j; here 2 <= 2
    print("cycles: sum C = sum s + eps*m verified on plus [1] and "
          "minus [1], [5,7], [17,25,37,55,41,61,91]")


# --------------------------------- finite exponent sequences + carries
def test_exponent_sequences():
    # Illustration (prior journal result: every exponent sequence is
    # realised in exactly one odd residue class mod 2^(A+1)).
    # For all length-3 sequences with a_i in 1..4, find the residue by
    # brute force and check the carries satisfy every universal
    # single-step constraint -- so those constraints cannot exclude
    # any exponent sequence.
    checked = 0
    for seq in product(range(1, 5), repeat=3):
        A = sum(seq)
        found = []
        for x in range(1, 1 << (A + 1), 2):
            y, ok = x, True
            for a_want in seq:
                a, y = accel(y)
                if a != a_want:
                    ok = False
                    break
            if ok:
                found.append(x)
        assert len(found) == 1, (seq, found)
        y = found[0]
        for _ in seq:
            c, _ = carries(y, +1, y.bit_length() + 8)
            assert c[1] == c[2] == 1
            check_no_isolated(c, len(c) - 3)
            y = accel(y)[1]
        checked += 1
    print(f"exponent sequences: {checked} length-3 sequences each realised "
          "by exactly one residue mod 2^(A+1), carries automatically legal")


# ------------------------------------------- one-step carry potential fails
def test_carry_potential():
    # phi(x) = log2(x) + w*C(x) cannot strictly decrease at every step
    # for any real w: x=3 (Tx=5, C:3->4) forces w < -log2(5/3);
    # x=11 (Tx=17, C:5->2) forces w > log2(17/11)/3 > 0.  Contradiction.
    # Exact integer form: log2(5/3) > 0 and log2(17/11) > 0.
    assert accel(3) == (1, 5) and total_carry(3) == 3 and total_carry(5) == 4
    assert accel(11) == (1, 17) and total_carry(11) == 5 and total_carry(17) == 2
    assert 5 > 3 and 17 > 11  # both log-ratios positive, dC of opposite sign
    # even simpler: x=51, Tx=77 > x with C unchanged
    assert accel(51) == (1, 77) and total_carry(51) == total_carry(77)
    print("carry potential: log2 x + w*C(x) one-step descent impossible "
          "for every w (x=3 vs x=11; also x=51 with dC=0, Tx>x)")


if __name__ == "__main__":
    test_plus()
    test_minus()
    test_construction()
    test_prefix_counts()
    test_counterexamples()
    test_successor_prefixes()
    test_cycles()
    test_exponent_sequences()
    test_carry_potential()
    print("ALL PASS")
