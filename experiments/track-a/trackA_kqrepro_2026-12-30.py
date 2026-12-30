#!/usr/bin/env python3
"""
Independent reproduction of the K=q residue-tracking exhaustion
(reports/track-a/trackA_kq_2026-12-30.md), written from the claim statement only;
the original script was not read.

Claim under test (modulo cited inputs): in a hypothetical cycle with
m_loc = 92 local minima and K = q odd steps, let b0 be the smallest
local minimum and b1, b2 its successors.  Then
  (i)   T(b0) * X0 in [0.488391, 0.630490]   (X0 = 2^71; upper end
        rounded UP here -- the report's 0.630489 is rounded down,
        see audit section 2),
  (ii)  x_{b1} >= 75.43  and  x_{b2} >= 119.56,
        where x_n = log2(n+1) (safe rational weakenings of the
        counting thresholds T2 ~ 75.4369, T3 ~ 119.5675, verified
        exactly below),
and no odd b0 satisfies (i)+(ii) simultaneously, where b1, b2 are
obtained from b0 by the exact block transition.  Exhaustion of the
residue-class search below therefore refutes K = q modulo the cited
inputs (verification below X0, counting lemma, S identity inputs).

Method (different from the original as described): level-order BFS
and, separately, recursive DFS over residue classes b0 = r mod 2^M.
A class is pruned only by an exact rational inequality:
  * no member of the class lies in the b0-interval forced by the
    T-window (via f(k)/(n+1) < T(n) <= f(k)/n, f(k)=3(1-(2/3)^k));
  * the exact upper endpoint of the b_j interval (affine image of
    the extreme members) lies below the threshold 2^t;
  * l_j is undetermined but already l_j >= P-k_j forces b_{j+1}
    below threshold;
  * growth bound x_{j+1} < D x_j (D=317/200 > log2 3) forces
    b_{j+1} below threshold when k_j is undetermined;
  * the class has <= 32 members in the forced interval and every
    member fails an exact check (thresholds by integer powers,
    T(b0) by exact Fraction sum);
  * boundary decision: if the whole (k_j, l_j) sequence is
    determined by the residue, every b_j is an increasing affine
    function of b0 on the class.  Let b* be the largest member
    whose T-window membership is guaranteed
    (b* in [f(k0)/thi, f(k0)/tlo - 1]).  Members above b* lie in an
    interval of width 1 (checked exactly, at most one); members
    at or below b* have b_j <= b_j(b*) for every j.  So if b*
    fails a threshold and the members above fail exact checks,
    the class is pruned; if b* passes everything it is a concrete
    survivor.  (Without this, straddling classes would have to be
    split to depth ~70 -- this is the load-bearing pruning.)
A survivor is declared only for a concrete b0 passing exact checks.
Otherwise the class is split into its two children mod 2^{M+1}.
All load-bearing arithmetic is exact (int / Fraction).  No floats
except in random-test generation.
"""
from collections import Counter, deque
from fractions import Fraction
import random
import sys
import time

sys.setrecursionlimit(10000)

X0 = 1 << 71
Q = 205632218873398596256          # q, forced K value (input)
P_NUM = 325919355854421968365      # p, with A = p when K = q (input)
D = Fraction(317, 200)             # > log2(3), checked exactly
M_LOC = 92

# Safe T-window (see audit): T(b0) in [TLO, THI].
TLO = Fraction(488391, 10**6) / X0
THI = Fraction(630490, 10**6) / X0
# Safe rational thresholds (verified < q/G_r exactly below).
T2 = Fraction(7543, 100)           # 75.43  < T2_true ~ 75.4369
T3 = Fraction(11956, 100)          # 119.56 < T3_true ~ 119.5675
T4 = Fraction(18951, 100)          # 189.51 < T4_true ~ 189.5144
ENUM_CAP = 32


def v2(n):
    """2-adic valuation of a positive integer."""
    return (n & -n).bit_length() - 1


def block_step(n):
    """Exact block transition from odd local minimum n.
    Returns (k, l, next_min): k = v2(n+1) odd steps,
    next = (a*3^k - 1)/2^l with a = (n+1)/2^k, l = v2(a*3^k - 1)."""
    k = v2(n + 1)
    a = (n + 1) >> k
    c = a * pow(3, k) - 1
    l = v2(c)
    return k, l, c >> l


def t_exact(n, k):
    """T(n) = sum of reciprocals of the k odd values in the block."""
    s = Fraction(0)
    x = n
    for _ in range(k):
        assert x % 2 == 1
        s += Fraction(1, x)
        x = (3 * x + 1) // 2
    return s


def f_of_k(k):
    return 3 * (1 - Fraction(2, 3) ** k)


def ge_pow2(y, t):
    """Exact test y >= 2^t for Fraction y > 0, rational t > 0."""
    if y <= 0:
        return False
    fl = t.numerator // t.denominator
    if y >= (1 << (fl + 1)):
        return True            # 2^t < 2^{fl+1} <= y
    if y <= (1 << fl):
        return False           # y <= 2^fl < 2^t (t not an integer here)
    return y ** t.denominator >= (1 << t.numerator)


def ceil_log2_frac(y):
    """Smallest H with y <= 2^H, y a positive Fraction."""
    n, d = y.numerator, y.denominator
    h = n.bit_length() - d.bit_length()
    while Fraction(1 << h) < y if h >= 0 else Fraction(1, 1 << (-h)) < y:
        h += 1
    while h > 0 and Fraction(1 << (h - 1)) >= y:
        h -= 1
    return h


def exact_member_ok(b0, thresholds, tlo, thi):
    """Concrete survivor test: exact thresholds + exact T window."""
    b = b0
    chain = [b0]
    for t in thresholds:
        _, _, b = block_step(b)
        chain.append(b)
        if not ge_pow2(Fraction(b + 1), t):
            return False, chain
    k0 = v2(b0 + 1)
    tv = t_exact(b0, k0)
    return (tlo <= tv <= thi), chain


class Search:
    """Residue-class search. thresholds[j] applies to b_{j+1}."""

    def __init__(self, thresholds, tlo=TLO, thi=THI, enum_cap=ENUM_CAP):
        self.thresholds = thresholds
        self.tlo = tlo
        self.thi = thi
        self.enum_cap = enum_cap
        self.boundary_calls = 0
        self.boundary_splits = 0
        self.nodes = 0
        self.max_m = 0
        self.prunes = Counter()
        self.survivor = None

    def members(self, r, m):
        """(first, last, count) of class members in the forced
        b0-interval, or None if empty."""
        mod = 1 << m
        if (r + 1) % mod != 0:
            k0 = v2(r + 1)                     # k0 < m, determined
            f = f_of_k(k0)
            blo = int(f / self.thi - 1) + 1    # b0 > f/thi - 1
            bhi = int(f / self.tlo)            # b0 <= f/tlo
        else:
            # k0 >= m: f(k0) in [f(m), 3)
            blo = int(f_of_k(m) / self.thi - 1) + 1
            bhi = -int(-Fraction(3) / self.tlo) - 1   # b0 < 3/tlo
        blo = max(blo, X0 + 1)                 # cited verification
        if bhi < blo:
            return None
        first = blo + ((r - blo) % mod)
        if first > bhi:
            return None
        last = first + ((bhi - first) // mod) * mod
        return first, last, (last - first) // mod + 1

    def evaluate(self, r, m):
        """Returns 'prune' / 'split' / 'survivor'."""
        self.nodes += 1
        self.max_m = max(self.max_m, m)
        mem = self.members(r, m)
        if mem is None:
            self.prunes['window_empty'] += 1
            return 'prune'
        first, last, count = mem
        if count <= self.enum_cap:
            b = first
            for _ in range(count):
                ok, _ = exact_member_ok(b, self.thresholds,
                                        self.tlo, self.thi)
                if ok:
                    self.survivor = b
                    return 'survivor'
                b += 1 << m
            self.prunes['enum_exact'] += 1
            return 'prune'
        # Simulate blocks from residue + extreme-member interval.
        lo, hi = Fraction(first), Fraction(last)
        rj, prec = r, m
        for j, t in enumerate(self.thresholds):
            if prec == 0 or (rj + 1) % (1 << prec) == 0:
                # k_j >= prec undetermined; growth-bound prune?
                h = ceil_log2_frac(hi + 1)
                if D * h <= t:
                    self.prunes[f'growth_b{j+1}'] += 1
                    return 'prune'
                return 'split'
            k = v2(rj + 1)
            pk = prec - k                      # >= 1
            a_res = ((rj + 1) >> k) % (1 << pk)
            c = a_res * pow(3, k) - 1
            if c % (1 << pk) == 0:
                # l_j >= pk undetermined; b_{j+1} maximal at l_j = pk
                upper = (Fraction(pow(3, k)) * (hi + 1) / (1 << k)
                         - 1) / (1 << pk)
                if not ge_pow2(upper + 1, t):
                    self.prunes[f'l_large_b{j+1}'] += 1
                    return 'prune'
                return 'split'
            l = v2(c)
            slope = Fraction(pow(3, k), 1 << (k + l))
            shift = slope - Fraction(1, 1 << l)
            lo, hi = slope * lo + shift, slope * hi + shift
            if not ge_pow2(hi + 1, t):
                self.prunes[f'threshold_b{j+1}'] += 1
                return 'prune'
            prec = pk - l
            rj = (c >> l) % (1 << prec) if prec > 0 else 0
        # Whole (k_j, l_j) sequence determined: boundary decision.
        return self.boundary(r, m, first, last)

    def boundary(self, r, m, first, last):
        """Decide a class whose block sequence is residue-determined,
        via the largest guaranteed-T member b* (see module docstring)."""
        self.boundary_calls += 1
        k0 = v2(r + 1)                  # determined: step 0 simulated
        f = f_of_k(k0)
        g_lo = -int(-f / self.thi)      # ceil(f/thi)
        g_hi = int(f / self.tlo - 1)    # floor(f/tlo - 1)
        mod = 1 << m
        top = min(g_hi, last)
        b_star = top - ((top - r) % mod)
        if b_star < max(g_lo, first):
            self.boundary_splits += 1
            return 'split'              # no guaranteed member; refine
        # Members above b*: exact check (width-1 fringe, <= 1 of them
        # in theory; loop is generic regardless).
        b = b_star + mod
        while b <= last:
            ok, _ = exact_member_ok(b, self.thresholds,
                                    self.tlo, self.thi)
            if ok:
                self.survivor = b
                return 'survivor'
            b += mod
        ok, _ = exact_member_ok(b_star, self.thresholds,
                                self.tlo, self.thi)
        if ok:
            self.survivor = b_star
            return 'survivor'
        # b* has T in window guaranteed, so it failed a threshold;
        # every member <= b* fails the same threshold by affine
        # monotonicity of the determined block maps.
        self.prunes['boundary'] += 1
        return 'prune'

    def children(self, r, m):
        kids = [(r, m + 1), (r + (1 << m), m + 1)]

        def potential(kid):
            rr, mm = kid
            return mm if (rr + 1) % (1 << mm) == 0 else v2(rr + 1)
        kids.sort(key=potential, reverse=True)   # large-k0 first
        return kids

    def run_bfs(self):
        queue = deque([(1, 1)])
        while queue:
            r, m = queue.popleft()
            assert m <= 80
            res = self.evaluate(r, m)
            if res == 'survivor':
                return self.survivor
            if res == 'split':
                queue.extend(self.children(r, m))
        return None

    def run_dfs(self):
        def rec(r, m):
            assert m <= 80
            res = self.evaluate(r, m)
            if res == 'survivor':
                return self.survivor
            if res == 'split':
                for rr, mm in self.children(r, m):
                    found = rec(rr, mm)
                    if found is not None:
                        return found
            return None
        return rec(1, 1)


# ---------------------------------------------------------------- audit
def ln_bounds(y, terms):
    """Exact enclosure of ln((1+y)/(1-y)) = 2*sum y^{2n+1}/(2n+1)."""
    s = Fraction(0)
    y2 = y * y
    term = y
    for n in range(terms):
        s += 2 * term / (2 * n + 1)
        term *= y2
    tail = 2 * term / ((2 * terms + 1) * (1 - y2))
    return s, s + tail


def int_nth_root_floor(a, n):
    """floor(a^{1/n}) for positive ints, exact binary search."""
    lo, hi = 1, 1 << (a.bit_length() // n + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if pow(mid, n) <= a:
            lo = mid
        else:
            hi = mid - 1
    return lo


def audit():
    print('== audit: counting thresholds, S window, rounding ==')
    assert (1 << 317) > pow(3, 200)          # D = 317/200 > log2 3
    print('D > log2(3): 2^317 > 3^200  OK')

    def g_r(r):
        return (D ** (M_LOC - r + 1) - 1) / (D - 1) + (r - 1)
    for r, t_safe, t_hi in [(2, T2, Fraction(7544, 100)),
                            (3, T3, Fraction(11957, 100)),
                            (4, T4, Fraction(18952, 100))]:
        thr = Fraction(Q) / g_r(r)
        assert t_safe < thr < t_hi, (r, float(thr))
        print(f'r={r}: q/G_r in ({float(t_safe)}, {float(t_hi)}), '
              f'value ~ {float(thr):.6f}  OK')
    assert 74 < T2 and 74 * D < T3
    print(f'saturation numerics: 74 < {float(T2)}, '
          f'74*D = {float(74 * D)} < {float(T3)}  OK')

    # S enclosure from the identity p/q - delta
    #   = (S/3 - eps)/(q ln 2),  0 < eps < S/(18 X0),
    # with exact ln enclosures (atanh series, rational tail bound).
    ln3_lo, ln3_hi = ln_bounds(Fraction(1, 2), 110)
    ln2_lo, ln2_hi = ln_bounds(Fraction(1, 3), 70)
    delta_lo, delta_hi = ln3_lo / ln2_hi, ln3_hi / ln2_lo
    assert delta_hi - delta_lo < Fraction(1, 10**50)
    gap_lo = Fraction(P_NUM, Q) - delta_hi
    gap_hi = Fraction(P_NUM, Q) - delta_lo
    assert gap_lo > 0
    s_lo = 3 * Q * ln2_lo * gap_lo
    s_hi = 3 * Q * ln2_hi * gap_hi / (1 - Fraction(1, 6 * X0))
    print(f'S*X0 in ({float(s_lo * X0):.17f}, {float(s_hi * X0):.17f})')
    assert Fraction(6304894, 10**7) < s_lo * X0
    assert s_hi * X0 < Fraction(630490, 10**6)
    # The report's upper end 0.630489 is BELOW S*X0: rounding gap.
    assert s_lo * X0 > Fraction(630489, 10**6)
    print('report upper end 0.630489 < S*X0: T(b0)<=S does NOT imply '
          'T(b0)*X0<=0.630489 (tiny rounding gap; safe 0.630490 used)')

    # Remainder bound: sum_{r>=2} T_(r) <= sum 3/n_(r).
    # r=2: x_(2) > 75.43 => n_(2) >= floor(2^{75.43}).
    n2_min = int_nth_root_floor(1 << 7543, 100)
    rem = Fraction(3, n2_min)
    for r in range(3, M_LOC + 1):
        fl = int(Fraction(Q) / g_r(r))
        rem += Fraction(3, (1 << min(fl, 400)) - 1)
    print(f'remainder*X0 <= {float(rem * X0):.6f} '
          f'(report: 0.142098, using weaker 75.4)')
    assert rem * X0 <= Fraction(142098, 10**6)
    tlo_derived = s_lo - rem
    assert tlo_derived >= TLO
    print(f'derived T(b0)*X0 >= {float(tlo_derived * X0):.6f} '
          f'>= 0.488391 used;  <= {float(s_hi * X0):.9f} '
          f'<= 0.630490 used  OK')

    # b0 range from the safe window: 1/thi - 1 < b0 < 3/tlo.
    blo = 1 / THI - 1
    bhi = 3 / TLO
    print(f'b0/X0 in ({float(blo / X0):.6f}, {float(bhi / X0):.6f}); '
          f'bhi < 2^74: {bhi < (1 << 74)}')
    assert X0 < blo and bhi < (1 << 74)
    # Report's printed range [1.586069, 6.142619] vs its own window:
    rep_lo = 1 / (Fraction(630489, 10**6) / X0) - 1
    rep_hi = 3 / (Fraction(488391, 10**6) / X0)
    print(f'from report window: b0/X0 > {float(rep_lo / X0):.9f}, '
          f'< {float(rep_hi / X0):.9f} '
          f'(printed [1.586069, 6.142619]: upper end rounded down '
          f'if {float(rep_hi / X0):.9f} > 6.142619)')
    return s_lo, s_hi, rem


def random_tests():
    print('== random tests: block step, T bounds ==')
    rng = random.Random(20261230)
    for _ in range(3000):
        n = rng.getrandbits(rng.choice([20, 40, 74, 90])) | 1
        if n == 1:
            continue
        k, l, nxt = block_step(n)
        # direct accelerated simulation
        x, kk = n, 0
        while x % 2 == 1:
            x = (3 * x + 1) // 2
            kk += 1
        ll = 0
        while x % 2 == 0:
            x //= 2
            ll += 1
        assert (kk, ll, x) == (k, l, nxt)
        assert nxt % 2 == 1 and l >= 1
        f = f_of_k(k)
        tv = t_exact(n, k)
        assert f / (n + 1) < tv <= f / n
    print('3000 random odd n: block_step == direct simulation; '
          'f(k)/(n+1) < T(n) <= f(k)/n  OK')


def candidates():
    print('== explicit candidates ==')
    b0 = 3 * (1 << 72) - 1                    # a0=3, k0=72, = 6*X0-1
    k0, l0, b1 = block_step(b0)
    k1, l1, b2 = block_step(b1)
    tv = t_exact(b0, k0)
    print(f'a0=3,k0=72: b0=6X0-1, (k0,l0)=({k0},{l0}), '
          f'(k1,l1)=({k1},{l1}), T*X0={float(tv * X0):.6f} in window: '
          f'{TLO <= tv <= THI}, b1 pass: '
          f'{ge_pow2(Fraction(b1 + 1), T2)}, b2 pass: '
          f'{ge_pow2(Fraction(b2 + 1), T3)}')
    assert TLO <= tv <= THI
    assert ge_pow2(Fraction(b1 + 1), T2)
    assert not ge_pow2(Fraction(b2 + 1), T3)

    orig = 12163366909598509301759            # report's lowered survivor
    ok_low, chain = exact_member_ok(orig, [T2 - 3, T3 - 3], TLO, THI)
    ok_main, _ = exact_member_ok(orig, [T2, T3], TLO, THI)
    print(f'report lowered-by-3 survivor: passes lowered exact checks '
          f'with safe window: {ok_low}; passes main: {ok_main}')
    assert ok_low and not ok_main


def run_case(name, thresholds, tlo=TLO, thi=THI, mode='dfs',
             enum_cap=ENUM_CAP):
    s = Search(thresholds, tlo, thi, enum_cap)
    t0 = time.time()
    surv = s.run_bfs() if mode == 'bfs' else s.run_dfs()
    dt = time.time() - t0
    print(f'{name} [{mode}]: nodes={s.nodes}, maxM={s.max_m}, '
          f'prunes={dict(s.prunes)}, boundary_calls={s.boundary_calls}'
          f'/{s.boundary_splits}split, survivor={surv}, {dt:.2f}s')
    if surv is not None:
        ok, chain = exact_member_ok(surv, thresholds, tlo, thi)
        assert ok
        print(f'   survivor verified exactly; chain b0..: {chain}')
    return s, surv


def main():
    audit()
    random_tests()
    candidates()
    print('== main exhaustion and controls ==')
    s_bfs, surv = run_case('MAIN J=2 (75.43/119.56, safe window)',
                           [T2, T3], mode='bfs')
    assert surv is None
    s_dfs, surv = run_case('MAIN J=2', [T2, T3], mode='dfs')
    assert surv is None
    assert s_bfs.nodes == s_dfs.nodes
    print('BFS and DFS node counts agree (same tree, order only)')

    _, surv = run_case('J=3 (+189.51)', [T2, T3, T4])
    assert surv is None
    _, surv = run_case('CONTROL J=1 only', [T2])
    assert surv is not None
    _, surv = run_case('CONTROL thresholds -1.0', [T2 - 1, T3 - 1])
    assert surv is None
    _, surv = run_case('CONTROL thresholds -2.0', [T2 - 2, T3 - 2])
    print(f'   (-2.0 survivor: {surv})')
    _, surv = run_case('CONTROL thresholds -3.0', [T2 - 3, T3 - 3])
    assert surv is not None
    weak_lo = Fraction(4429, 10000) / X0      # old weak window
    _, surv = run_case('CONTROL weak T window [0.4429, 0.630490]',
                       [T2, T3], tlo=weak_lo)
    assert surv is None
    _, surv = run_case('MAIN enum_cap=1 (no enumeration shortcut)',
                       [T2, T3], enum_cap=1)
    assert surv is None
    _, surv = run_case('CONTROL thresholds -1.5',
                       [T2 - Fraction(3, 2), T3 - Fraction(3, 2)])
    assert surv is None
    _, surv = run_case('ADVERSARIAL b2 threshold only (no b1)',
                       [Fraction(0), T3])
    assert surv is None
    for lo, hi, expect_none in [(40, 65, True), (30, 80, True),
                                (20, 100, True), (10, 100, False)]:
        _, surv = run_case(
            f'ADVERSARIAL T window [{lo/100}, {hi/100}]', [T2, T3],
            tlo=Fraction(lo, 100) / X0, thi=Fraction(hi, 100) / X0)
        assert (surv is None) == expect_none
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
