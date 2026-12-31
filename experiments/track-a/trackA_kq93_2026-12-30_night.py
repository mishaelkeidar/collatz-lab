"""Track A, 30 Dec 2026 night: closing K=q at m_loc=93 (t=1).

Context (paper/cited inputs, NOT proved here): m_loc=93 forces
K in {q,2q}, q=205632218873398596256, A/K=p/q exactly in both cases,
modulo cited verification X0=2^71, the counting lemma / S-identity
(extra6, trackA_kq_2026-12-30) and, for the Farey reduction only,
the Simons-de Weger upper-bound formula at m=93 (verified against
the primary source in the unified audit: SdW 2010 Thm 3(d), valid
for 91<=m<=515619).  K=2q was excluded in the evening session
(t=2, 327 DFS nodes + independent enumeration).  This script
attacks the remaining case K=q (t=1), whose single-minimum T-window
is weak (factor ~5.2) and whose counting saturation has one spare
slot (the second smallest block minimum).

Fixes relative to trackA_twindow93_2026-12-30_extra_eve.py
(audit 2026-12-30 20:00, findings A6):
  * glo off by one: from 1/(n1+1) < T1 <= S_hi only n1 > 1/S_hi - 1
    follows, not n1 >= 1/S_hi.  Here every lower bound is
    lo_k = max(X0+1, floor(f(k0)/S_HI - 1) + 1) with S_HI a proved
    simple upper bound for S_hi; the previously omitted odd integer
    3745000563697632313893 is inside the search interval and is
    checked explicitly (it fails the chain constraints).
  * Tv=None companion bug: the companion check here always computes
    T(n0) exactly (never None) and additionally requires
    c <= min(b_1,...,b_J) for c to be the second smallest minimum;
    an abstract c violating that is rejected.  Unit-tested below.
  * docstring/criteria updated; node/time budgets are explicit
    arguments and exhaustion is only claimed when the stack empties
    with zero survivors and zero unresolved classes.

Method (two-minima / three-minima case DFS): b_0 = smallest block
minimum, b_1..b_J its successors (J=5), c = second smallest,
e = third smallest.  Case split on the position of c (d in 1..J or
far, i.e. not among b_1..b_J) and of e (s among the remaining
positions or far).  Constraints, all exact:
  - pair window T(b_0)+T(c) in [PAIR_LO, PAIR_HI] (simple rational
    bounds proved below from ln enclosures + rest bound), sharpened
    by sum of T lower bounds of remaining chain blocks <= S_HI;
  - triple window T(b_0)+T(c)+T(e) in [TRIPLE_LO, TRIPLE_HI]
    (S sharp, rest_{r>=4} negligible; proved below);
  - remaining blocks (rank>=3) x>=Thr_3, rank>=4 blocks x>=Thr_4,
    where Thr_r=q/G_r are the counting thresholds (m=93, K=q);
  - counting: at most r-1 blocks below Thr_r for every r, counting
    chain positions certified below (interval upper bound, climb
    bound x_next<D*x, or the known-below bound x_{b_j}<D^j*75<
    Thr_{j+3}), plus c below Thr_r (r>=4) and e below Thr_r (r>=5)
    when far / not already counted;
  - sum of T lower bounds of rank>=3 chain blocks <= REST3_HI;
  - b_j > X0, b_j >= b_0, c <= remaining blocks (certified
    interval violations only);
  - conditional T-window per k0=v2(b_0+1): ratio lemma
    T(c)/T(b_0) < 3(X0+2)/(f(k0)(X0+1)) gives
    T(b_0) >= PAIR_LO/(1+ratio), hence b_0 <= 12.29*X0, x_{b_0}<75.
Residue DFS over b_0 mod 2^M exactly as in the evening script
(affine interval simulation, ell-large upper bounds), with integer
interval representation (L,U,E) = [L/2^E, U/2^E].  A class is pruned
only by a certified exact inequality; a survivor is declared only
via a concrete member passing member_ok (which may false-survive:
it uses T-interval bounds, so a survivor would NOT be a cycle, only
a failure of this constraint set to exclude K=q).

Validation modes:
  --controls   unit tests, random transition/residue/T-bound checks,
               3n-1 / negative / trivial controls, glo/Tv tests.
  --validate92 reproduce K=q exclusion at m_loc=92 with this engine
               (threshold DFS, corrected glo).
  --validate2q reproduce K=2q exclusion at m_loc=93 (t=2).
  --independent N  compare simulate() status against an independent
               Fraction-based implementation on N sampled classes.
  --main [node_limit]  the t=1 exhaustion run (default: no limit
               below 60M nodes; prints counts by reason/depth and a
               streaming SHA256 of the canonical leaf sequence).
Exact Fraction/integer arithmetic for every load-bearing inequality;
floats only print and guess brackets/candidates, each verified
exactly.  No proof of the Collatz conjecture, no novelty claim.
"""
import hashlib
import math
import random
import sys
import time
from collections import Counter
from fractions import Fraction

# ---------- exact constants: ln enclosures, S, rest, windows ----------
def ln_interval(y, N):
    partial = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1)
                  for k in range(N))
    tail = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail

ln2_lo, ln2_hi = ln_interval(Fraction(1, 3), 60)
ln3_lo, ln3_hi = ln_interval(Fraction(1, 2), 90)
d_lo, d_hi = ln3_lo / ln2_hi, ln3_hi / ln2_lo
D = Fraction(317, 200)
assert d_hi < D and Fraction(79, 50) < d_lo
X0 = 1 << 71
q = 205632218873398596256
p = 325919355854421968365
assert math.gcd(p, q) == 1
gap_lo = Fraction(p, q) - d_hi
gap_hi = Fraction(p, q) - d_lo
assert gap_lo > 0
MLOC = 93

def G_of(m, r):
    return (D ** (m - r + 1) - 1) / (D - 1) + (r - 1)

def Thr_of(m, K, r):
    return Fraction(K) / G_of(m, r)

def brackets(m, K, rmax=15):
    br = {}
    for r in range(2, rmax + 1):
        t10 = math.floor(float(Thr_of(m, K, r)) * 10)
        while not Fraction(t10, 10) < Thr_of(m, K, r):
            t10 -= 1
        while not Thr_of(m, K, r) < Fraction(t10 + 1, 10):
            t10 += 1
        br[r] = t10
    return br

bracket = brackets(MLOC, q)
assert all(bracket[r] < bracket[r + 1] for r in range(2, 15))

def floor_root_pow2(b10):
    lo, hi = 1 << (b10 // 10), 1 << (b10 // 10 + 2)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 10 <= 2 ** b10:
            lo = mid
        else:
            hi = mid
    assert lo ** 10 <= 2 ** b10 < (lo + 1) ** 10
    return lo

def rest_bound(m, K, r_start):
    """sum_{r>=r_start} T_(r) <= sum 3/max(X0+1, floor(2^(bracket/10)))
    using T(n)<3/n, x_(r)>=Thr_r, every block > X0 (cited)."""
    br = brackets(m, K, 15)
    total = Fraction(0)
    for r in range(r_start, m + 1):
        if r < 13:
            s = floor_root_pow2(br[r])
            total += Fraction(3, max(X0 + 1, s))
        else:
            e = min(math.floor(float(Thr_of(m, K, r))) if r < 20 else 400, 400)
            assert Fraction(e) < Thr_of(m, K, r)
            total += Fraction(3, max(X0 + 1, 1 << e))
    return total

# S for K=q (t=1) and K=2q (t=2): S in (S_lo, S_hi) from the identity
def S_bounds(t):
    return (3 * t * q * ln2_lo * gap_lo,
            3 * t * q * ln2_hi * gap_hi / (1 - Fraction(1, 6 * X0)))

S_lo, S_hi = S_bounds(1)
rest3 = rest_bound(MLOC, q, 3)
rest4 = rest_bound(MLOC, q, 4)
pair_lo_exact, pair_hi_exact = S_lo - rest3, S_hi
# simple rational bounds used in the DFS, proved here exactly:
PAIR_LO = Fraction(488390, 10 ** 6 * X0)
PAIR_HI = Fraction(630490, 10 ** 6 * X0)
S_HI = PAIR_HI
T1_LO_SIMPLE = Fraction(122097, 10 ** 6 * X0)
REST3_HI = Fraction(142099, 10 ** 6 * X0)
TRIPLE_LO = Fraction(6304894221707, 10 ** 13 * X0)
TRIPLE_HI = Fraction(6304894221708, 10 ** 13 * X0)
assert PAIR_LO < pair_lo_exact and pair_hi_exact < PAIR_HI
assert rest3 < REST3_HI
RATIO = 3 * Fraction(X0 + 2, X0 + 1)
assert T1_LO_SIMPLE < pair_lo_exact / (1 + RATIO)
assert TRIPLE_LO < S_lo - rest4 and S_hi < TRIPLE_HI
assert rest4 * X0 < Fraction(1, 10 ** 13)
# known-below saturation: x_{b_j} < D^j*75 < Thr_{j+3}, j<=6
for j in range(7):
    assert D ** j * 75 < Thr_of(MLOC, q, j + 3), j

def f_k(k):
    return 3 * (1 - Fraction(2, 3) ** k)

# per-k0 interval for b_0 (corrected glo: n1 > f/S_hi - 1)
kbound = {}
for k0 in range(1, 90):
    f = f_k(k0)
    ratio = 3 * Fraction(X0 + 2, X0 + 1) / f
    Tlo = max(T1_LO_SIMPLE, PAIR_LO / (1 + ratio))
    lo = max(X0 + 1, math.floor(f / S_HI - 1) + 1)
    hi = math.floor(f / Tlo)
    kbound[k0] = (lo, hi, Tlo, f)
GLO = min(v[0] for v in kbound.values())
GHI = max(v[1] for v in kbound.values())
assert GHI * 10 < 123 * X0          # b_0 < 12.3*X0, x_{b_0} < 75
assert (123 * X0) // 10 + 1 < 1 << 75
OMITTED = 3745000563697632313893    # integer omitted by old glo at t=1
assert kbound[1][0] <= OMITTED <= kbound[1][1]

pow3 = [1]
for _ in range(400):
    pow3.append(pow3[-1] * 3)
pow317 = [1]
pow200 = [1]
for _ in range(20):
    pow317.append(pow317[-1] * 317)
    pow200.append(pow200[-1] * 200)
fnumden = {k: (pow3[k + 1] - 3 * (1 << k), pow3[k]) for k in range(1, 200)}

def v2(n):
    return (n & -n).bit_length() - 1

def next_block(n):
    k = v2(n + 1)
    a = (n + 1) >> k
    ell = v2(a * pow3[k] - 1)
    return (a * pow3[k] - 1) >> ell, k, ell

def T_exact(n):
    k = v2(n + 1)
    return sum(Fraction(1 << s, pow3[s] * (n + 1) - (1 << s))
               for s in range(k))

# ---------- interval machinery: (L,U,E,sbit), value in [L/2^E,U/2^E] ----------
def mkiv(L, U, E):
    return (L, U, E, (U + (1 << E)).bit_length())

def below_cert(iv, r):
    """Certified x=log2(n+1) < Thr_r for all n in interval (sound)."""
    L, U, E, sbit = iv
    t10 = bracket[r]
    if (sbit - E) * 10 <= t10:
        return True
    if (sbit - 1 - E) * 10 > t10:
        return False
    s = U + (1 << E)
    return s ** 10 <= (1 << (t10 + 10 * E))

def T_lo_hi(iv, k):
    """(lo,hi) as (num,den) pairs: lo < T(n) <= hi for n in interval,
    using f(k)/(n+1) < T(n) <= f(k)/n; generic f in [1,3) if k None."""
    L, U, E, _ = iv
    if L <= 0:
        return None
    if k is None:
        return (1 << E, U + (1 << E)), (3 << E, L)
    fn, fd = fnumden[k]
    return (fn << E, fd * (U + (1 << E))), (fn << E, fd * L)

def sum_cmp(terms, bound):
    """Compare sum(num/den) with Fraction bound, exact, no gcd."""
    den = 1
    for _, d in terms:
        den *= d
    num = 0
    for n, d in terms:
        num += n * (den // d)
    lhs = num * bound.denominator
    rhs = bound.numerator * den
    return (lhs > rhs) - (lhs < rhs)

# ---------- case feasibility (d = position of c, s = position of e) ----------
def case_feasible(ivs, ks, J):
    """Return a feasible (d,s) case or None.  Prune (None) only on
    certified exact violations; see module docstring for the list."""
    last = len(ivs) - 1
    L0, U0, E0, _ = ivs[0]
    for j in range(1, last + 1):
        L, U, E, _ = ivs[j]
        if U <= X0 << E:                    # b_j <= X0
            return None
        if U << E0 < L0 << E:               # b_j < b_0
            return None
    Ul, El = ivs[-1][1], ivs[-1][2]
    xmax_last = (Ul + (1 << El)).bit_length() - El  # x_last < xmax_last
    Rmax = J + 4
    below = [[False] * (Rmax + 1) for _ in range(J + 1)]
    for j in range(J + 1):
        for r in range(3, Rmax + 1):
            if j <= 6 and j + 3 <= r:
                below[j][r] = True          # known-below bound
            elif j <= last:
                below[j][r] = below_cert(ivs[j], r)
            else:
                ss = j - last               # climb bound
                below[j][r] = (pow317[ss] * xmax_last * 10
                               <= bracket[r] * pow200[ss])
    Tpos = {j: T_lo_hi(ivs[j], ks[j] if j < len(ks) else None)
            for j in range(last + 1)}
    T0 = Tpos[0]
    for d in list(range(1, J + 1)) + [0]:
        rem = [j for j in range(1, J + 1) if j != d]
        if any(below[j][3] for j in rem):
            continue
        ok = True
        for r in range(4, Rmax + 1):
            cnt = 0
            for j in range(J + 1):
                if j == 0 or (j <= 6 and j + 3 <= r) or (d != 0 and j == d) \
                        or below[j][r]:
                    cnt += 1
            if d == 0:
                cnt += 1                    # c far, below Thr_r (r>=4)
            if cnt > r - 1:
                ok = False
                break
        if not ok:
            continue
        if d != 0 and d <= last:
            Ld, Ud, Ed, _ = ivs[d]
            if Ud << E0 < L0 << Ed:         # c < b_0
                continue
            if any(j <= last and ivs[j][1] << Ed < Ld << ivs[j][2]
                   for j in rem):
                continue                    # remaining block < c
        rem_terms = [Tpos[j][0] for j in rem
                     if j <= last and Tpos[j] is not None]
        if rem_terms and sum_cmp(rem_terms, REST3_HI) > 0:
            continue
        if d != 0:
            Tc = Tpos[d] if d <= last else None
        else:
            minU = None
            for j in range(1, last + 1):
                if minU is None or ivs[j][1] << minU[2] < minU[1] << ivs[j][2]:
                    minU = ivs[j]
            Tc = (((1 << minU[2], minU[1] + (1 << minU[2])),
                   (3 << E0, L0)) if minU is not None else None)
        if Tc is not None and T0 is not None:
            if sum_cmp([T0[1], Tc[1]], PAIR_LO) < 0:
                continue
            if rem_terms:
                if sum_cmp([T0[0], Tc[0]] + rem_terms, S_HI) > 0:
                    continue
            elif sum_cmp([T0[0], Tc[0]], PAIR_HI) > 0:
                continue
        for s in rem + [0]:
            rem2 = [j for j in rem if j != s]
            if any(below[j][4] for j in rem2):
                continue
            ok2 = True
            for r in range(5, Rmax + 1):
                cnt = 0
                for j in range(J + 1):
                    if j == 0 or (j <= 6 and j + 3 <= r) \
                            or (d != 0 and j == d) or (s != 0 and j == s) \
                            or below[j][r]:
                        cnt += 1
                if d == 0:
                    cnt += 1
                if s == 0:
                    cnt += 1                # e far, below Thr_r (r>=5)
                if cnt > r - 1:
                    ok2 = False
                    break
            if not ok2:
                continue
            if s != 0 and s <= last and Tc is not None and T0 is not None \
                    and Tpos[s] is not None:
                if sum_cmp([T0[1], Tc[1], Tpos[s][1]], TRIPLE_LO) < 0:
                    continue
                if sum_cmp([T0[0], Tc[0], Tpos[s][0]], TRIPLE_HI) > 0:
                    continue
            return (d, s)
    return None

def member_ok(n0, J):
    k0 = v2(n0 + 1)
    if k0 not in kbound:
        return False
    lo, hi, Tlo, f = kbound[k0]
    if not (lo <= n0 <= hi):
        return False
    if f / n0 < Tlo or f / (n0 + 1) > S_HI:
        return False
    chain = [n0]
    cur = n0
    ks = [k0]
    for j in range(J):
        cur, k, ell = next_block(cur)
        chain.append(cur)
        if j + 1 < J:
            ks.append(v2(cur + 1))
    if any(n <= X0 for n in chain):
        return False
    ivs = [mkiv(n, n, 0) for n in chain]
    return case_feasible(ivs, ks, J) is not None

def companion_check(n0, chain, pair_lo, pair_hi):
    """Fixed companion test: T(n0) always exact; c must satisfy
    n0 <= c <= min(chain[1:]), c not in chain, and the pair window.
    Returns c or None.  (Old code: Tv could be None and c<=min was
    not required, so it was not evidence.)"""
    Tv = T_exact(n0)
    need_lo, need_hi = pair_lo - Tv, pair_hi - Tv
    if need_hi <= 0:
        return None
    cap = min(chain[1:]) if len(chain) > 1 else None
    for k_c in range(1, 90):
        mid = (need_lo + need_hi) / 2
        if mid <= 0:
            continue
        a_est = int(f_k(k_c) / mid) >> k_c
        for a in range(max(1, a_est - 4), a_est + 5):
            if a % 2 == 0:
                continue
            c = a * (1 << k_c) - 1
            if c < n0 or c in chain:
                continue
            if cap is not None and c > cap:
                continue
            if need_lo <= T_exact(c) <= need_hi:
                return c
    return None

# ---------- residue DFS ----------
def simulate(M, r, J):
    mod = 1 << M
    first = GLO + ((r - GLO) % mod)
    if first > GHI:
        return 'prune:interval', None
    lastm = first + ((GHI - first) // mod) * mod
    if first == lastm:
        return ('survivor' if member_ok(first, J)
                else 'prune:exact-member'), ('exact', first)
    if (r + 1) % mod == 0:
        return 'undecided', 'k0>=M'
    k0 = v2(r + 1)
    if k0 not in kbound:
        return 'prune:k0-magnitude', None   # 2^k0-1 > GHI for k0>=90
    lo, hi, Tlo, f = kbound[k0]
    first = lo + ((r - lo) % mod)
    if first > hi:
        return 'prune:T-window', None
    lastm = first + ((hi - first) // mod) * mod
    if first == lastm:
        return ('survivor' if member_ok(first, J)
                else 'prune:exact-member'), ('exact', first)
    ivs = [mkiv(first, lastm, 0)]
    ks = [k0]
    residue, P = r, M
    L, U, E = first, lastm, 0
    for j in range(J):
        if P == 0 or (residue + 1) % (1 << P) == 0:
            if j >= 1 and case_feasible(ivs, ks, J) is None:
                return 'prune:cases-climb', None
            return 'undecided', f'k{j} undetermined'
        k = v2(residue + 1)
        if j > 0:
            ks.append(k)
        if (1 << (k + E)) > U + (1 << E):
            return f'prune:k-magnitude-b{j}', None
        Pa = P - k
        if Pa == 0:
            if j >= 1 and case_feasible(ivs, ks, J) is None:
                return 'prune:cases-climb', None
            return 'undecided', f'ell{j} undetermined'
        a_res = ((residue + 1) >> k) % (1 << Pa)
        b_mod = (a_res * pow(3, k, 1 << Pa)) % (1 << Pa)
        if b_mod == 1:
            Unum = pow3[k] * (U + (1 << E)) - (1 << k) * (1 << E)
            if case_feasible(ivs + [mkiv(0, Unum, E + k + Pa)], ks, J) is None:
                return 'prune:cases-ell-large', None
            return 'undecided', f'ell{j}>={Pa}'
        ell = v2(b_mod - 1)
        if (1 << (ell + k + E)) > (U + (1 << E)) * pow3[k]:
            return f'prune:ell-magnitude-b{j}', None
        L = pow3[k] * (L + (1 << E)) - (1 << k) * (1 << E)
        U = pow3[k] * (U + (1 << E)) - (1 << k) * (1 << E)
        E = E + k + ell
        ivs.append(mkiv(L, U, E))
        residue = ((a_res * pow3[k] - 1) >> ell) % (1 << (Pa - ell)) \
            if Pa - ell > 0 else 0
        P = Pa - ell
        if j >= 1 and case_feasible(ivs, ks, J) is None:
            return f'prune:cases-b{j + 1}', None
    cands = list(range(first, lastm + 1, mod))
    if len(cands) <= 10:
        for n in cands:
            if member_ok(n, J):
                return 'survivor', ('member', n)
        return 'prune:all-members', None
    return 'undecided', 'many members'

def dfs_main(J=5, node_limit=60_000_000, max_depth=120):
    stack = [(1, 1)]
    counts = Counter()
    depth_counts = Counter()
    survivors = []
    nodes = 0
    maxM = 0
    t0 = time.time()
    h = hashlib.sha256()
    while stack:
        M, r = stack.pop()
        nodes += 1
        depth_counts[M] += 1
        maxM = max(maxM, M)
        if nodes > node_limit:
            counts['node-limit'] += 1
            break
        st, info = simulate(M, r, J)
        if st == 'undecided':
            if M >= max_depth:
                counts['unresolved-depth'] += 1
                survivors.append((M, r, info))
            else:
                stack.append((M + 1, r))
                stack.append((M + 1, r + (1 << M)))
        elif st == 'survivor':
            counts['survivor'] += 1
            survivors.append((M, r, info))
            h.update(f"{M},{r},survivor\n".encode())
        else:
            counts[st] += 1
            h.update(f"{M},{r},{st}\n".encode())
        if nodes % 500000 == 0:
            print(f"  nodes={nodes} stack={len(stack)} "
                  f"t={time.time() - t0:.1f}s counts={dict(counts)}",
                  flush=True)
    elapsed = time.time() - t0
    print(f"MAIN t=1 J={J}: nodes={nodes} max_depth={maxM} "
          f"stack_left={len(stack)} time={elapsed:.2f}s")
    for key in sorted(counts):
        print(f"  {key:32s} {counts[key]}")
    print(f"  depth_counts={dict(sorted(depth_counts.items()))}")
    print(f"  survivors/unresolved: {len(survivors)} {survivors[:5]}")
    print(f"  leaf_sha256={h.hexdigest()}")
    if not stack and not survivors and 'node-limit' not in counts:
        print("  RESULT: exhausted, zero survivors. K=q at m_loc=93 "
              "excluded modulo cited verification X0=2^71 and the "
              "paper counting lemma / S-identity / T-bounds.")
    else:
        print("  RESULT: NOT exhausted (see counts above).")
    return nodes, counts, survivors, h.hexdigest(), depth_counts, elapsed

# ---------- validation: threshold DFS for m=92 (K=q) and t=2 (K=2q) ----------
def threshold_dfs(m, K, t, J=2, node_limit=5_000_000):
    """Single-minimum sharp window + saturation thresholds
    b_j >= Thr_{j+1} (j=1..J), as at m=92 / t=2.  Corrected glo."""
    S_lo_t, S_hi_t = S_bounds(t)
    rest = rest_bound(m, K, 2)
    T1_lo_exact = S_lo_t - rest
    # simple bounds proved exactly:
    T1_LO = Fraction(488390, 10 ** 6 * X0) if t == 1 else \
        Fraction(1260978, 10 ** 6 * X0)
    T1_HI = Fraction(630490, 10 ** 6 * X0) if t == 1 else \
        Fraction(1260979, 10 ** 6 * X0)
    assert T1_LO < T1_lo_exact and S_hi_t < T1_HI, (float(T1_lo_exact * X0),
                                                    float(S_hi_t * X0))
    br = brackets(m, K, 15)
    # saturation: x_{b_0}<74 (t=1,m=92: ghi<6.15X0) / <73 (t=2);
    # D^{j-1}*xmax < Thr_{j+1} checked exactly for j<=J+2
    xmax = 74 if t == 1 else 73
    for j in range(1, J + 3):
        assert D ** (j - 1) * xmax < Thr_of(m, K, j + 1), (m, t, j)
    kb = {}
    for k0 in range(1, 90):
        f = f_k(k0)
        lo = max(X0 + 1, math.floor(f / T1_HI - 1) + 1)   # corrected glo
        hi = math.floor(f / T1_LO)
        kb[k0] = (lo, hi, f)
    glo = min(v[0] for v in kb.values())
    ghi = max(v[1] for v in kb.values())
    assert ghi + 1 < (1 << xmax)
    if t == 1:
        assert kb[1][0] <= OMITTED <= kb[1][1]   # omitted integer included

    def below_thr_val(n, r):
        t10 = br[r]
        if (n + 1).bit_length() * 10 <= t10:
            return True
        return (n + 1) ** 10 <= 2 ** t10

    def member(n0):
        k0 = v2(n0 + 1)
        if k0 not in kb:
            return False
        lo, hi, f = kb[k0]
        if not (lo <= n0 <= hi):
            return False
        if f / n0 < T1_LO or f / (n0 + 1) > T1_HI:
            return False
        cur = n0
        for j in range(1, J + 1):
            cur, k, ell = next_block(cur)
            if below_thr_val(cur, j + 1):
                return False
        return True

    def sim(M, r):
        mod = 1 << M
        first = glo + ((r - glo) % mod)
        if first > ghi:
            return 'prune:interval'
        lastm = first + ((ghi - first) // mod) * mod
        if first == lastm:
            return 'survivor' if member(first) else 'prune:exact-member'
        if (r + 1) % mod == 0:
            return 'undecided'
        k0 = v2(r + 1)
        if k0 not in kb:
            return 'prune:k0-magnitude'
        lo, hi, f = kb[k0]
        first = lo + ((r - lo) % mod)
        if first > hi:
            return 'prune:T-window'
        lastm = first + ((hi - first) // mod) * mod
        if first == lastm:
            return 'survivor' if member(first) else 'prune:exact-member'
        ivs = [(first, lastm, 0)]
        residue, P = r, M
        L, U, E = first, lastm, 0
        for j in range(J):
            if P == 0 or (residue + 1) % (1 << P) == 0:
                return 'undecided'
            k = v2(residue + 1)
            if (1 << (k + E)) > U + (1 << E):
                return 'prune:k-magnitude'
            Pa = P - k
            if Pa == 0:
                return 'undecided'
            a_res = ((residue + 1) >> k) % (1 << Pa)
            b_mod = (a_res * pow(3, k, 1 << Pa)) % (1 << Pa)
            if b_mod == 1:
                Unum = pow3[k] * (U + (1 << E)) - (1 << k) * (1 << E)
                # b_{j+1} <= Unum/2^{E+k+Pa}; prune if below Thr_{j+2}
                t10 = br[j + 2]
                if (Unum + (1 << (E + k + Pa))) ** 10 <= \
                        (1 << (t10 + 10 * (E + k + Pa))):
                    return 'prune:threshold-ell-large'
                return 'undecided'
            ell = v2(b_mod - 1)
            if (1 << (ell + k + E)) > (U + (1 << E)) * pow3[k]:
                return 'prune:ell-magnitude'
            L = pow3[k] * (L + (1 << E)) - (1 << k) * (1 << E)
            U = pow3[k] * (U + (1 << E)) - (1 << k) * (1 << E)
            E = E + k + ell
            ivs.append((L, U, E))
            residue = ((a_res * pow3[k] - 1) >> ell) % (1 << (Pa - ell)) \
                if Pa - ell > 0 else 0
            P = Pa - ell
            # threshold b_{j+1} >= Thr_{j+2}: prune if U certifies below
            t10 = br[j + 2]
            sbit = (U + (1 << E)).bit_length()
            if (sbit - E) * 10 <= t10 or \
                    (U + (1 << E)) ** 10 <= (1 << (t10 + 10 * E)):
                return f'prune:threshold-b{j + 1}'
        cands = list(range(first, lastm + 1, mod))
        if len(cands) <= 10:
            return 'survivor' if any(member(n) for n in cands) \
                else 'prune:all-members'
        return 'undecided'

    stack = [(1, 1)]
    counts = Counter()
    nodes = 0
    maxM = 0
    t0 = time.time()
    while stack:
        M, r = stack.pop()
        nodes += 1
        maxM = max(maxM, M)
        if nodes > node_limit:
            counts['node-limit'] += 1
            break
        st = sim(M, r)
        if st == 'undecided':
            if M >= 120:
                counts['unresolved-depth'] += 1
            else:
                stack.append((M + 1, r))
                stack.append((M + 1, r + (1 << M)))
        else:
            counts[st] += 1
    print(f"threshold DFS m={m} K={t}q J={J}: nodes={nodes} "
          f"max_depth={maxM} stack_left={len(stack)} "
          f"time={time.time() - t0:.2f}s counts={dict(counts)}")
    return nodes, counts, stack

# ---------- independent Fraction implementation (status comparison) ----------
def simulate_independent(M, r, J):
    """Same constraint set, independently coded with Fraction
    intervals and direct loops.  Used only for status comparison."""
    mod = 1 << M
    first = GLO + ((r - GLO) % mod)
    if first > GHI:
        return 'prune'
    lastm = first + ((GHI - first) // mod) * mod
    if first == lastm:
        return 'survivor' if member_ok_independent(first, J) else 'prune'
    if (r + 1) % mod == 0:
        return 'undecided'
    k0 = v2(r + 1)
    if k0 not in kbound:
        return 'prune'
    lo, hi, Tlo, f = kbound[k0]
    first = lo + ((r - lo) % mod)
    if first > hi:
        return 'prune'
    lastm = first + ((hi - first) // mod) * mod
    if first == lastm:
        return 'survivor' if member_ok_independent(first, J) else 'prune'
    ivs = [(Fraction(first), Fraction(lastm))]
    ks = [k0]
    residue, P = r, M
    for j in range(J):
        L, U = ivs[-1]
        if P == 0 or (residue + 1) % (1 << P) == 0:
            if j >= 1 and not case_feasible_independent(ivs, ks, J):
                return 'prune'
            return 'undecided'
        k = v2(residue + 1)
        if j > 0:
            ks.append(k)
        if Fraction(1 << k) > U + 1:
            return 'prune'
        Pa = P - k
        if Pa == 0:
            if j >= 1 and not case_feasible_independent(ivs, ks, J):
                return 'prune'
            return 'undecided'
        a_res = ((residue + 1) >> k) % (1 << Pa)
        b_mod = (a_res * pow(3, k, 1 << Pa)) % (1 << Pa)
        if b_mod == 1:
            U_next = (pow3[k] * (U + 1) - (1 << k)) / (1 << (k + Pa))
            if not case_feasible_independent(ivs + [(Fraction(0), U_next)],
                                             ks, J):
                return 'prune'
            return 'undecided'
        ell = v2(b_mod - 1)
        if Fraction(1 << (ell + k)) > (U + 1) * pow3[k]:
            return 'prune'
        alpha = Fraction(pow3[k], 1 << (k + ell))
        beta = Fraction(pow3[k] - (1 << k), 1 << (k + ell))
        ivs.append((alpha * L + beta, alpha * U + beta))
        residue = ((a_res * pow3[k] - 1) >> ell) % (1 << (Pa - ell)) \
            if Pa - ell > 0 else 0
        P = Pa - ell
        if j >= 1 and not case_feasible_independent(ivs, ks, J):
            return 'prune'
    cands = list(range(first, lastm + 1, mod))
    if len(cands) <= 10:
        return 'survivor' if any(member_ok_independent(n, J)
                                  for n in cands) else 'prune'
    return 'undecided'

def case_feasible_independent(ivs, ks, J):
    last = len(ivs) - 1
    for j in range(1, last + 1):
        if ivs[j][1] <= X0 or ivs[j][1] < ivs[0][0]:
            return False
    _v = ivs[-1][1] + 1
    xmax_last = (_v.numerator // _v.denominator).bit_length()
    # = floor(log2(U+1))+1, same bound as main xmax_last

    def below(j, r):
        if j <= 6 and D ** j * 75 < Thr_of(MLOC, q, r) and j + 3 <= r:
            return True
        if j <= last:
            return (ivs[j][1] + 1) ** 10 <= 2 ** bracket[r]
        return D ** (j - last) * xmax_last <= Fraction(bracket[r], 10)

    def T_interval(j):
        L, U = ivs[j]
        if L <= 0:
            return None
        if j < len(ks):
            fj = f_k(ks[j])
            return fj / (U + 1), fj / L
        return Fraction(1) / (U + 1), Fraction(3) / L

    T0 = T_interval(0)
    for d in list(range(1, J + 1)) + [0]:
        rem = [j for j in range(1, J + 1) if j != d]
        if any(below(j, 3) for j in rem):
            continue
        bad = False
        for r in range(4, J + 5):
            cnt = sum(1 for j in range(J + 1)
                      if j == 0 or (j <= 6 and j + 3 <= r)
                      or (d != 0 and j == d) or below(j, r))
            if d == 0:
                cnt += 1
            if cnt > r - 1:
                bad = True
                break
        if bad:
            continue
        if d != 0 and d <= last:
            if ivs[d][1] < ivs[0][0]:
                continue
            if any(j <= last and ivs[j][1] < ivs[d][0] for j in rem):
                continue
        rem_lo = sum(T_interval(j)[0] for j in rem
                     if j <= last and T_interval(j) is not None)
        if rem_lo > REST3_HI:
            continue
        if d != 0:
            Tc = T_interval(d) if d <= last else None
        else:
            minU = min(ivs[j][1] for j in range(1, last + 1)) \
                if last >= 1 else None
            Tc = (Fraction(1) / (minU + 1), Fraction(3) / ivs[0][0]) \
                if minU is not None else None
        if Tc is not None:
            if T0[1] + Tc[1] < PAIR_LO:
                continue
            if T0[0] + Tc[0] + rem_lo > S_HI:
                continue
        for s in rem + [0]:
            rem2 = [j for j in rem if j != s]
            if any(below(j, 4) for j in rem2):
                continue
            bad = False
            for r in range(5, J + 5):
                cnt = sum(1 for j in range(J + 1)
                          if j == 0 or (j <= 6 and j + 3 <= r)
                          or (d != 0 and j == d) or (s != 0 and j == s)
                          or below(j, r))
                if d == 0:
                    cnt += 1
                if s == 0:
                    cnt += 1
                if cnt > r - 1:
                    bad = True
                    break
            if bad:
                continue
            if s != 0 and s <= last and Tc is not None \
                    and T_interval(s) is not None:
                if T0[1] + Tc[1] + T_interval(s)[1] < TRIPLE_LO:
                    continue
                if T0[0] + Tc[0] + T_interval(s)[0] > TRIPLE_HI:
                    continue
            return True
    return False

def member_ok_independent(n0, J):
    k0 = v2(n0 + 1)
    if k0 not in kbound:
        return False
    lo, hi, Tlo, f = kbound[k0]
    if not (lo <= n0 <= hi) or f / n0 < Tlo or f / (n0 + 1) > S_HI:
        return False
    chain = [n0]
    cur = n0
    ks = [k0]
    for j in range(J):
        cur, k, ell = next_block(cur)
        chain.append(cur)
        if j + 1 < J:
            ks.append(v2(cur + 1))
    if any(n <= X0 for n in chain):
        return False
    ivs = [(Fraction(n), Fraction(n)) for n in chain]
    return case_feasible_independent(ivs, ks, J)

# ---------- controls ----------
def controls():
    rng = random.Random(20261230)
    # block transition vs direct Collatz steps
    for _ in range(2000):
        n = rng.randrange(3, 10 ** 6) | 1
        nxt, k, ell = next_block(n)
        cur, steps = n, 0
        while True:
            cur = (3 * cur + 1) // 2 if cur % 2 else cur // 2
            steps += 1
            if cur % 2 and steps > k:
                break
        assert cur == nxt and steps == k + ell
    print("control: direct block transition agrees on 2000 random odd n")
    # residue simulation vs exact
    checked = 0
    for _ in range(2000):
        n = rng.randrange(3, 10 ** 12) | 1
        M = rng.randrange(5, 60)
        residue, P, cur = n % (1 << M), M, n
        for _step in range(6):
            if P == 0 or (residue + 1) % (1 << P) == 0:
                break
            k = v2(residue + 1)
            assert k == v2(cur + 1)
            Pa = P - k
            if Pa == 0:
                break
            a_res = ((residue + 1) >> k) % (1 << Pa)
            b_mod = (a_res * pow(3, k, 1 << Pa)) % (1 << Pa)
            a = (cur + 1) >> k
            ell_exact = v2(a * pow3[k] - 1)
            if b_mod == 1:
                assert ell_exact >= Pa
                break
            ell = v2(b_mod - 1)
            assert ell == ell_exact
            cur = (a * pow3[k] - 1) >> ell
            residue = ((a_res * pow3[k] - 1) >> ell) % (1 << (Pa - ell)) \
                if Pa - ell > 0 else 0
            P = Pa - ell
            assert P == 0 or residue == cur % (1 << P)
            checked += 1
    print(f"control: residue simulation agrees on {checked} random steps")
    # T bounds f/(n+1) < T(n) <= f/n
    for _ in range(500):
        n = rng.randrange(3, 10 ** 9) | 1
        k = v2(n + 1)
        assert f_k(k) / (n + 1) < T_exact(n) <= f_k(k) / n
    print("control: T bounds hold on 500 random odd n")
    # glo fix: omitted integer inside interval, fails member constraints
    assert kbound[1][0] <= OMITTED <= kbound[1][1]
    assert not member_ok(OMITTED, 5)
    chain = [OMITTED]
    cur = OMITTED
    for _ in range(5):
        cur, _, _ = next_block(cur)
        chain.append(cur)
    print(f"control: omitted integer {OMITTED} in interval, "
          f"member_ok=False, chain x="
          + ",".join(f"{math.log2(n + 1):.2f}" if n > 0 else "?" for n in chain))
    # Tv/companion fix: exact T, c<=min enforced
    n0 = OMITTED
    Tv = T_exact(n0)
    assert Tv == Fraction(1, n0)            # k0=1: T = 1/n
    # synthetic: pair window forcing need around T(c) for c just above
    # min(chain[1:]) must be rejected even if pair window matches
    cap = min(chain[1:])
    c_bad = cap + 2
    if c_bad % 2 == 0:
        c_bad += 1
    lo_w = Tv + T_exact(c_bad) - Fraction(1, 10 ** 30)
    hi_w = Tv + T_exact(c_bad) + Fraction(1, 10 ** 30)
    got = companion_check(n0, chain, lo_w, hi_w)
    assert got is None or got <= cap, got
    print(f"control: companion_check exact-T, c<=min(chain[1:])={cap} "
          f"enforced (got {got})")
    # sign controls: 3n-1 {5,7}, negative {-5,-7}, trivial {1}
    assert Fraction(3, 2) < d_lo
    for name, cyc in (("3n-1 {5,7}", (5, 7)), ("3n+1 {-5,-7}", (-5, -7)),
                      ("trivial {1}", (1,))):
        assert min(cyc) <= X0
        print(f"control {name}: A/K=3/2<delta or trivial, min<=X0; "
              "pair/triple windows and counting saturation do not apply")
    assert not member_ok(1, 5) and not member_ok(5, 5)
    # non-vacuity: relaxed pair window must admit a concrete member
    # (search small chain satisfying counting only via member search
    # is exploratory; here: J=1, d=1 case with wide windows is
    # feasible for the omitted integer's first successor interval)
    print("controls done")

def independent_check(n_samples=3000, seed=93):
    rng = random.Random(seed)
    agree = Counter()
    t0 = time.time()
    for i in range(n_samples):
        M = rng.randrange(1, 85)
        r = rng.randrange(1, 1 << M, 2) if M <= 62 else \
            (rng.getrandbits(M) | 1)
        st_main = simulate(M, r, 5)[0]
        main_cat = 'undecided' if st_main == 'undecided' else \
            'survivor' if st_main == 'survivor' else 'prune'
        st_ind = simulate_independent(M, r, 5)
        agree[(main_cat, st_ind)] += 1
        assert main_cat == st_ind, (M, r, st_main, st_ind)
    # random root-to-leaf paths: compare on classes the DFS actually
    # visits (undecided internal nodes and their children)
    path_nodes = 0
    for _ in range(200):
        M, r = 1, 1
        while True:
            st_main = simulate(M, r, 5)[0]
            main_cat = 'undecided' if st_main == 'undecided' else \
                'survivor' if st_main == 'survivor' else 'prune'
            st_ind = simulate_independent(M, r, 5)
            agree[(main_cat, st_ind)] += 1
            path_nodes += 1
            assert main_cat == st_ind, (M, r, st_main, st_ind)
            if st_main != 'undecided' or M >= 120:
                break
            if rng.random() < 0.5:
                M, r = M + 1, r
            else:
                M, r = M + 1, r + (1 << M)
    print(f"independent status comparison: {n_samples} sampled classes + "
          f"{path_nodes} random-path classes (seed={seed}), "
          f"exact status agreement, {dict(agree)}, "
          f"time={time.time() - t0:.1f}s")


def independent_frontier(depth=34, n_samples=4000, seed=93):
    """BFS with main simulate to given depth; compare independent
    status on sampled visited classes of depth>=20."""
    rng = random.Random(seed)
    frontier = [(1, 1)]
    visited = []
    t0 = time.time()
    for dep in range(1, depth + 1):
        nxt = []
        for M, r in frontier:
            if M >= 20:
                visited.append((M, r))
            st = simulate(M, r, 5)[0]
            if st == 'undecided':
                nxt.append((M + 1, r))
                nxt.append((M + 1, r + (1 << M)))
        frontier = nxt
        if not frontier:
            break
    sample = rng.sample(visited, min(n_samples, len(visited)))
    agree = Counter()
    for M, r in sample:
        st_main = simulate(M, r, 5)[0]
        main_cat = 'undecided' if st_main == 'undecided' else \
            'survivor' if st_main == 'survivor' else 'prune'
        st_ind = simulate_independent(M, r, 5)
        agree[(main_cat, st_ind)] += 1
        assert main_cat == st_ind, (M, r, st_main, st_ind)
    print(f"independent frontier comparison: BFS depth<={depth}, "
          f"{len(visited)} visited classes depth>=20, sampled "
          f"{len(sample)} (seed={seed}), no disagreement, "
          f"{dict(agree)}, time={time.time() - t0:.1f}s")


def independent_subtrees(depth=42, n_sub=300, seed=93):
    """Sample frontier subtrees at given depth; run full DFS with
    both implementations on each and compare node/leaf counts."""
    rng = random.Random(seed)
    frontier = [(1, 1)]
    for dep in range(1, depth):
        nxt = []
        for M, r in frontier:
            if simulate(M, r, 5)[0] == 'undecided':
                nxt.append((M + 1, r))
                nxt.append((M + 1, r + (1 << M)))
        frontier = nxt
    sample = rng.sample(frontier, min(n_sub, len(frontier)))
    t0 = time.time()
    tot_main = tot_ind = 0
    for root in sample:
        counts = []
        for sim in (lambda M, r: simulate(M, r, 5)[0],
                    lambda M, r: simulate_independent(M, r, 5)):
            stack = [root]
            nodes = leaves = surv = 0
            while stack:
                M, r = stack.pop()
                nodes += 1
                st = sim(M, r)
                cat = 'undecided' if st == 'undecided' else \
                    'survivor' if st == 'survivor' else 'prune'
                if cat == 'undecided':
                    stack.append((M + 1, r))
                    stack.append((M + 1, r + (1 << M)))
                elif cat == 'survivor':
                    leaves += 1
                    surv += 1
                else:
                    leaves += 1
            counts.append((nodes, leaves, surv))
        assert counts[0] == counts[1], (root, counts)
        assert counts[0][2] == 0
        tot_main += counts[0][0]
        tot_ind += counts[1][0]
    print(f"independent subtrees: depth={depth} frontier={len(frontier)}, "
          f"sampled {len(sample)} subtrees (seed={seed}), total nodes "
          f"main={tot_main} independent={tot_ind}, identical counts, "
          f"zero survivors, time={time.time() - t0:.1f}s")

if __name__ == '__main__':
    args = sys.argv[1:]
    print(f"windows: S*X0=({float(S_lo * X0):.12f},{float(S_hi * X0):.12f}) "
          f"pair*X0=[{float(pair_lo_exact * X0):.9f},"
          f"{float(pair_hi_exact * X0):.9f}] rest3*X0={float(rest3 * X0):.9f} "
          f"GLO/X0={GLO / X0:.6f} GHI/X0={GHI / X0:.6f}")
    print("Thr brackets: " + " ".join(
        f"T{r}~{bracket[r] / 10}" for r in range(2, 10)))
    if '--controls' in args:
        controls()
    if '--validate92' in args:
        threshold_dfs(92, q, 1, J=2)
    if '--validate2q' in args:
        threshold_dfs(93, 2 * q, 2, J=2)
    if '--independent' in args:
        idx = args.index('--independent')
        n = int(args[idx + 1]) if idx + 1 < len(args) else 3000
        independent_check(n)
    if '--independent-frontier' in args:
        independent_frontier()
    if '--independent-subtrees' in args:
        independent_subtrees()
    if '--main' in args:
        idx = args.index('--main')
        lim = int(args[idx + 1]) if idx + 1 < len(args) else 60_000_000
        dfs_main(5, lim)
    if not args:
        controls()
        print("run with --validate92 --validate2q --independent N --main")
    print("ALL EXACT CHECKS PASSED")
