"""Track A, 30 Dec 2026 evening (extra): uniform T-window at m_loc=93?

Question: afternoon chain forced K in {q, 2q} at m_loc=93
(q = 205632218873398596256), modulo cited inputs.  Can a uniform
T-window over the K range generalise the K=q residue DFS that
excluded m_loc=92 to both cases K=q and K=2q at m_loc=93?

Pre-registered criteria
-----------------------
- Derive, for t in {1,2} (K=t*q), the exact forced S window, the
  pair window T_(1)+T_(2) (two smallest local minima), and the
  single-minimum window T_(1).  A window uniform over the interval
  [q,2q] (rather than parametric in t) is NOT claimed: the forced
  S uses A/K=p/q exactly, and intermediate K were already excluded
  by the Farey step.
- t=2: if the residue DFS (successor thresholds b_j >= T_{j+1},
  as at m_loc=92) exhausts with zero survivors at depth J=2 or 3,
  K=2q is excluded modulo the cited inputs below.  If a survivor
  class/member exists, this DFS does not exclude K=2q.
- t=1: test the b_0-only generalisation (weak T_(1) window +
  counting constraints on b_0..b_J).  A single concrete member
  satisfying all those constraints proves that constraint set
  cannot exclude K=q (it is NOT a cycle and NOT a counterexample
  to Collatz); absence of such a member in search proves nothing.
- Controls: 3n-1 cycle {5,7} and negative cycle {-5,-7} must fail
  the sign-sensitive inputs; relaxed-threshold / J=1 runs for t=2
  must find survivors (non-vacuity); random transition checks.

Cited / assumed inputs (not proved here): verification X0=2^71;
afternoon Farey conclusion K in {q,2q} at m_loc=93 (itself modulo
the Simons-de Weger upper-bound formula evaluated at m=93, only
for the between-convergents case); counting lemma and S identity
from extra6 / trackA_kq_2026-12-30 (paper).  Exact Fraction
arithmetic for every load-bearing inequality; floats only print
and guess search candidates, each checked exactly.
No proof of the Collatz conjecture and no novelty claim.
"""
import math, random, sys
from fractions import Fraction
from collections import Counter

# ---------- ln enclosures, delta, gap ----------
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
X0 = 2 ** 71
q = 205632218873398596256
p = 325919355854421968365
gap_lo = Fraction(p, q) - d_hi
gap_hi = Fraction(p, q) - d_lo
assert gap_lo > 0
MLOC = 93

def G(r):
    return (D ** (MLOC - r + 1) - 1) / (D - 1) + (r - 1)

def Thr(t, r):
    """Counting threshold: x_(r) >= t*q/G(r), x=log2(n+1)."""
    return Fraction(t * q) / G(r)

# tenth brackets, guessed by float, verified exact
bracket = {}
for t in (1, 2):
    for r in range(1, 13):
        t10 = math.floor(float(Thr(t, r)) * 10)
        while not (Fraction(t10, 10) < Thr(t, r)):
            t10 -= 1
        while not (Thr(t, r) < Fraction(t10 + 1, 10)):
            t10 += 1
        bracket[(t, r)] = t10

def floor_root_pow2(b10):
    """floor(2^(b10/10)) exactly."""
    lo, hi = 1 << (b10 // 10), 1 << (b10 // 10 + 2)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 10 <= 2 ** b10:
            lo = mid
        else:
            hi = mid
    assert lo ** 10 <= 2 ** b10 < (lo + 1) ** 10
    return lo

def rest_bound(t, r_start):
    """Sum_{r>=r_start} T_(r) upper bound: T(n)<3/n, n_(r)+1>2^Thr,
    and every cycle block n>X0 (cited verification + nontriviality)."""
    total = Fraction(0)
    for r in range(r_start, MLOC + 1):
        if r < 13:
            s = floor_root_pow2(bracket[(t, r)])   # n_(r) >= s
            total += Fraction(3, max(X0 + 1, s))
        else:
            e = min(math.floor(float(Thr(t, r))) if r < 20 else 400, 400)
            assert Fraction(e) < Thr(t, r)
            total += Fraction(3, max(X0 + 1, 1 << e))
    return total

# ---------- windows per t ----------
# Ratio lemma: T_(2) <= 3/n_(2) <= 3/n_(1), T_(1) > 1/(n_(1)+1)
# (f(k)>=1), n_(1) >= X0+1  =>  T_(2) < RATIO * T_(1).
RATIO = 3 * Fraction(X0 + 2, X0 + 1)
windows = {}
for t in (1, 2):
    S_lo = 3 * t * q * ln2_lo * gap_lo
    S_hi = 3 * t * q * ln2_hi * gap_hi / (1 - Fraction(1, 6 * X0))
    rest3 = rest_bound(t, 3)
    rest2 = rest_bound(t, 2)
    pair_lo, pair_hi = S_lo - rest3, S_hi
    # T_(1): from pair+ratio, and from S-rest2 (sharp only for t=2)
    T1_lo = max(pair_lo / (1 + RATIO), S_lo - rest2)
    T1_hi = S_hi
    glo = max(Fraction(X0 + 1), 1 / S_hi)     # n_(1) >= glo (n+1>1/S_hi)
    ghi = 3 / T1_lo                            # n_(1) < ghi
    windows[t] = dict(S_lo=S_lo, S_hi=S_hi, rest2=rest2, rest3=rest3,
                      pair_lo=pair_lo, pair_hi=pair_hi,
                      T1_lo=T1_lo, T1_hi=T1_hi, glo=glo, ghi=ghi)
    print(f"t={t} K={t}q: Thr " + " ".join(
        f"T{r}~{float(Thr(t,r)):.2f}" for r in range(2, 7)))
    print(f"  S*X0 in ({float(S_lo*X0):.12f},{float(S_hi*X0):.12f})"
          f"  rest2*X0<={float(rest2*X0):.6g} rest3*X0<={float(rest3*X0):.6g}")
    print(f"  pair (T1+T2)*X0 in [{float(pair_lo*X0):.12f},"
          f"{float(pair_hi*X0):.12f}]")
    print(f"  T1*X0 in [{float(T1_lo*X0):.12f},{float(T1_hi*X0):.12f}]"
          f"  n1/X0 in [{float(glo/X0):.6f},{float(ghi/X0):.6f})"
          f"  x1<log2(ghi+1)~{math.log2(float(ghi)+1):.4f}")

w1, w2 = windows[1], windows[2]
# exact headline brackets
assert Fraction(630489, 10**6) < w1['S_lo'] * X0 < w1['S_hi'] * X0 \
    < Fraction(630490, 10**6)
assert Fraction(488, 1000) < w1['pair_lo'] * X0 < Fraction(489, 1000)
assert Fraction(122, 1000) < w1['T1_lo'] * X0 < Fraction(123, 1000)
assert Fraction(1586, 1000) * X0 < w1['glo'] and w1['ghi'] < Fraction(246, 10) * X0
assert Fraction(1260978, 10**6) < w2['T1_lo'] * X0
assert w2['ghi'] < Fraction(238, 100) * X0 and w2['glo'] == X0 + 1
assert w2['rest2'] * X0 < Fraction(2, 10**7)
print("window brackets verified exactly")

# Saturation margins: x_b0 <= log2(ghi+1) < xmax_int (integer bound),
# x_next <= delta*x < D*x (paper, trackA_kq).  Check D^j*xmax < Thr.
for t, xmax in ((2, 73),):
    assert windows[t]['ghi'] + 1 < 2 ** xmax
    print(f"t={t}: x_b0<{xmax}; " + "; ".join(
        f"D^{j}*{xmax}={float(D**j*xmax):.2f} vs Thr{j+2}={float(Thr(t,j+2)):.2f}"
        for j in range(0, 4)))
# t=2 saturation (b_j >= Thr_{j+1}): need x_b0<Thr2, D*x_b0<Thr3, ...
for j in range(0, 6):
    assert D ** j * 73 < Thr(2, j + 2), j
print("t=2 saturation D^j*73 < Thr_{j+2} verified exactly, j=0..5"
      " => b_j >= Thr_{j+1} (counting allowance matches)")
# t=1: the same chain is one index behind the allowance:
# b_0..b_j are j+1 blocks with x <~ Thr_{j+3}, allowance j+2.
for j in range(0, 4):
    print(f"  t=1 j={j}: D^{j}*76={float(D**j*76):.2f}"
          f" Thr_{j+3}={float(Thr(1,j+3)):.2f}"
          f" blocks={j+1} allowance below Thr_{j+3}={j+2} (one spare)")

# ---------- block machinery ----------
def f_k(k):
    return 3 * (1 - Fraction(2, 3) ** k)

def v2(n):
    assert n != 0
    return (n & -n).bit_length() - 1

def next_block(n):
    k = v2(n + 1); a = (n + 1) >> k
    ell = v2(a * 3 ** k - 1)
    return (a * 3 ** k - 1) >> ell, k, ell

def T_exact(n):
    k = v2(n + 1)
    return sum(Fraction(1 << s, 3 ** s * (n + 1) - (1 << s))
               for s in range(k))

def progression_bounds(lo, hi, M, r):
    lo_i, hi_i = math.ceil(lo), math.floor(hi)
    if lo_i > hi_i:
        return None
    mod = 1 << M
    first = lo_i + ((r - lo_i) % mod)
    if first > hi_i:
        return None
    last = first + ((hi_i - first) // mod) * mod
    return first, last

def threshold_status(t, L, U, r, shift10=0):
    """need x>=Thr(t,r) for n in [L,U]: prune/pass/straddle (exact)."""
    t10 = bracket[(t, r)] + shift10
    def log2_floor(fr):
        return fr.numerator.bit_length() - fr.denominator.bit_length()
    if log2_floor(U + 1) * 10 < t10 - 10:
        return 'prune'
    if log2_floor(L + 1) * 10 > t10 + 11:
        return 'pass'
    if (U + 1) ** 10 <= 2 ** t10:
        return 'prune'
    if (L + 1) ** 10 >= 2 ** (t10 + 1):
        return 'pass'
    return 'straddle'

# ---------- t=2 DFS (adapted from trackA_kq_2026-12-30.py) ----------
T = 2
glo, ghi, T1_lo, T1_hi = w2['glo'], w2['ghi'], w2['T1_lo'], w2['T1_hi']

def exact_chain_t2(n, J, shift10=0):
    k0 = v2(n + 1); f = f_k(k0)
    if f / n < T1_lo or f / (n + 1) > T1_hi:
        return 'prune:T-window'
    if not (f / (n + 1) >= T1_lo and f / n <= T1_hi):
        Tv = T_exact(n)
        if Tv < T1_lo or Tv > T1_hi:
            return 'prune:T-window-exact'
    cur, borderline = n, None
    for j in range(1, J + 1):
        cur, k, ell = next_block(cur)
        st = threshold_status(T, Fraction(cur), Fraction(cur), j + 1, shift10)
        if st == 'prune':
            return f'prune:threshold-b{j}'
        if st == 'straddle' and borderline is None:
            borderline = f'borderline:b{j}'
    return borderline or 'survivor-exact'

def simulate_t2(M, r, J, shift10=0):
    pb = progression_bounds(glo, ghi, M, r)
    if pb is None:
        return 'prune:interval', None
    if pb[0] == pb[1]:
        return exact_chain_t2(pb[0], J, shift10), ('exact', pb[0])
    if (r + 1) % (1 << M) == 0:
        return 'undecided', 'k0>=M'
    k0 = v2(r + 1)
    if (1 << k0) > ghi + 1:
        return 'prune:k0-magnitude', None
    f = f_k(k0)
    lo_k = max(glo, f / T1_hi - 1)
    hi_k = min(ghi, f / T1_lo)
    pb = progression_bounds(lo_k, hi_k, M, r)
    if pb is None:
        return 'prune:T-window', None
    L, U = Fraction(pb[0]), Fraction(pb[1])
    residue, P, straddle = r, M, False
    for j in range(0, J):
        if j >= 1:
            st = threshold_status(T, L, U, j + 1, shift10)
            if st == 'prune':
                return f'prune:threshold-b{j}', None
            if st == 'straddle':
                straddle = True
        if P == 0 or (residue + 1) % (1 << P) == 0:
            return 'undecided', f'k{j} undetermined'
        k = v2(residue + 1)
        if Fraction(1 << k) > U + 1:
            return f'prune:k-magnitude-b{j}', None
        Pa = P - k
        if Pa == 0:
            return 'undecided', f'ell{j} undetermined'
        a_res = ((residue + 1) >> k) % (1 << Pa)
        b_mod = (a_res * pow(3, k, 1 << Pa)) % (1 << Pa)
        if b_mod == 1:
            alpha = Fraction(3 ** k, 1 << (k + Pa))
            beta = Fraction(3 ** k - (1 << k), 1 << (k + Pa))
            U_next = alpha * U + beta
            if threshold_status(T, Fraction(0), U_next, j + 2, shift10) == 'prune':
                return f'prune:threshold-b{j+1}-ell-large', None
            return 'undecided', f'ell{j}>={Pa}'
        ell = v2(b_mod - 1)
        if Fraction(1 << (ell + k)) > (U + 1) * 3 ** k:
            return f'prune:ell-magnitude-b{j}', None
        alpha = Fraction(3 ** k, 1 << (k + ell))
        beta = Fraction(3 ** k - (1 << k), 1 << (k + ell))
        L, U = alpha * L + beta, alpha * U + beta
        residue = ((a_res * 3 ** k - 1) >> ell) % (1 << (Pa - ell))
        P = Pa - ell
    st = threshold_status(T, L, U, J + 1, shift10)
    if st == 'prune':
        return f'prune:threshold-b{J}', None
    if st == 'straddle':
        straddle = True
    mod = 1 << M
    g_lo, g_hi = f / T1_hi, f / T1_lo - 1
    pb_g = progression_bounds(max(g_lo, lo_k), min(g_hi, hi_k), M, r)
    if pb_g is not None:
        cands = [pb_g[1]]
        n = pb_g[1] + mod
        while n <= pb[1]:
            cands.append(n); n += mod
            if len(cands) > 5:
                return 'undecided', 'too many members above guaranteed interval'
        main_cand = pb_g[1]
    else:
        cands = list(range(pb[0], pb[1] + 1, mod))
        if len(cands) > 10:
            return 'undecided', 'member enumeration too large'
        main_cand = None
    results = {}
    for n in cands:
        res = exact_chain_t2(n, J, shift10)
        results[n] = res
        if res.startswith('survivor'):
            return 'survivor', ('class', M, r, 'member', n, 'k0', k0)
        if res.startswith('borderline'):
            return res, ('class', M, r, 'member', n)
    if main_cand is not None:
        if results[main_cand].startswith('prune:threshold'):
            return 'prune:threshold-member', None
        return 'undecided', 'main member: ' + results[main_cand]
    return 'prune:all-members', None

def dfs_t2(J, shift10=0, node_limit=2_000_000, max_depth=90,
           stop_first=False):
    stack = [(1, 1)]; counts = Counter(); survivors = []
    nodes = 0; maxM = 0
    while stack:
        M, r = stack.pop(); nodes += 1; maxM = max(maxM, M)
        if nodes > node_limit:
            counts['node-limit'] += 1; break
        status, info = simulate_t2(M, r, J, shift10)
        if status == 'undecided':
            if M >= max_depth:
                counts['unresolved-depth'] += 1
                survivors.append((M, r, info))
            else:
                stack.append((M + 1, r)); stack.append((M + 1, r + (1 << M)))
        elif status.startswith('survivor') or status.startswith('borderline'):
            counts[status.split(':')[0]] += 1
            survivors.append((M, r, info, status))
            if stop_first:
                break
        else:
            counts[status] += 1
    return nodes, maxM, counts, survivors

# ---------- controls ----------
print("\n--- controls ---")
rng = random.Random(20261230)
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
print("direct block transition agrees on 2000 random odd n")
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
        ell_exact = v2(a * 3 ** k - 1)
        if b_mod == 1:
            assert ell_exact >= Pa; break
        ell = v2(b_mod - 1)
        assert ell == ell_exact
        cur = (a * 3 ** k - 1) >> ell
        residue = ((a_res * 3 ** k - 1) >> ell) % (1 << (Pa - ell))
        P = Pa - ell
        assert P == 0 or residue == cur % (1 << P)
        checked += 1
print(f"residue simulation agrees with exact on {checked} random block steps")

# 3n-1 / negative controls: (K,A)=(2,3), A/K=3/2<delta, n<<X0.
assert Fraction(3, 2) < d_lo
for name, cyc in (("3n-1 {5,7}", (5, 7)), ("3n+1 {-5,-7}", (-5, -7))):
    print(f"control {name}: A/K=3/2<delta, min={min(cyc)} not >X0,"
          " S-identity sign flips; windows/saturation do not apply")
    assert min(cyc) < X0

# non-vacuity for t=2: J=1 and relaxed thresholds must survive
nodes, maxM, counts, surv = dfs_t2(1, shift10=0, stop_first=True)
print(f"t=2 control J=1 shift=0: nodes={nodes} survivors={len(surv)} {surv[:1]}")
assert surv, "J=1 control found no survivor -- DFS bug suspected"
relaxed_surv = 0
for shift in (-30, -100):
    nodes, maxM, counts, surv = dfs_t2(2, shift10=shift, stop_first=True)
    print(f"t=2 control J=2 shift={shift/10}: nodes={nodes}"
          f" survivors={len(surv)} {surv[:1]}")
    relaxed_surv += len(surv)
print(f"  relaxed survivors found: {relaxed_surv} (margin evidence;"
      " non-vacuity is J=1 survivor + enumeration below)")

# ---------- main t=2 runs ----------
for J in (2, 3):
    nodes, maxM, counts, surv = dfs_t2(J)
    print(f"\nt=2 DFS J={J}: nodes={nodes} max_depth={maxM}")
    for key in sorted(counts):
        print(f"  {key:32s} {counts[key]}")
    print(f"  survivors/borderline/unresolved: {len(surv)} {surv[:5]}")
    if not surv:
        print(f"  RESULT t=2 J={J}: exhausted, K=2q excluded modulo"
              " cited inputs + counting/S identity.")

# ---------- t=2 independent enumeration (cross-check of DFS) ----------
# b_1+1 < 2*(n_0+1)*(3/2)^k0 and x_b0<73, delta<317/200 give
# x_b1 < 74 + (117/200)*k0;  x_b1>=Thr(2,2)>95.1 forces k0>=37
# (74+117*36/200=95.06<95.1, exact).  For k0>=37 the T-window
# interval contains only finitely many a0 (n0=a0*2^k0-1, a0 odd);
# enumerate them all and check T-window + b_1,b_2 thresholds exactly.
assert 74 + Fraction(117, 200) * 36 < Fraction(951, 10) < Thr(2, 2)
enum_cands = 0; enum_surv = []
for k0 in range(37, 80):
    f = f_k(k0)
    lo_k = max(glo, f / T1_hi - 1); hi_k = min(ghi, f / T1_lo)
    a_lo = math.ceil((lo_k + 1) / (1 << k0))
    a_hi = math.floor((hi_k + 1) / (1 << k0))
    if a_lo % 2 == 0:
        a_lo += 1
    for a in range(a_lo, a_hi + 1, 2):
        n0 = a * (1 << k0) - 1
        enum_cands += 1
        if exact_chain_t2(n0, 2) == 'survivor-exact':
            enum_surv.append(n0)
print(f"\nt=2 enumeration k0>=37: {enum_cands} candidates in T-window,"
      f" survivors at J=2: {len(enum_surv)}")
assert not enum_surv

# ---------- t=1: concrete member vs b_0-only constraints ----------
print("\n--- t=1 b_0-only constraint set: concrete member search ---")
# Constraints used: n0 in [glo,ghi), T(n0) in [T1_lo,T1_hi] (weak,
# from pair+ratio), and counting: among b_0..b_J at most r-1 blocks
# below Thr(1,r) for every r>=3 (exact below/above via brackets;
# straddling members are rejected, so a found member is clean).
def below_thr(n, r):
    """True if x<Thr(1,r) certified, False if x>=Thr certified, else None."""
    t10 = bracket[(1, r)]
    bl = (n + 1).bit_length() - 1  # 2^bl <= n+1 < 2^(bl+1)
    if (bl + 1) * 10 <= t10:
        return True
    if bl * 10 >= t10 + 1:
        return False
    if (n + 1) ** 10 <= 2 ** t10:
        return True
    if (n + 1) ** 10 >= 2 ** (t10 + 1):
        return False
    return None

def member_t1_ok(n0, J):
    if not (w1['glo'] <= n0 < w1['ghi']):
        return False, None
    k0 = v2(n0 + 1); f = f_k(k0)
    if f / n0 < w1['T1_lo'] or f / (n0 + 1) > w1['T1_hi']:
        return False, None
    if f / (n0 + 1) >= w1['T1_lo'] and f / n0 <= w1['T1_hi']:
        Tv = None  # T-window certified by f-bounds; exact not needed
    else:
        Tv = T_exact(n0)
        if not (w1['T1_lo'] <= Tv <= w1['T1_hi']):
            return False, None
    chain = [n0]; cur = n0
    for _ in range(J):
        cur, k, ell = next_block(cur); chain.append(cur)
    for r in range(3, J + 4):
        flags = [below_thr(n, r) for n in chain]
        if any(f is None for f in flags):
            return False, None
        if sum(flags) > r - 1:
            return False, None
    return True, (chain, Tv)

found = {}
trials = 0
rng1 = random.Random(93)
while len(found) < 3 and trials < 20000:
    trials += 1
    k0 = rng1.randrange(4, 40)
    # a odd, n0=a*2^k0-1 in window: a ~ U[X0,24X0]/2^k0
    lo_a = max(1, int(w1['glo']) >> k0)
    hi_a = int(w1['ghi']) >> k0
    if hi_a <= lo_a:
        continue
    a = rng1.randrange(lo_a, hi_a) | 1
    n0 = a * (1 << k0) - 1
    ok, info = member_t1_ok(n0, 5)
    if ok and n0 not in found:
        found[n0] = info
print(f"searched {trials} candidates, found {len(found)} clean members"
      " satisfying t=1 b_0-only constraints to J=5")
for n0, (chain, Tv) in list(found.items())[:3]:
    print(f"  n0={n0} n0/X0={n0/X0:.4f} k0={v2(n0+1)}"
          f" T*X0={float(Tv*X0) if Tv is not None else -1:.6f} chain x="
          + ",".join(f"{math.log2(n+1):.2f}" for n in chain))
print("  (random member search is exploratory only)")
# pair-window companion: abstract c>=n0, c not in chain, with
# T(n0)+T(c) in pair window (existence only; c is not a cycle block)
n0, (chain, Tv) = next(iter(found.items())) if found else (None, (None, None))
need_lo, need_hi = (w1['pair_lo'] - Tv, w1['pair_hi'] - Tv) if found else (Fraction(1), Fraction(0))
if found:
    print(f"  companion need T(c)*X0 in [{float(need_lo*X0):.6f},"
          f"{float(need_hi*X0):.6f}]")
comp = None
for k_c in range(1, 80):
    # c=a*2^k_c-1, T(c)~f(k_c)/c; scan a near f/need_mid
    if need_hi <= 0:
        break
    mid = (need_lo + need_hi) / 2
    a_est = int(f_k(k_c) / mid) >> k_c
    for a in range(max(1, a_est - 3), a_est + 4):
        if a % 2 == 0:
            continue
        c = a * (1 << k_c) - 1
        if c < n0 or c in chain:
            continue
        Tc = T_exact(c)
        if need_lo <= Tc <= need_hi:
            comp = (c, k_c, Tc); break
    if comp:
        break
print(f"  abstract companion c: {comp[0] if comp else None}"
      + (f" c/X0={comp[0]/X0:.4f} k={comp[1]} T(c)*X0={float(comp[2]*X0):.6f}"
         if comp else " (none found in scan)"))

# conditional-window uniform bound: max_k f(k)/Tlo(k) < 12.3*X0
for k0 in range(1, 90):
    f = f_k(k0)
    ratio_k0 = 3 * Fraction(X0 + 2, X0 + 1) / f
    Tlo_k0 = max(w1['T1_lo'], w1['pair_lo'] / (1 + ratio_k0))
    assert f / Tlo_k0 < Fraction(123, 10) * X0, k0
print("t=1 conditional window: n1 < 12.3*X0 for every k0"
      " (x_b0<74.62, D*x_b0<118.3<Thr4=119.57)")

# ---------- t=1 DFS with counting (disjunctive) constraints ----------
# Valid constraints: b_0..b_J distinct blocks; at most r-1 blocks
# in total below Thr(1,r), for every r>=3.  Prune a residue class
# only if interval upper bounds certify >r-1 of b_0..b_J below
# Thr(1,r) for some r, or T-window infeasibility, or the largest
# guaranteed-T member cleanly fails counting (smaller members give
# smaller successors under the same affine maps).  Survivor only
# via a concrete member passing member_t1_ok exactly.
def _below_cert(U, t10):
    # x=log2(n+1) < Thr certified if U+1 <= 2^(t10/10)
    bl = (U + 1).numerator.bit_length() - (U + 1).denominator.bit_length()
    if bl * 10 < t10 - 10:
        return True
    if bl * 10 > t10 + 11:
        return False
    return (U + 1) ** 10 <= 2 ** t10

def counting_prune(intervals, J, ks=None):
    # positions 0..J; beyond simulated intervals use climb bound
    # x_{j+s} <= D^s * x_j (x_next <= delta*x < D*x), with
    # x_last < bit_length bound of U_last+1.
    last = len(intervals) - 1
    U_last = intervals[-1][1]
    xmax_last = (U_last + 1).numerator.bit_length() \
        - (U_last + 1).denominator.bit_length() + 1
    for r in range(3, J + 4):
        t10 = bracket[(1, r)]
        below = 0
        for j in range(J + 1):
            if j <= last:
                if _below_cert(intervals[j][1], t10):
                    below += 1
            elif D ** (j - last) * xmax_last * 10 <= t10:
                below += 1
        if below > r - 1:
            return f'prune:counting-r{r}'
    # Distance cases for c=n_(2) (J=3): either c=b_d, d=1..3, with
    # pair window on T(b_0)+T(b_d), b_d>=b_0, other successors >=b_d
    # and remaining-block thresholds min>=Thr3, max>=Thr4; or c not
    # among b_1..b_3, when b_1,b_2,b_3 are remaining blocks (r>=3):
    # all >=Thr3, at least two >=Thr4, at least one >=Thr5.
    # Prune only if every case is interval-infeasible.
    if J == 3:
        def below_pos(j, r):
            t10 = bracket[(1, r)]
            if j <= last:
                return _below_cert(intervals[j][1], t10)
            return D ** (j - last) * xmax_last * 10 <= t10
        def T_interval(j):
            if j > last or intervals[j][0] <= 0:
                return None
            L, U = intervals[j]
            if ks is not None and j < len(ks):
                fj = f_k(ks[j]); return (fj / (U + 1), fj / L)
            return (Fraction(1) / (U + 1), Fraction(3) / L)
        T0 = T_interval(0)
        feasible = False
        for d in (1, 2, 3):
            rem = [j for j in (1, 2, 3) if j != d]
            if any(below_pos(j, 3) for j in rem):
                continue
            if all(below_pos(j, 4) for j in rem):
                continue
            Td = T_interval(d)
            if Td is not None and T0 is not None:
                if T0[1] + Td[1] < w1['pair_lo'] or \
                        T0[0] + Td[0] > w1['pair_hi']:
                    continue
            if d <= last:
                if intervals[d][1] < intervals[0][0]:
                    continue
                if any(j <= last and intervals[j][1] < intervals[d][0]
                       for j in rem):
                    continue
            feasible = True; break
        if not feasible:
            rem = [1, 2, 3]
            if not any(below_pos(j, 3) for j in rem) and \
                    sum(not below_pos(j, 4) for j in rem) >= 2 and \
                    any(not below_pos(j, 5) for j in rem):
                feasible = True
        if not feasible:
            return 'prune:distance-cases'
    return None

def simulate_t1(M, r, J):
    glo1, ghi1 = w1['glo'], w1['ghi']
    Tlo1, Thi1 = w1['T1_lo'], w1['T1_hi']
    pb = progression_bounds(glo1, ghi1, M, r)
    if pb is None:
        return 'prune:interval', None
    if pb[0] == pb[1]:
        ok, info = member_t1_ok(pb[0], J)
        return ('survivor' if ok else 'prune:exact-member'), ('exact', pb[0])
    if (r + 1) % (1 << M) == 0:
        return 'undecided', 'k0>=M'
    k0 = v2(r + 1)
    if (1 << k0) > ghi1 + 1:
        return 'prune:k0-magnitude', None
    f = f_k(k0)
    # conditional ratio: T_(2)/T_(1) < 3*(n1+1)/(f(k0)*n1)
    #   <= 3*(X0+2)/(f(k0)*(X0+1)), so T1 >= pair_lo/(1+ratio_k0).
    # This halves the n1 window for k0>=2 (x_b0<74.62 uniformly).
    ratio_k0 = 3 * Fraction(X0 + 2, X0 + 1) / f
    Tlo_k0 = max(Tlo1, w1['pair_lo'] / (1 + ratio_k0))
    lo_k = max(glo1, f / Thi1 - 1); hi_k = min(ghi1, f / Tlo_k0)
    pb = progression_bounds(lo_k, hi_k, M, r)
    if pb is None:
        return 'prune:T-window', None
    L, U = Fraction(pb[0]), Fraction(pb[1])
    intervals = [(L, U)]; ks = []
    residue, P = r, M
    for j in range(J):
        if P == 0 or (residue + 1) % (1 << P) == 0:
            cp = counting_prune(intervals, J, ks)
            if cp:
                return cp + '-climb', None
            return 'undecided', f'k{j} undetermined'
        k = v2(residue + 1); ks.append(k)
        if Fraction(1 << k) > U + 1:
            return f'prune:k-magnitude-b{j}', None
        Pa = P - k
        if Pa == 0:
            cp = counting_prune(intervals, J, ks)
            if cp:
                return cp + '-climb', None
            return 'undecided', f'ell{j} undetermined'
        a_res = ((residue + 1) >> k) % (1 << Pa)
        b_mod = (a_res * pow(3, k, 1 << Pa)) % (1 << Pa)
        if b_mod == 1:
            alpha = Fraction(3 ** k, 1 << (k + Pa))
            beta = Fraction(3 ** k - (1 << k), 1 << (k + Pa))
            cp = counting_prune(intervals + [(Fraction(0), alpha * U + beta)], J, ks)
            if cp:
                return cp + '-ell-large', None
            return 'undecided', f'ell{j}>={Pa}'
        ell = v2(b_mod - 1)
        if Fraction(1 << (ell + k)) > (U + 1) * 3 ** k:
            return f'prune:ell-magnitude-b{j}', None
        alpha = Fraction(3 ** k, 1 << (k + ell))
        beta = Fraction(3 ** k - (1 << k), 1 << (k + ell))
        L, U = alpha * L + beta, alpha * U + beta
        intervals.append((L, U))
        residue = ((a_res * 3 ** k - 1) >> ell) % (1 << (Pa - ell))
        P = Pa - ell
    cp = counting_prune(intervals, J, ks)
    if cp:
        return cp, None
    mod = 1 << M
    g_lo, g_hi = f / Thi1, f / Tlo_k0 - 1
    pb_g = progression_bounds(max(g_lo, lo_k), min(g_hi, hi_k), M, r)
    if pb_g is not None:
        cands = [pb_g[1]]
        n = pb_g[1] + mod
        while n <= pb[1]:
            cands.append(n); n += mod
            if len(cands) > 5:
                return 'undecided', 'too many members above guaranteed interval'
        main_cand = pb_g[1]
    else:
        cands = list(range(pb[0], pb[1] + 1, mod))
        if len(cands) > 10:
            return 'undecided', 'member enumeration too large'
        main_cand = None
    for n in cands:
        ok, info = member_t1_ok(n, J)
        if ok:
            return 'survivor', ('class', M, r, 'member', n, 'k0', k0)
    if main_cand is not None:
        # clean counting failure of largest guaranteed member prunes
        chain = [main_cand]; cur = main_cand
        for _ in range(J):
            cur, kk, ee = next_block(cur); chain.append(cur)
        for rr in range(3, J + 4):
            flags = [below_thr(n, rr) for n in chain]
            if all(fl is not None for fl in flags) and sum(flags) > rr - 1:
                return 'prune:counting-member', None
        return 'undecided', 'main member straddle/pass-interval'
    return 'prune:all-members', None

def dfs_t1(J, node_limit=400_000, max_depth=90, stop_first=True):
    stack = [(1, 1)]; counts = Counter(); survivors = []
    nodes = 0; maxM = 0
    while stack:
        M, r = stack.pop(); nodes += 1; maxM = max(maxM, M)
        if nodes % 50000 == 0:
            print(f"  t=1 J={J} ... nodes={nodes} stack={len(stack)}"
                  f" counts={dict(counts)}", flush=True)
        if nodes > node_limit:
            counts['node-limit'] += 1; break
        status, info = simulate_t1(M, r, J)
        if status == 'undecided':
            if M >= max_depth:
                counts['unresolved-depth'] += 1
                survivors.append((M, r, info))
            else:
                stack.append((M + 1, r)); stack.append((M + 1, r + (1 << M)))
        elif status.startswith('survivor'):
            counts['survivor'] += 1
            survivors.append((M, r, info, status))
            if stop_first:
                break
        else:
            counts[status] += 1
    return nodes, maxM, counts, survivors

for J in (3,):
    nodes, maxM, counts, surv = dfs_t1(J)
    print(f"\nt=1 DFS J={J}: nodes={nodes} max_depth={maxM}")
    for key in sorted(counts):
        print(f"  {key:32s} {counts[key]}")
    print(f"  survivors/unresolved: {len(surv)} {surv[:3]}")
    if surv and surv[0][-1] == 'survivor':
        print(f"  RESULT t=1 J={J}: concrete member satisfies b_0-only"
              " constraints; this constraint set does not exclude K=q.")
    elif 'node-limit' in counts or surv:
        print(f"  RESULT t=1 J={J}: inconclusive (node/depth limit);"
              " no survivor in explored nodes, not exhausted.")
    else:
        print(f"  RESULT t=1 J={J}: exhausted; K=q excluded modulo"
              " cited inputs + counting/S identity.")
    if surv or 'node-limit' in counts:
        break


print("\nALL EXACT CHECKS PASSED")
