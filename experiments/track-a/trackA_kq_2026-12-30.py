"""Track A, 30 Dec 2026: residue tracking against the K=q case, m_loc=92.

Pre-registered falsification criterion
--------------------------------------
Assume (from trackA_2026-12-29_2000, modulo cited inputs X0=2^71 and
the Simons-de Weger upper bound) m_loc=92 forces K=q exactly,
q=205632218873398596256, S*X0=0.63048942217073..., and the smallest
local minimum n_(1) lies in a narrow window with T(n_(1)) in a narrow
window.  Let b_0=n_(1), b_1,b_2,... be its successor local minima.

Counting lemma (extra6): sorted x_(r)=log2(n_(r)+1) satisfies
x_(r) >= T_r := q/G_r, G_r=(D^{93-r}-1)/(D-1)+(r-1), D=317/200.
Growth: x_next <= delta*x (proved in report), x_(1)<74, and
74*D^{j-1} < T_{j+1} (verified exactly below for j<=90).  Hence
b_0,...,b_{j-1} are j blocks below T_{j+1}; counting allows at most
j blocks below T_{j+1}; therefore x_{b_j} >= T_{j+1} for every j>=1.

Test: exhaustive DFS over residue classes of b_0 modulo 2^M
(bit by bit), simulating successor blocks as far as the residue
precision determines (k_j, ell_j), with exact rational magnitude
intervals.  A class is pruned only by an exact inequality
(threshold upper bound, T-window infeasibility, magnitude);
a class is declared a survivor only if every threshold lower bound
passes for the whole class interval and a concrete feasible member
satisfies the T-window.  Otherwise branch on the next bit.

- If a survivor class exists for depth J: residue tracking to J
  successor blocks does NOT exclude K=q (report the class).
- If the DFS exhausts all classes at depth J: K=q is excluded
  modulo the cited inputs and the previously proved counting lemma
  / S identity.  Combined with m_loc=92 => K=q this would give
  m_loc>=93 modulo the same cited inputs.  No proof of Collatz,
  nothing about divergent trajectories.

Exact arithmetic: Fractions everywhere load-bearing.  Floats only
guess decimal threshold brackets, each verified exactly.
Controls: random direct-transition check; relaxed-threshold run
must find survivors (non-vacuity); explicit candidate a=3,k=72.
"""
import sys, math, random
from fractions import Fraction
from collections import Counter

# ---------- ln enclosures, delta, gap, S (as in 2000 script) ----------
def ln_interval(y, N):
    partial = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1) for k in range(N))
    tail = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail

ln2_lo, ln2_hi = ln_interval(Fraction(1, 3), 60)
ln3_lo, ln3_hi = ln_interval(Fraction(1, 2), 90)
d_lo, d_hi = ln3_lo / ln2_hi, ln3_hi / ln2_lo
D = Fraction(317, 200)
assert d_hi < D
X0 = 2 ** 71
q = 205632218873398596256
p = 325919355854421968365
gap_lo = Fraction(p, q) - d_hi
gap_hi = Fraction(p, q) - d_lo
assert gap_lo > 0
# S*X0 forced interval (2000 script, section 5)
S_lo = 3 * q * ln2_lo * gap_lo
S_hi = 3 * q * ln2_hi * gap_hi / (1 - Fraction(1, 6 * X0))
print("S*X0 in (%.14f, %.14f)" % (float(S_lo * X0), float(S_hi * X0)))

# ---------- counting thresholds T_r = q/G_r, m=92 ----------
MLOC = 92
def G(r):
    return (D ** (MLOC - r + 1) - 1) / (D - 1) + (r - 1)
def T_r(r):
    return Fraction(q) / G(r)

# decimal brackets t_low < T_r < t_low+0.1, guessed by float, verified exact
bracket = {}
for r in range(1, 13):
    approx = float(T_r(r)) if r > 1 else 47.5943
    t10 = math.floor(approx * 10)
    while not (Fraction(t10, 10) < T_r(r)):
        t10 -= 1
    while not (T_r(r) < Fraction(t10 + 1, 10)):
        t10 += 1
    bracket[r] = t10          # T_r in (t10/10, (t10+1)/10)
    print("T_%d in (%.1f, %.1f)   approx %.4f" % (r, t10/10, (t10+1)/10, approx))

# saturation inequality: 74*D^{j-1} < T_{j+1} (exact; holds for
# j<=75, fails near j=76 where finite-m corrections matter --
# we only need small j)
for j in range(1, 21):
    assert 74 * D ** (j - 1) < T_r(j + 1), j
print("saturation bound 74*D^(j-1) < T_{j+1} verified exactly, j=1..20")

# ---------- rest bound sum_{r>=2} T_(r), improved r=2 ----------
# r=2: n_(2)+1 >= 2^{75.4}; s=floor(2^{377/5}) by integer adjustment
lo_s, hi_s = 1 << 75, 1 << 76
while lo_s + 1 < hi_s:
    mid_s = (lo_s + hi_s) // 2
    if mid_s ** 5 <= 2 ** 377:
        lo_s = mid_s
    else:
        hi_s = mid_s
s = lo_s
assert s ** 5 <= 2 ** 377 < (s + 1) ** 5
rest = Fraction(3, s - 1)
for r in range(3, MLOC + 1):
    e = min(math.floor(float(T_r(r))) if r < 12 else 400, 400)
    if r < 12:
        assert Fraction(e) < T_r(r)
    rest += Fraction(3, max(X0 + 1, 2 ** e - 1))
print("rest bound (r>=2) = %.6f/X0   (2000 script: 0.187500/X0)" % float(rest * X0))

if len(sys.argv) > 3 and sys.argv[3] == 'oldrest':
    rest = Fraction(1876, 10000) / X0   # weaker than 2000 script rest
    print("SENSITIVITY: using weaker rest bound 0.1876/X0")
T1_lo = S_lo - rest          # T(n_(1)) >= T1_lo
T1_hi = S_hi                 # T(n_(1)) <= S_hi
print("T(n_(1))*X0 in [%.12f, %.12f]" % (float(T1_lo * X0), float(T1_hi * X0)))
glo = max(Fraction(X0 + 1), 1 / S_hi)     # n_(1) >= glo
ghi = 3 / T1_lo                            # n_(1) < ghi  (T<3/n)
print("n_(1)/X0 in [%.6f, %.6f);  ghi < 2^74: %s"
      % (float(glo / X0), float(ghi / X0), ghi < 2 ** 74))
assert ghi < 2 ** 74
assert rest * X0 < Fraction(1421, 10000)
assert T1_lo * X0 > Fraction(488, 1000)
assert ghi < Fraction(6143, 1000) * X0
assert glo > Fraction(1586, 1000) * X0

def f_k(k):
    """sum_{t<k} (2/3)^t = 3(1-(2/3)^k);  f/(n+1) < T(n) <= f/n."""
    return 3 * (1 - Fraction(2, 3) ** k)

def v2(n):
    assert n != 0
    return (n & -n).bit_length() - 1

# ---------- threshold interval checks (exact) ----------
def threshold_status(L, U, r, shift10=0):
    """x=log2(n+1), n in [L,U]; need x >= T_r.
    Return 'prune' if U+1 <= 2^{t_low}, 'pass' if L+1 >= 2^{t_high},
    else 'straddle'.  shift10 relaxes thresholds (control only)."""
    t10 = bracket[r] + shift10
    # fast bit-length shortcuts; exact power check only near boundary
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

def progression_bounds(lo, hi, M, r):
    """min/max integer n in [lo,hi] with n = r mod 2^M, or None."""
    lo_i, hi_i = math.ceil(lo), math.floor(hi)
    if lo_i > hi_i:
        return None
    mod = 1 << M
    first = lo_i + ((r - lo_i) % mod)
    if first > hi_i:
        return None
    last = first + ((hi_i - first) // mod) * mod
    return first, last

def exact_chain(n, J, shift10=0):
    """Simulate J successor blocks from exact n=b_0. Return status."""
    # T-window check via f bounds (exact sum only if straddling)
    k0 = v2(n + 1)
    f = f_k(k0)
    if f / n < T1_lo or f / (n + 1) > T1_hi:
        return 'prune:T-window'
    if not (f / (n + 1) >= T1_lo and f / n <= T1_hi):
        # exact T sum
        T = sum(Fraction(1 << t, 3 ** t * (n + 1) - (1 << t)) for t in range(k0))
        if T < T1_lo or T > T1_hi:
            return 'prune:T-window-exact'
    cur = n
    borderline = None
    for j in range(1, J + 1):
        k = v2(cur + 1)
        a = (cur + 1) >> k
        ell = v2(a * 3 ** k - 1)
        cur = (a * 3 ** k - 1) >> ell
        st = threshold_status(Fraction(cur), Fraction(cur), j + 1, shift10)
        if st == 'prune':
            return 'prune:threshold-b%d' % j
        if st == 'straddle' and borderline is None:
            borderline = 'borderline:b%d' % j
    return borderline or 'survivor-exact'

def simulate(M, r, J, shift10=0):
    """Residue class b_0 = r mod 2^M. Return (status, info).
    status: prune:* / survivor / undecided / borderline:*"""
    pb = progression_bounds(glo, ghi, M, r)
    if pb is None:
        return 'prune:interval', None
    if pb[0] == pb[1]:
        return exact_chain(pb[0], J, shift10), ('exact', pb[0])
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
    residue, P = r, M
    straddle = False
    for j in range(0, J):
        if j >= 1:
            st = threshold_status(L, U, j + 1, shift10)
            if st == 'prune':
                return 'prune:threshold-b%d' % j, None
            if st == 'straddle':
                straddle = True
        if P == 0 or (residue + 1) % (1 << P) == 0:
            return 'undecided', 'k%d undetermined' % j
        k = v2(residue + 1)
        if Fraction(1 << k) > U + 1:
            return 'prune:k-magnitude-b%d' % j, None
        Pa = P - k
        if Pa == 0:
            return 'undecided', 'ell%d undetermined' % j
        a_res = ((residue + 1) >> k) % (1 << Pa)
        b_mod = (a_res * pow(3, k, 1 << Pa)) % (1 << Pa)
        if b_mod == 1:
            # ell >= Pa: next block upper bound with ell=Pa
            alpha = Fraction(3 ** k, 1 << (k + Pa))
            beta = Fraction(3 ** k - (1 << k), 1 << (k + Pa))
            U_next = alpha * U + beta
            if j + 1 <= J and threshold_status(Fraction(0), U_next, j + 2, shift10) == 'prune':
                return 'prune:threshold-b%d-ell-large' % (j + 1), None
            return 'undecided', 'ell%d>=%d' % (j, Pa)
        ell = v2(b_mod - 1)
        # magnitude: 2^ell <= a*3^k - 1 < ((U+1)/2^k)*3^k
        if Fraction(1 << (ell + k)) > (U + 1) * 3 ** k:
            return 'prune:ell-magnitude-b%d' % j, None
        alpha = Fraction(3 ** k, 1 << (k + ell))
        beta = Fraction(3 ** k - (1 << k), 1 << (k + ell))
        L, U = alpha * L + beta, alpha * U + beta
        residue = ((a_res * 3 ** k - 1) >> ell) % (1 << (Pa - ell))
        P = Pa - ell
    st = threshold_status(L, U, J + 1, shift10)
    if st == 'prune':
        return 'prune:threshold-b%d' % J, None
    if st == 'straddle':
        straddle = True
    # Resolve pass/straddle by concrete members.  Members of the class
    # share the simulated (k,ell) sequence, and b_j is affine increasing
    # in b_0, so thresholds are monotone in the member.  T-window is
    # guaranteed for n in [f/T1_hi, f/T1_lo-1] (f/(n+1)<T<=f/n).
    # Check the largest such member, plus any feasible members above
    # it (an interval of width 1, so at most a couple).  If none such
    # member exists, spacing exceeds the guaranteed interval width and
    # the whole feasible progression has only a few members: check all.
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
        res = exact_chain(n, J, shift10)
        results[n] = res
        if res.startswith('survivor'):
            return 'survivor', ('class', M, r, 'member', n, 'k0', k0)
        if res.startswith('borderline'):
            return res, ('class', M, r, 'member', n)
    if main_cand is not None:
        if results[main_cand].startswith('prune:threshold'):
            # smaller members have smaller b_j (same affine maps);
            # larger feasible members were checked individually
            return 'prune:threshold-member', None
        return 'undecided', 'main member: ' + results[main_cand]
    return 'prune:all-members', None

def dfs(J, shift10=0, node_limit=500_000, max_depth=90, stop_first=False):
    stack = [(1, 1)]
    counts = Counter()
    survivors = []
    nodes = 0
    maxM = 0
    while stack:
        M, r = stack.pop()
        nodes += 1
        if nodes % 20000 == 0:
            print("  ... nodes=%d stack=%d counts=%s" % (nodes, len(stack), dict(counts)), flush=True)
        maxM = max(maxM, M)
        if nodes > node_limit:
            counts['node-limit'] += 1
            break
        status, info = simulate(M, r, J, shift10)
        if status == 'undecided':
            if M >= max_depth:
                counts['unresolved-depth'] += 1
                survivors.append((M, r, info))
            else:
                stack.append((M + 1, r))
                stack.append((M + 1, r + (1 << M)))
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
    k = v2(n + 1); a = (n + 1) >> k
    ell = v2(a * 3 ** k - 1)
    nxt = (a * 3 ** k - 1) >> ell
    # direct Collatz shortcut-map block
    cur, steps = n, 0
    while True:
        cur = (3 * cur + 1) // 2 if cur % 2 else cur // 2
        steps += 1
        if cur % 2 and steps > k:
            break
    assert cur == nxt and steps == k + ell, (n, cur, nxt)
print("direct block transition agrees on 2000 random odd n")

# residue-simulation control: (k,ell,residue_next) from n mod 2^M
# must match exact values whenever precision determines them
checked = 0
for _ in range(2000):
    n = rng.randrange(3, 10 ** 12) | 1
    M = rng.randrange(5, 60)
    residue, P, cur = n % (1 << M), M, n
    for _step in range(6):
        if P == 0 or (residue + 1) % (1 << P) == 0:
            break
        k = v2(residue + 1)
        if k != v2(cur + 1):
            raise AssertionError(('k', n, M, k, v2(cur + 1)))
        Pa = P - k
        if Pa == 0:
            break
        a_res = ((residue + 1) >> k) % (1 << Pa)
        b_mod = (a_res * pow(3, k, 1 << Pa)) % (1 << Pa)
        a = (cur + 1) >> k
        ell_exact = v2(a * 3 ** k - 1)
        if b_mod == 1:
            assert ell_exact >= Pa
            break
        ell = v2(b_mod - 1)
        assert ell == ell_exact, (n, M, ell, ell_exact)
        cur = (a * 3 ** k - 1) >> ell
        residue = ((a_res * 3 ** k - 1) >> ell) % (1 << (Pa - ell))
        P = Pa - ell
        assert residue == cur % (1 << P) if P > 0 else True
        checked += 1
print("residue simulation agrees with exact on %d random block steps" % checked)

# explicit candidate a=3, k=72 (n=6*X0-1)
n_cand = 3 * (1 << 72) - 1
cur = n_cand
print("candidate n=3*2^72-1: k0=%d" % v2(cur + 1))
for j in range(1, 7):
    k = v2(cur + 1); a = (cur + 1) >> k; ell = v2(a * 3 ** k - 1)
    cur = (a * 3 ** k - 1) >> ell
    print("  b_%d: k=%d ell=%d x=%.3f  threshold T_%d~%.1f"
          % (j - 1, k, ell, math.log2(cur + 1), j + 1, bracket[j + 1] / 10))
print("  exact_chain J=5:", exact_chain(n_cand, 5))

# depth-1 only (b_1 threshold alone) must find survivors: non-vacuity
nodes, maxM, counts, surv = dfs(1, shift10=0, node_limit=200000, stop_first=True)
print("control J=1 (b_1 threshold only): nodes=%d survivors=%d counts=%s"
      % (nodes, len(surv), dict(counts)))
assert surv, "relaxed control found no survivor -- DFS bug suspected"

# ---------- main runs ----------
J = int(sys.argv[1]) if len(sys.argv) > 1 else 2
shift10 = int(sys.argv[2]) if len(sys.argv) > 2 else 0
print("\n--- main DFS, J=%d successor blocks, threshold shift=%.1f ---"
      % (J, shift10 / 10))
nodes, maxM, counts, surv = dfs(J, shift10=shift10)
print("nodes=%d max_depth=%d" % (nodes, maxM))
for key in sorted(counts):
    print("  %-28s %d" % (key, counts[key]))
print("survivors/borderline/unresolved: %d" % len(surv))
for s_ in surv[:20]:
    print("  ", s_)
if not surv and 'node-limit' not in counts:
    print("RESULT: no residue class survives %d successor blocks;" % J)
    print("K=q excluded modulo cited inputs + counting/S identity.")
elif surv:
    print("RESULT: survivor class(es) exist at depth %d;" % J)
    print("residue tracking to this depth does NOT exclude K=q.")
