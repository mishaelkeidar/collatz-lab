#!/usr/bin/env python3
"""
Track B (29 Dec 2026, late afternoon): bit-run distribution along Collatz orbits.

Accelerated map T(x) = (3x+1)/2^a, a = v2(3x+1), x odd.
Control map T-(x) = (3x-1)/2^a, a = v2(3x-1).

Run statistics of odd x (binary, no leading zeros):
  L     bit length
  R     number of maximal runs (R1 one-runs, R0 zero-runs; R = 2*R0+1)
  M     max run length (M1, M0 separately)
  lead  leading ones run length
  trail trailing ones run length = v2(x+1)

Sections:
  1. Assertions for the proved one-step lemmas (finite-state potential table
     for R(T) <= 3R(x); M(T) >= M(x)-2 etc. checked exhaustively to 2^18;
     trailing-ones countdown; explicit families).
  2. Exact enumeration: all odd L-bit starts, fixed horizon, size-matched
     comparison against random odd numbers of the same bit length
     (exact random-odd expectations / R-distribution).
  3. Clean Monte Carlo ensemble: random 256-bit odd starts, fixed horizon
     n=60, one element per orbit, paired random odd of the same bit length.
     Same for 3n-1. One-step transformation stratified by a.
  4. Conditioning traps: survivors (growth-conditioned), pooled small
     orbits to 1 (endpoint / indegree weighting).
  5. Horizon scan vs mantissa-rotation theory for the leading run;
     size scaling. (Section 5 code sits inside section 3.)
All randomness seeded. Exact integer arithmetic throughout.
"""
import itertools
import math
import random
from collections import Counter, defaultdict

rng = random.Random(20261229)

# ---------------------------------------------------------------- basics
def v2(n):
    return (n & -n).bit_length() - 1

def T(x):
    y = 3 * x + 1
    a = v2(y)
    return y >> a, a

def Tminus(x):
    y = 3 * x - 1
    a = v2(y)
    return y >> a, a

def stats(x):
    b = bin(x)[2:]
    rs = [(k, len(list(g))) for k, g in itertools.groupby(b)]
    return dict(
        L=len(b),
        R=len(rs),
        R0=sum(1 for k, _ in rs if k == '0'),
        M=max(v for _, v in rs),
        M1=max([v for k, v in rs if k == '1'] + [0]),
        M0=max([v for k, v in rs if k == '0'] + [0]),
        lead=rs[0][1],
        trail=rs[-1][1],
    )

KEYS = ['R', 'M', 'M1', 'M0', 'lead', 'trail']

def rand_odd(L):
    if L == 1:
        return 1
    return (1 << (L - 1)) | (rng.getrandbits(L - 2) << 1) | 1

def mean_sd_se(vals):
    n = len(vals)
    m = sum(vals) / n
    if n < 2:
        return m, 0.0, 0.0
    var = sum((v - m) ** 2 for v in vals) / (n - 1)
    return m, math.sqrt(var), math.sqrt(var / n)

# Exact expectations for uniform random odd L-bit x (L>=2):
#   E[R] = (L+1)/2 (L>=3; L=2 gives R=1), E[lead]=E[trail]=2 exactly.
#   R distribution: P(R=r) = C(L-1, r-1)/2^(L-2) for odd r, else 0
#   (transition positions among L-1 adjacencies; ends both 1 => even #transitions).
#   E[M] by DP counting strings (first=last=1) with max run <= m.
def exp_R(L):
    return 1.0 if L <= 2 else (L + 1) / 2

def count_max_le(L, m):
    # strings length L, first bit 1, last bit 1, all runs <= m
    if L == 1:
        return 1 if m >= 1 else 0
    # dp[last_bit][cur_run]
    dp = {(1, 1): 1}
    for _ in range(L - 1):
        nd = defaultdict(int)
        for (bit, cur), c in dp.items():
            if cur < m:
                nd[(bit, cur + 1)] += c
            nd[(1 - bit, 1)] += c
        dp = nd
    return sum(c for (bit, cur), c in dp.items() if bit == 1)

_expM = {}
def exp_M(L):
    if L not in _expM:
        total = 1 if L == 1 else 2 ** (L - 2)
        # E[M] = sum_{m>=0} P(M>m)
        _expM[L] = sum(1 - count_max_le(L, m) / total for m in range(0, L))
    return _expM[L]

def exp_stat(L, k):
    if k == 'R':
        return exp_R(L)
    if k in ('lead', 'trail'):
        return 1.0 if L == 1 else 2.0
    if k == 'M':
        return exp_M(L)
    raise KeyError(k)

# ---------------------------------------------------------------- 1. lemmas
print("== 1. Proved-lemma assertions ==")

# 1a. Finite-state potential proof of R(T(x)) <= 3 R(x).
# 3x+1 = x + 2x + 1: adding x and 2x with initial carry c0=1.
# At bit i: s_i = x_i xor x_{i-1} xor c_i, c_{i+1} = majority(x_i,x_{i-1},c_i).
# Within an x-run of bit b, length l, carry-in c, the s-segment (bottom..top)
# is [1-c] (l=1), [1-c, c] (l=2), [1-c, c, b, b, ...] (l>=3); carry-out is
# c (l=1) or b (l>=2). State before a run: (carry-in c, previous s-bit p,
# run bit b). Weight w = boundary transition + internal transitions.
# Claim: w <= 3 + Phi(next) - Phi(state) for the table below (reachable
# states only), initial runs and the top tail included; summing gives
# transitions(3x+1) <= 3 R(x), i.e. R(3x+1) <= 3R(x)+1, and removing the
# trailing zero run (division by 2^a) gives R(T(x)) <= 3 R(x).
def seg(b, l, c):
    s, cc = [], c
    for i in range(l):
        xi, xprev = b, (1 - b if i == 0 else b)
        s.append(xi ^ xprev ^ cc)
        cc = 1 if xi + xprev + cc >= 2 else 0
    return s, cc

PHI = {(0, 1, 0): 0, (1, 0, 1): 0, (0, 1, 1): -1,
       (1, 0, 0): -1, (0, 0, 1): -2, (1, 1, 0): -2}
# reachable states
reach, frontier = set(), []
for l in (1, 2, 3):
    s, co = seg(1, l, 1)
    frontier.append((co, s[-1], 0))
while frontier:
    st = frontier.pop()
    if st in reach:
        continue
    reach.add(st)
    c, p, b = st
    for l in (1, 2, 3):
        s, co = seg(b, l, c)
        frontier.append((co, s[-1], 1 - b))
assert reach == set(PHI), reach
for (c, p, b) in reach:
    for l in (1, 2, 3):
        s, co = seg(b, l, c)
        w = (s[0] != p) + sum(s[i] != s[i - 1] for i in range(1, len(s)))
        nxt = (co, s[-1], 1 - b)
        assert w <= 3 + PHI[nxt] - PHI[(c, p, b)], ((c, p, b), l)
for l in (1, 2, 3):  # initial run: b=1, c0=1, no previous bit; Phi_init=0
    s, co = seg(1, l, 1)
    w = sum(s[i] != s[i - 1] for i in range(1, len(s)))
    assert w <= 3 + PHI[(co, s[-1], 0)]
def tail_w(c, p):
    # bits L, L+1 of 3x+1 are [1-c, c]; leading zeros above highest 1 excluded
    t = [1 - c, c]
    if 1 not in t:
        return 0
    last = max(i for i, v in enumerate(t) if v == 1)
    seq = [p] + t[:last + 1]
    return sum(seq[i] != seq[i - 1] for i in range(1, len(seq)))
for st in reach:
    if st[2] == 0:  # state after top (ones) run
        assert PHI[st] + tail_w(st[0], st[1]) <= 0, st
print("finite-state potential table: all 18 run transitions + initial + tail OK"
      "  => R(T(x)) <= 3R(x)")

# 1b. Exhaustive checks to 2^18: bounds, countdown, trail<->exponents.
max_ratio = 0.0
worst = {}
for x in range(1, 1 << 18, 2):
    y, a = T(x)
    sx, sy = stats(x), stats(y)
    assert sy['R'] <= 3 * sx['R']
    assert sy['M'] >= max(1, sx['M'] - 2)
    assert sy['M1'] >= sx['M1'] - 2
    assert sy['M0'] >= sx['M0'] - 2
    t = v2(x + 1)
    assert t == sx['trail']
    if t >= 2:
        assert a == 1 and v2(y + 1) == t - 1
    else:
        assert a >= 2
    # trail(y) >= s  iff  next s-1 exponents are 1 (checked for s=2,3,4)
    yy, exps = y, []
    for _ in range(3):
        yy, aa = T(yy)
        exps.append(aa)
    for s in (2, 3, 4):
        assert (v2(y + 1) >= s) == all(e == 1 for e in exps[:s - 1])
    for name, val in [('Mdrop', sx['M'] - sy['M']),
                      ('Rjump_ratio', sy['R'] / sx['R']),
                      ('Mjump', sy['M'] - sx['M'])]:
        if name not in worst or val > worst[name][0]:
            worst[name] = (val, x, y)
print("exhaustive odd x < 2^18: R(T)<=3R, M(T)>=M-2, M1/M0 drop<=2,"
      " trail countdown, trail<->next exponents: OK")
print("  worst in range:", {k: v for k, v in worst.items()})

# 1c. Explicit families / counterexamples.
print("-- families --")
for r in (1, 2, 3, 4):  # R tripling: blocks 111 separated by 000
    x = sum(7 << (6 * j) for j in range(r))
    y, a = T(x)
    print(f"  111000-blocks r={r}: x={x} ({bin(x)[2:]}) R={stats(x)['R']}"
          f" -> T(x)={y} ({bin(y)[2:]}) R={stats(y)['R']} a={a}")
    assert stats(y)['R'] == 3 * stats(x)['R']
for n in (3, 5, 8):  # R collapse: alternating x -> 1
    x = (2 ** (2 * n) - 1) // 3
    y, a = T(x)
    print(f"  alternating n={n}: x={x} ({bin(x)[2:]}) R={stats(x)['R']} M={stats(x)['M']}"
          f" -> T(x)={y} a={a}")
    assert y == 1
for m in (5, 7, 9, 11):  # M and lead jump: predecessor of Mersenne, a=2
    x = (2 ** (m + 2) - 5) // 3
    y, a = T(x)
    print(f"  Mersenne-pred m={m}: x={x} ({bin(x)[2:]}) M={stats(x)['M']}"
          f" lead={stats(x)['lead']} -> T(x)={y}=2^{m}-1 M={stats(y)['M']} a={a}")
    assert y == 2 ** m - 1 and a == 2 and stats(x)['M'] == 2
for m in (5, 8, 11):  # lead collapse, trail countdown: Mersenne itself
    x = 2 ** m - 1
    y, a = T(x)
    print(f"  Mersenne m={m}: x={x} lead={stats(x)['lead']} trail={stats(x)['trail']}"
          f" -> T(x)={y} ({bin(y)[2:]}) lead={stats(y)['lead']} trail={stats(y)['trail']}")
    assert stats(y)['lead'] == 1 and stats(y)['trail'] == m - 1
# same run-length multiset, opposite dynamics (position matters, not distribution)
for x in (57, 39):
    y, a = T(x)
    print(f"  permutation pair: x={x} ({bin(x)[2:]}) R={stats(x)['R']} M={stats(x)['M']}"
          f" trail={stats(x)['trail']} -> T(x)={y} a={a}")
# same trail=1, same a=2, different trail(T): reset is not determined by (trail,a)
seen = {}
for x in range(1, 10000, 2):
    if v2(x + 1) == 1:
        y, a = T(x)
        if a == 2 and v2(y + 1) not in seen:
            seen[v2(y + 1)] = x
print("  trail=1,a=2 but trail(T)=k examples:", {k: seen[k] for k in sorted(seen)[:8]})

# ---------------------------------------------------------------- 2. exact enum
print("\n== 2. Exact enumeration, all odd 16-bit starts, fixed horizon ==")
print("   diff = mean(stat(x_n) - E_random-odd-same-L[stat]); TV_R = total variation")
print("   between R-distribution of x_n and size-matched random-odd mixture")
starts = list(range((1 << 15) + 1, 1 << 16, 2))
for n in (0, 1, 2, 5, 10, 20, 40):
    diffs = {k: [] for k in ('R', 'M', 'lead', 'trail')}
    rdist, rdist_rand = Counter(), Counter()
    Ls = []
    for x0 in starts:
        x = x0
        for _ in range(n):
            x, _ = T(x)
        s = stats(x)
        Ls.append(s['L'])
        for k in diffs:
            diffs[k].append(s[k] - exp_stat(s['L'], k))
        rdist[s['R']] += 1
        L = s['L']
        if L <= 2:
            rdist_rand[1] += 1.0
        else:
            for r in range(1, L + 1, 2):
                rdist_rand[r] += math.comb(L - 1, r - 1) / 2 ** (L - 2)
    N = len(starts)
    tv = 0.5 * sum(abs(rdist[r] / N - rdist_rand[r] / N)
                   for r in set(rdist) | set(rdist_rand))
    line = f"n={n:2d} meanL={sum(Ls)/N:6.2f} "
    for k in diffs:
        m, sd, se = mean_sd_se(diffs[k])
        line += f"{k}: {m:+.4f} (se {se:.4f})  "
    line += f"TV_R={tv:.4f}"
    print(line)

# trailing distribution of T(x) vs x, exact over odd x < 2^18 (finite-size deviation)
cx, cy = Counter(), Counter()
for x in range(1, 1 << 18, 2):
    cx[v2(x + 1)] += 1
    y, _ = T(x)
    cy[v2(y + 1)] += 1
N = sum(cx.values())
print("trail dist, odd x<2^18 vs T(x) vs geometric 2^-k (density):")
for k in range(1, 9):
    print(f"  k={k}: x {cx[k]/N:.5f}  T(x) {cy[k]/N:.5f}  2^-k {2**-k:.5f}")

# ---------------------------------------------------------------- 3. clean MC
def paired_report(label, ys):
    print(f"-- {label}: N={len(ys)}, paired vs random odd same L --")
    diffs = {k: [] for k in KEYS}
    raw = {k: [] for k in KEYS}
    Ls = []
    for y in ys:
        sy = stats(y)
        sr = stats(rand_odd(sy['L']))
        Ls.append(sy['L'])
        for k in KEYS:
            diffs[k].append(sy[k] - sr[k])
            raw[k].append(sy[k])
    print(f"   mean L={sum(Ls)/len(Ls):.2f}")
    for k in KEYS:
        m, sd, se = mean_sd_se(diffs[k])
        mr, _, _ = mean_sd_se(raw[k])
        print(f"   {k:5s} mean={mr:8.3f}  paired diff={m:+.4f}  se={se:.4f}  z={m/se if se else 0:+.2f}")

print("\n== 3. Clean ensemble: random 256-bit odd starts, fixed horizon n=60 ==")
N = 30000
starts256 = [rand_odd(256) for _ in range(N)]
for name, f in [('Collatz T', T), ('3n-1 T-', Tminus)]:
    ys = []
    for x0 in starts256:
        x = x0
        for _ in range(60):
            x, _ = f(x)
        ys.append(x)
    paired_report(name, ys)

print("\n-- horizon scan (same 256-bit starts): lead deficit vs mantissa-rotation theory --")
# Theory (proved asymptotically, L0 large, n fixed): mantissa theta=log2(x/2^(L-1))
# of uniform odd L0-bit start has density (ln2)2^theta on [0,1); after n steps
# theta_n = {theta_0 + n log2(3)} + o(1) (the +C term and division by 2^A do not
# move the mantissa). lead>=s iff theta_n >= log2(2-2^(1-s)) (s>=2).
def prob_lead_ge(delta, s):
    tau = math.log2(2 - 2 ** (1 - s))
    lo, hi = tau - delta, 1 - delta
    segs = [(0, hi), (lo + 1, 1)] if lo < 0 else [(lo, hi)]
    return sum(2 ** b - 2 ** a for a, b in segs)
def elead_theory(n):
    delta = (n * math.log2(3)) % 1
    return 1 + sum(prob_lead_ge(delta, s) for s in range(2, 60))
checkpoints = [0, 1, 2, 3, 5, 10, 12, 20, 40, 60, 100]
cur = list(starts256)
step = 0
for n in checkpoints:
    while step < n:
        cur = [T(x)[0] for x in cur]
        step += 1
    ss = [stats(x) for x in cur]
    dR = [s['R'] - exp_R(s['L']) for s in ss]
    dlead = [s['lead'] - 2.0 for s in ss]
    dtrail = [s['trail'] - 2.0 for s in ss]
    p2 = sum(1 for s in ss if s['lead'] >= 2) / len(ss)
    mR, _, seR = mean_sd_se(dR)
    ml, _, sel = mean_sd_se(dlead)
    mt, _, setr = mean_sd_se(dtrail)
    print(f"   n={n:3d} meanL={sum(s['L'] for s in ss)/len(ss):6.1f}"
          f" Rdiff={mR:+.4f}(se{seR:.4f}) leaddiff={ml:+.4f}(se{sel:.4f})"
          f" theory={elead_theory(n)-2:+.4f} P(lead>=2)={p2:.4f}"
          f" theory={prob_lead_ge((n*math.log2(3))%1,2):.4f}"
          f" traildiff={mt:+.4f}(se{setr:.4f})")

print("-- size scaling at n=60: lead/R diffs are O(1), not O(L) --")
for L0 in (64, 1024):
    ys = []
    for _ in range(10000):
        x = rand_odd(L0)
        for _ in range(60):
            x, _ = T(x)
        ys.append(stats(x))
    dR = [s['R'] - exp_R(s['L']) for s in ys]
    dlead = [s['lead'] - 2.0 for s in ys]
    mR, _, seR = mean_sd_se(dR); ml, _, sel = mean_sd_se(dlead)
    print(f"   L0={L0}: meanL={sum(s['L'] for s in ys)/len(ys):.1f}"
          f" Rdiff={mR:+.4f}(se{seR:.4f}) leaddiff={ml:+.4f}(se{sel:.4f})"
          f" theory lead={elead_theory(60)-2:+.4f}")

print("\n-- one step from random 256-bit odd x, stratified by a --")
by_a = defaultdict(list)
for x in starts256:
    y, a = T(x)
    by_a[min(a, 4)].append((x, y))
for a in sorted(by_a):
    pairs = by_a[a]
    sp = [(stats(x), stats(y)) for x, y in pairs]
    dL = [sy['L'] - 256 for _, sy in sp]
    dR = [sy['R'] - sx['R'] for sx, sy in sp]
    dM = [sy['M'] - sx['M'] for sx, sy in sp]
    rdiff = [sy['R'] - exp_R(sy['L']) for _, sy in sp]
    lab = f"a={a}" if a < 4 else "a>=4"
    print(f"   {lab}: frac={len(pairs)/N:.4f} mean dL={sum(dL)/len(dL):+.3f}"
          f" mean dR={sum(dR)/len(dR):+.3f} (dL/2 pred {sum(dL)/len(dL)/2:+.3f})"
          f" mean dM={sum(dM)/len(dM):+.3f}"
          f" R(T)-E_rand(L')={sum(rdiff)/len(rdiff):+.4f}")

# ---------------------------------------------------------------- 4. conditioning
print("\n== 4. Conditioning traps ==")
print("-- survivors: 128-bit starts, n=24, condition x_24 >= x_0 --")
N2 = 60000
mid_all, mid_surv, end_surv = [], [], []
for _ in range(N2):
    x0 = rand_odd(128)
    x = x0
    for i in range(24):
        x, _ = T(x)
        if i == 11:
            mid = x
    mid_all.append(mid)
    if x >= x0:
        mid_surv.append(mid)
        end_surv.append(x)
print(f"   survivors: {len(mid_surv)}/{N2} = {len(mid_surv)/N2:.4f}")
paired_report("midpoint x_12, unconditional", mid_all[:20000])
paired_report("midpoint x_12, growth-conditioned (future)", mid_surv)
paired_report("endpoint x_24, growth-conditioned", end_surv)

print("-- pooled small orbits: odd starts < 20000, all elements until 1 --")
pool = Counter()
for x0 in range(3, 20000, 2):
    x = x0
    while True:
        pool[x] += 1
        if x == 1:
            break
        x, _ = T(x)
total_pool = sum(pool.values())
print(f"   pooled elements={total_pool}, distinct={len(pool)}, fraction equal to 1: "
      f"{pool[1]/total_pool:.4f}, "
      f"mean L={sum(x.bit_length()*c for x,c in pool.items())/total_pool:.2f}")
def pooled_diffs(excl_one):
    items = [(x, c) for x, c in pool.items() if not (excl_one and x == 1)]
    tot = sum(c for _, c in items)
    for k in ('R', 'M', 'lead', 'trail'):
        vals = [(stats(x)[k] - exp_stat(x.bit_length(), k), c) for x, c in items]
        m = sum(v * c for v, c in vals) / tot
        var = sum(c * (v - m) ** 2 for v, c in vals) / tot
        print(f"   {'excl.1 ' if excl_one else ''}{k:5s} mean diff vs size-matched"
              f" random expectation = {m:+.4f}  (naive se {math.sqrt(var/tot):.4f};"
              f" elements correlated, se understated)")
pooled_diffs(False)
pooled_diffs(True)

print("\nDone.")
