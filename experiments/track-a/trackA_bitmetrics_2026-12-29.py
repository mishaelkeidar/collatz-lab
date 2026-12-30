#!/usr/bin/env python3
"""Track A (29 Dec 2026, late afternoon): binary-representation metrics
along accelerated Collatz orbits.

Metrics for odd x>=1, bits b_0..b_{L-1}:
  L(x)   = bit length
  s(x)   = popcount,  rho(x) = s(x)/L(x)          (one-density)
  tau(x) = #{0<=i<L-1 : b_i != b_{i+1}}           (transition count)
Accelerated map T(x) = (3x+1)/2^a, a = v2(3x+1).  Control map
T_-(x) = (3x-1)/2^{v2(3x-1)} (3n-1).  sigma(x) = # accelerated steps to 1.

Everything printed is either an exact assertion check (exhaustive /
closed-form family) or a seeded Monte Carlo estimate with its ensemble
stated.  No proof of Collatz is claimed anywhere.
"""
import math
import random

import numpy as np

rng = random.Random(20261229)


def tau(x):
    # popcount(x xor (x>>1)) = tau(x)+1 (top bit contributes the +1)
    return (x ^ (x >> 1)).bit_count() - 1


def step(x):
    y = 3 * x + 1
    a = (y & -y).bit_length() - 1
    return y >> a, a


def step_minus(x):
    y = 3 * x - 1
    a = (y & -y).bit_length() - 1
    return y >> a, a


def sigma_total_halving(x, thresh_bits=32):
    """sigma, total original steps (sum (a_i+1)), first t with x<2^thresh."""
    sig = tot = 0
    halv = None
    while x > 1:
        if halv is None and x.bit_length() <= thresh_bits:
            halv = sig
        x, a = step(x)
        sig += 1
        tot += a + 1
    if halv is None:
        halv = sig
    return sig, tot, halv


def rand_odd(L):
    return (1 << (L - 1)) | (rng.getrandbits(L - 2) << 1) | 1


def corr(u, v):
    u = np.asarray(u, dtype=float)
    v = np.asarray(v, dtype=float)
    return float(np.corrcoef(u, v)[0, 1])


def ranks(v):
    v = np.asarray(v)
    order = np.argsort(v, kind="mergesort")
    r = np.empty(len(v), dtype=float)
    r[order] = np.arange(len(v), dtype=float)
    # average ties
    sv = v[order]
    i = 0
    while i < len(v):
        j = i
        while j + 1 < len(v) and sv[j + 1] == sv[i]:
            j += 1
        if j > i:
            r[order[i:j + 1]] = 0.5 * (i + j)
        i = j + 1
    return r


def spearman(u, v):
    return corr(ranks(u), ranks(v))


def residualize(y, X):
    beta, *_ = np.linalg.lstsq(X, y, rcond=None)
    return y - X @ beta


def partial_corr(u, v, X):
    return corr(residualize(np.asarray(u, float), X),
                residualize(np.asarray(v, float), X))


def auc(score, label):
    """P(score_pos > score_neg) + 0.5 P(equal), label boolean."""
    r = ranks(score)
    pos = np.asarray(label, dtype=bool)
    n1 = int(pos.sum())
    n0 = len(pos) - n1
    return float((r[pos].sum() - n1 * (n1 - 1) / 2) / (n1 * n0))


print("=" * 72)
print("1. EXACT CHECKS (exhaustive, odd x < 2^18)")
print("=" * 72)
max_tau_excess = -10**9
max_tau_excess_x = None
for x in range(1, 1 << 18, 2):
    L = x.bit_length()
    s = x.bit_count()
    t = tau(x)
    # runs: x odd => tau even, #1-runs = tau/2+1, #0-runs = tau/2
    assert t % 2 == 0
    assert s >= t // 2 + 1
    if t > 0:
        assert L - s >= t // 2
    assert t <= 2 * min(s - 1, L - s) if L > 1 else t == 0
    y = 3 * x + 1
    a = (y & -y).bit_length() - 1
    Tx = y >> a
    # halving the a trailing zeros: s unchanged, L drops by a,
    # tau drops by exactly 1 (the single 0-run -> 1-run boundary)
    assert Tx.bit_count() == y.bit_count()
    assert Tx.bit_length() == y.bit_length() - a
    assert tau(Tx) == tau(y) - 1
    # L(3x+1) in {L+1, L+2}; = L+2 iff x >= (2^{L+1}-1)/3
    assert y.bit_length() in (L + 1, L + 2)
    assert (y.bit_length() == L + 2) == (3 * x + 1 >= (1 << (L + 1)))
    # popcount bound s(Tx) <= 2 s(x) + 1  (3x+1 = x + (2x+1))
    assert Tx.bit_count() <= 2 * s + 1
    # transition bound tau(3x+1) <= 3 tau(x) + 4 (run-segment table, report)
    exc = tau(y) - 3 * t
    if exc > max_tau_excess:
        max_tau_excess, max_tau_excess_x = exc, x
    assert tau(y) <= 3 * t + 4
    # descent iff a>=2 iff bit1 = 0 (x>1)
    if x > 1:
        assert (Tx < x) == (a >= 2) == (((x >> 1) & 1) == 0)
    # a = first index i>=1 where b_i != 1_{i even}
    i = 1
    while ((x >> i) & 1) == (1 if i % 2 == 0 else 0):
        i += 1
    assert i == a
print("all assertions passed; max tau(3x+1)-3*tau(x) =", max_tau_excess,
      "at x =", max_tau_excess_x, bin(max_tau_excess_x))

# Conditional expectations given a=k, uniform odd L-bit x, k <= L-3:
#   E[s|a=k]   = (L+3)/2 if k odd,  L/2 if k even   (parity only!)
#   E[tau|a=k] = (L+k-3)/2                          (linear in k)
# Exact enumeration at L=14:
L = 14
groups = {}
for x in range((1 << (L - 1)) + 1, 1 << L, 2):
    _, a = step(x)
    groups.setdefault(a, []).append(x)
print(f"\nExact enumeration L={L}: conditional means given a=k")
print(" k    n     E[s]    formula   E[tau]  formula   E[rho]")
for k in sorted(groups):
    if k > L - 3:
        continue
    g = groups[k]
    es = np.mean([x.bit_count() for x in g])
    et = np.mean([tau(x) for x in g])
    fs = (L + 3) / 2 if k % 2 == 1 else L / 2
    ft = (L + k - 3) / 2
    assert abs(es - fs) < 1e-9 and abs(et - ft) < 1e-9
    print(f" {k:2d} {len(g):6d}  {es:7.3f}  {fs:7.3f}  {et:7.3f}  {ft:7.3f}"
          f"  {es / L:.4f}")
print("formulas confirmed exactly for k<=L-3")
# 3n-1 analogue: E[s|a-=k] = (L+1)/2 k odd, (L+4)/2 k even (parity flipped);
# E[tau|a-=k]: k=1: 1+(L-2)/2, k=2: (L-3)/2, k>=3: (L+k-5)/2
groups = {}
for x in range((1 << (L - 1)) + 1, 1 << L, 2):
    _, a = step_minus(x)
    groups.setdefault(a, []).append(x)
for k in sorted(groups):
    if k > L - 3:
        continue
    g = groups[k]
    es = np.mean([x.bit_count() for x in g])
    et = np.mean([tau(x) for x in g])
    fs = (L + 1) / 2 if k % 2 == 1 else (L + 4) / 2
    ft = 1 + (L - 2) / 2 if k == 1 else ((L - 3) / 2 if k == 2
                                          else (L + k - 5) / 2)
    assert abs(es - fs) < 1e-9 and abs(et - ft) < 1e-9
print("3n-1 conditional formulas also confirmed exactly (L=14, k<=L-3)")

print()
print("=" * 72)
print("2. CLOSED-FORM FAMILIES (breaking tests)")
print("=" * 72)
for r in (4, 8, 16, 32):
    alt = (4**r - 1) // 3                 # 101...101, tau maximal
    Tx, a = step(alt)
    assert Tx == 1 and a == 2 * r
    blocks = (64**r - 1) // 9             # 111000111000...111
    y = 3 * blocks + 1
    assert y == 2 + sum(4**i for i in range(1, 3 * r))   # alternating-ish
    Tb, ab = step(blocks)
    mers = (1 << (2 * r)) - 1
    Tm, am = step(mers)
    sparse = sum(1 << (4 * i) for i in range(r))          # isolated ones
    Ts, a_s = step(sparse)
    print(f"r={r:2d} alt:    L={alt.bit_length()} rho={alt.bit_count()/alt.bit_length():.3f} "
          f"tau={tau(alt)} -> T=1 in ONE step (a={a})")
    print(f"     blocks: L={blocks.bit_length()} rho={blocks.bit_count()/blocks.bit_length():.3f} "
          f"tau={tau(blocks)} (rate {tau(blocks)/(blocks.bit_length()-1):.3f}) -> "
          f"tau(T)={tau(Tb)} (rate {tau(Tb)/(Tb.bit_length()-1):.3f}), a={ab}")
    print(f"     mersenne 2^{2*r}-1: rho=1 tau=0 -> tau(T)={tau(Tm)}, a={am}, "
          f"sigma={sigma_total_halving(mers)[0]}")
    print(f"     sparse spacing4: s={sparse.bit_count()} tau={tau(sparse)} -> "
          f"s(T)={Ts.bit_count()} tau(T)={tau(Ts)}, a={a_s}")
# rho collapse in one step: x=(2^{2t+1}+1)/3 -> T=2^{2t}+1
for t in (8, 16, 32):
    x = ((1 << (2 * t + 1)) + 1) // 3
    Tx, a = step(x)
    assert Tx == (1 << (2 * t)) + 1 and a == 1
    print(f"rho-collapse t={t}: rho(x)={x.bit_count()/x.bit_length():.3f} -> "
          f"rho(T)={Tx.bit_count()/Tx.bit_length():.3f} (a=1, ascent)")

# Same bit length L=63, wildly different metrics / sigma
print("\nSame L=63:")
for name, x in [("alternating (2^64-1)/3", ((1 << 64) - 1) // 3),
                ("sparse 2^62+1", (1 << 62) + 1),
                ("Mersenne 2^63-1", (1 << 63) - 1)]:
    sig, tot, _ = sigma_total_halving(x)
    print(f"  {name:26s} rho={x.bit_count()/63:.3f} tau={tau(x):2d} "
          f"sigma={sig} total_steps={tot}")

print()
print("=" * 72)
print("3. FIXED BIT LENGTH ENSEMBLE  L=64, N=60000 uniform odd")
print("   (size controlled exactly; corr SE ~ 1/sqrt(N) = 0.0041)")
print("=" * 72)
N, L = 60000, 64
xs = [rand_odd(L) for _ in range(N)]
logx = np.array([math.log2(x) for x in xs])
rho = np.array([x.bit_count() / L for x in xs])
taur = np.array([tau(x) / (L - 1) for x in xs])
hi = [x >> 16 for x in xs]
rho_hi = np.array([h.bit_count() / 48 for h in hi])
taur_hi = np.array([tau(h) / 47 for h in hi])
low = [x & 0xFFFF for x in xs]
s_low = np.array([v.bit_count() for v in low], float)
tau_low = np.array([((v ^ (v >> 1)) & 0x7FFF).bit_count() for v in low], float)
a1 = np.empty(N)
desc = np.empty(N)
sig = np.empty(N)
tot = np.empty(N)
halv = np.empty(N)
for i, x in enumerate(xs):
    _, a = step(x)
    a1[i] = a
    desc[i] = 1.0 if a >= 2 else 0.0
    sig[i], tot[i], halv[i] = sigma_total_halving(x)
print(f"sigma: mean={sig.mean():.1f} sd={sig.std():.1f}; "
      f"total steps mean={tot.mean():.1f}; P(descent)={desc.mean():.4f}")
print(f"{'metric':12s} {'corr a1':>8s} {'corr desc':>9s} {'corr sigma':>10s} "
      f"{'Spearman sigma':>14s} {'corr total':>10s} {'AUC desc':>8s}")
for name, m in [("rho", rho), ("tau_rate", taur), ("rho_high16", rho_hi),
                ("tau_high16", taur_hi), ("log2 x", logx)]:
    print(f"{name:12s} {corr(m, a1):8.4f} {corr(m, desc):9.4f} "
          f"{corr(m, sig):10.4f} {spearman(m, sig):14.4f} "
          f"{corr(m, tot):10.4f} {auc(m, desc.astype(bool)):8.4f}")
print(f"AUC descent from bit1 alone (=1-desc): "
      f"{auc(1 - np.array([(x >> 1) & 1 for x in xs]), desc.astype(bool)):.4f}")

# partial correlations for sigma
X_log = np.column_stack([np.ones(N), logx])
X_low = np.column_stack([np.ones(N), logx, a1, s_low, tau_low])
resid8 = np.array([x & 0xFF for x in xs])
D8 = np.zeros((N, 128))
D8[np.arange(N), (resid8 - 1) // 2] = 1.0
X_d8 = np.column_stack([np.ones(N), logx, D8])
print("\npartial corr with sigma:")
for name, m in [("rho", rho), ("tau_rate", taur), ("rho_high16", rho_hi),
                ("tau_high16", taur_hi)]:
    print(f"  {name:12s} | logx: {partial_corr(m, sig, X_log):+.4f}   "
          f"| logx+a1+low16 metrics: {partial_corr(m, sig, X_low):+.4f}   "
          f"| logx+low8 residue: {partial_corr(m, sig, X_d8):+.4f}")
print("partial corr with a1 / descent, controlling logx:")
for name, m in [("rho", rho), ("tau_rate", taur), ("rho_high16", rho_hi),
                ("tau_high16", taur_hi)]:
    print(f"  {name:12s} a1: {partial_corr(m, a1, X_log):+.4f}   "
          f"desc: {partial_corr(m, desc, X_log):+.4f}")

print("\nconditional means by a1 (formula: E rho = .5+3/(2L) a odd, .5 a even;"
      " E tau=(L+a-3)/2):")
for k in range(1, 7):
    m = a1 == k
    print(f"  a={k} n={int(m.sum()):6d} E rho={rho[m].mean():.4f} "
          f"E tau={taur[m].mean()*(L-1):.2f} (formula {(L+k-3)/2:.2f}) "
          f"E sigma={sig[m].mean():.1f}")
print(f"  a>=2 (descent) E sigma={sig[desc==1].mean():.1f}; "
      f"a=1 (ascent) E sigma={sig[desc==0].mean():.1f}")

# stratified corr rho/tau vs sigma within a1=1 and a1>=2
for name, m in [("rho", rho), ("tau_rate", taur), ("rho_high16", rho_hi),
                ("tau_high16", taur_hi)]:
    print(f"corr({name},sigma) within a1=1: {corr(m[a1==1], sig[a1==1]):+.4f}   "
          f"within a1>=2: {corr(m[a1>=2], sig[a1>=2]):+.4f}   "
          f"within a1=2: {corr(m[a1==2], sig[a1==2]):+.4f}")

# held-out regression R^2 for sigma
half = N // 2
def r2_test(X):
    beta, *_ = np.linalg.lstsq(X[:half], sig[:half], rcond=None)
    pred = X[half:] @ beta
    ss = 1 - np.sum((sig[half:] - pred) ** 2) / np.sum((sig[half:] - sig[half:].mean()) ** 2)
    return float(ss)
print("\nheld-out R^2 for sigma (train/test halves):")
print(f"  logx only:                    {r2_test(X_log):.4f}")
print(f"  rho+tau_rate only:            "
      f"{r2_test(np.column_stack([np.ones(N), rho, taur])):.4f}")
print(f"  logx+rho+tau_rate:            "
      f"{r2_test(np.column_stack([np.ones(N), logx, rho, taur])):.4f}")
print(f"  logx+low8 residue:            {r2_test(X_d8):.4f}")
print(f"  logx+low8+rho+tau_rate:       "
      f"{r2_test(np.column_stack([X_d8, rho, taur])):.5f}")
print(f"  logx+low8+rho_hi+tau_hi:      "
      f"{r2_test(np.column_stack([X_d8, rho_hi, taur_hi])):.5f}")

# decile breaking test: naive 'high rho => longer orbit'
for name, m in [("rho", rho), ("tau_rate", taur)]:
    q = np.quantile(m, [0.1, 0.9])
    print(f"{name}: bottom decile E sigma={sig[m<=q[0]].mean():.1f}, "
          f"top decile E sigma={sig[m>=q[1]].mean():.1f}")

print()
print("=" * 72)
print("4. POOLED VARYING SIZE (spurious-correlation breaking test)")
print("   L uniform 16..80, N=40000")
print("=" * 72)
N2 = 40000
Ls = np.empty(N2)
rho2 = np.empty(N2)
taur2 = np.empty(N2)
sig2 = np.empty(N2)
for i in range(N2):
    Li = rng.randint(16, 80)
    x = rand_odd(Li)
    Ls[i] = Li
    rho2[i] = x.bit_count() / Li
    taur2[i] = tau(x) / (Li - 1)
    sig2[i] = sigma_total_halving(x)[0]
print(f"naive pooled corr(rho,sigma)      = {corr(rho2, sig2):+.4f}")
print(f"naive pooled corr(tau_rate,sigma) = {corr(taur2, sig2):+.4f}")
print(f"naive pooled corr(tau/L,sigma)    = "
      f"{corr(taur2 * (Ls - 1) / Ls, sig2):+.4f}  (normalization artifact)")
print(f"corr(L,sigma) = {corr(Ls, sig2):+.4f};  E rho(L)=0.5+1/L decreasing,")
print(f"E tau_rate(L)=(L-1)/(2(L-1))... E tau=(L-1)/2 so rate=1/2 exactly;")
print(f"  empirical mean rho at L<=20: {rho2[Ls<=20].mean():.4f}, "
      f"L>=76: {rho2[Ls>=76].mean():.4f}")
# within-L demeaned
def demean_by(v, g):
    out = v.copy()
    for val in np.unique(g):
        m = g == val
        out[m] -= v[m].mean()
    return out
print(f"within-L corr(rho,sigma)      = "
      f"{corr(demean_by(rho2, Ls), demean_by(sig2, Ls)):+.4f}")
print(f"within-L corr(tau_rate,sigma) = "
      f"{corr(demean_by(taur2, Ls), demean_by(sig2, Ls)):+.4f}")

print()
print("=" * 72)
print("5. EVOLUTION ALONG ORBITS vs SIZE-MATCHED RANDOM ODD CONTROL")
print("   L0=192, N=8000, horizon 160 accelerated steps")
print("=" * 72)
def evolution(minus=False):
    cur = [rand_odd(192) for _ in range(8000)]
    rows = {}
    for t in range(161):
        if t % 20 == 0:
            alive = [x for x in cur if x > 1]
            Ls_t = np.array([x.bit_length() for x in alive], float)
            rho_t = np.array([x.bit_count() / x.bit_length() for x in alive])
            taur_t = np.array([tau(x) / max(x.bit_length() - 1, 1)
                               for x in alive])
            # size-matched control: random odd with same bit lengths
            ctrl = [rand_odd(int(v)) if v >= 2 else 1 for v in Ls_t]
            rho_c = np.array([x.bit_count() / x.bit_length() for x in ctrl])
            taur_c = np.array([tau(x) / max(x.bit_length() - 1, 1)
                               for x in ctrl])
            rows[t] = (len(alive), Ls_t.mean(), rho_t.mean(), rho_c.mean(),
                       rho_t.std(), rho_c.std(), taur_t.mean(), taur_c.mean(),
                       taur_t.std(), taur_c.std())
        cur = [(step_minus(x)[0] if minus else step(x)[0]) if x > 1 else 1
               for x in cur]
    return rows

for label, minus in [("Collatz 3n+1", False), ("control 3n-1", True)]:
    print(f"\n{label}:")
    print("  t  alive  meanL   rho_orb rho_ctrl  sd_rho_orb sd_rho_ctrl"
          "  taur_orb taur_ctrl sd_taur_orb sd_taur_ctrl")
    for t, r in evolution(minus).items():
        print(f" {t:3d} {r[0]:6d} {r[1]:7.1f}  {r[2]:.4f}  {r[3]:.4f}    "
              f"{r[4]:.4f}    {r[5]:.4f}     {r[6]:.4f}   {r[7]:.4f}    "
              f"{r[8]:.4f}     {r[9]:.4f}")

# Is the small rho deficit vs uniform-odd control just mantissa shape?
# Compare orbit at t=100 with uniform-odd and log-uniform-mantissa controls
# at the same bit lengths.
cur = [rand_odd(192) for _ in range(8000)]
for _ in range(100):
    cur = [step(x)[0] for x in cur]
Ls100 = [x.bit_length() for x in cur]
def metrics_of(vals):
    r = np.array([x.bit_count() / x.bit_length() for x in vals])
    tr = np.array([tau(x) / (x.bit_length() - 1) for x in vals])
    return r.mean(), tr.mean()
uni = [rand_odd(v) for v in Ls100]
logu = []
for v in Ls100:
    # mantissa 2^U, U~Uniform[0,1): top 53 bits from mantissa,
    # remaining low bits uniform (P(x) ~ 1/x within the octave)
    shift = max(v - 53, 0)
    top = int((2 ** rng.random()) * (1 << 52))
    x = (top << shift) | (rng.getrandbits(shift) if shift else 0) | 1
    assert x.bit_length() == v
    logu.append(x)
print("\nat t=100, mean (rho, tau_rate): orbit", 
      tuple(round(v,4) for v in metrics_of(cur)),
      " uniform-odd control", tuple(round(v,4) for v in metrics_of(uni)),
      " log-uniform mantissa control",
      tuple(round(v,4) for v in metrics_of(logu)))

print()
print("=" * 72)
print("6. PER-STEP CHANGES (L0=128, N=4000, 80 steps, pooled steps)")
print("=" * 72)
rec = {k: [] for k in ("a", "dL", "ds", "dtau", "drho", "dtaur", "rho", "taur")}
cur = [rand_odd(128) for _ in range(4000)]
for t in range(80):
    nxt = []
    for x in cur:
        if x <= 1:
            nxt.append(1)
            continue
        Tx, a = step(x)
        rec["a"].append(a)
        rec["dL"].append(Tx.bit_length() - x.bit_length())
        rec["ds"].append(Tx.bit_count() - x.bit_count())
        rec["dtau"].append(tau(Tx) - tau(x))
        rec["drho"].append(Tx.bit_count() / Tx.bit_length()
                           - x.bit_count() / x.bit_length())
        rec["dtaur"].append(tau(Tx) / max(Tx.bit_length() - 1, 1)
                            - tau(x) / (x.bit_length() - 1))
        rec["rho"].append(x.bit_count() / x.bit_length())
        rec["taur"].append(tau(x) / (x.bit_length() - 1))
        nxt.append(Tx)
    cur = nxt
rec = {k: np.array(v, float) for k, v in rec.items()}
print(f"steps pooled: {len(rec['a'])}; mean a={rec['a'].mean():.4f}")
for k in ("dL", "ds", "dtau", "drho", "dtaur"):
    print(f"  corr({k}, a) = {corr(rec[k], rec['a']):+.4f}   "
          f"mean {k} = {rec[k].mean():+.4f}  sd = {rec[k].std():.4f}")
print(f"  corr(rho, drho) = {corr(rec['rho'], rec['drho']):+.4f}; "
      f"corr(taur, dtaur) = {corr(rec['taur'], rec['dtaur']):+.4f}")
print(f"  corr(rho, rho_next) = {corr(rec['rho'], rec['rho']+rec['drho']):+.4f}; "
      f"corr(taur, taur_next) = {corr(rec['taur'], rec['taur']+rec['dtaur']):+.4f}")
for k in (1, 2, 3):
    m = rec["a"] == k
    print(f"  a={k}: mean dL={rec['dL'][m].mean():+.3f} ds={rec['ds'][m].mean():+.3f} "
          f"dtau={rec['dtau'][m].mean():+.3f} drho={rec['drho'][m].mean():+.4f} "
          f"dtaur={rec['dtaur'][m].mean():+.4f}")
m = rec["a"] >= 4
print(f"  a>=4: mean dL={rec['dL'][m].mean():+.3f} ds={rec['ds'][m].mean():+.3f} "
      f"dtau={rec['dtau'][m].mean():+.3f} drho={rec['drho'][m].mean():+.4f} "
      f"dtaur={rec['dtaur'][m].mean():+.4f}")

print()
print("=" * 72)
print("7. CONTROL MAP 3n-1 ON THE SAME L=64 ENSEMBLE (paired)")
print("=" * 72)
a1m = np.empty(N)
descm = np.empty(N)
halvm = np.empty(N)
for i, x in enumerate(xs):
    _, a = step_minus(x)
    a1m[i] = a
    descm[i] = 1.0 if a >= 2 else 0.0
    # steps to drop below 2^32 (cap 2000; cycles are far below threshold)
    y, steps = x, 0
    while y.bit_length() > 32 and steps < 2000:
        y, _ = step_minus(y)
        steps += 1
    halvm[i] = steps
print(f"P(descent 3n-1)={descm.mean():.4f} (descent iff bit1=1, sign flip)")
for name, m in [("rho", rho), ("tau_rate", taur), ("rho_high16", rho_hi),
                ("tau_high16", taur_hi)]:
    print(f"  {name:12s} corr a1-={corr(m, a1m):+.4f} corr desc-={corr(m, descm):+.4f} "
          f"AUC desc-={auc(m, descm.astype(bool)):.4f} "
          f"corr halving-={corr(m, halvm):+.4f}")
print(f"Collatz halving corr: rho {corr(rho, halv):+.4f}, "
      f"tau_rate {corr(taur, halv):+.4f}, rho_hi {corr(rho_hi, halv):+.4f}, "
      f"tau_hi {corr(taur_hi, halv):+.4f}")
for k in range(1, 6):
    m = a1m == k
    print(f"  a-={k} n={int(m.sum()):6d} E rho={rho[m].mean():.4f} "
          f"E tau={taur[m].mean()*(L-1):.2f}")

print()
print("=" * 72)
print("8. BIT REVERSAL: same (L, s, rho, tau), different orbit")
print("   L=48, N=4000 pairs")
print("=" * 72)
def rev(x, L):
    return int(bin(x)[2:].zfill(L)[::-1], 2)
sx, sr = [], []
best = (0, None)
for _ in range(4000):
    x = rand_odd(48)
    r = rev(x, 48)
    assert r.bit_length() == 48 and r.bit_count() == x.bit_count()
    assert tau(r) == tau(x)
    a_ = sigma_total_halving(x)[0]
    b_ = sigma_total_halving(r)[0]
    sx.append(a_)
    sr.append(b_)
    if abs(a_ - b_) > best[0]:
        best = (abs(a_ - b_), (x, r, a_, b_, x.bit_count(), tau(x)))
sx, sr = np.array(sx, float), np.array(sr, float)
print(f"corr(sigma(x), sigma(rev x)) = {corr(sx, sr):.4f}; "
      f"median |diff| = {np.median(np.abs(sx - sr)):.0f}; "
      f"mean sigma = {sx.mean():.1f} (sd {sx.std():.1f})")
d, (x, r, a_, b_, s_, t_) = best
print(f"max |diff| = {d}: x={x} sigma={a_}, rev(x)={r} sigma={b_}, "
      f"both L=48 s={s_} rho={s_/48:.3f} tau={t_}")

print("\nDONE")
