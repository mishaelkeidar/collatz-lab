#!/usr/bin/env python3
"""Multiplicative fingerprint of accelerated Collatz segments.
Exact checks + Monte Carlo vs iid geometric exponents + selection-bias demo.
Deterministic seed. No proof claims beyond the asserted finite checks.
"""
import itertools, math, random
from collections import Counter

rng = random.Random(20261229)

def v2(n):
    return (n & -n).bit_length() - 1

def segment(x, m, sign=+1):
    """Return (a list, landing) for m accelerated steps, sign=+1: 3x+1, -1: 3x-1."""
    a = []
    for _ in range(m):
        y = 3*x + sign
        assert y > 0 and y % 2 == 0
        e = v2(y); a.append(e); x = y >> e
        assert x % 2 == 1
    return a, x

def C_of(a):
    m = len(a); S = 0; C = 0
    for j in range(m):
        C += 3**(m-1-j) * 2**S
        S += a[j]
    return C

def recover_a(m, A, C):
    """Recover exponent vector from (m,A,C) via C = 3^(m-1) + 2^a0 * C_tail."""
    if m == 1:
        assert C == 1
        return [A]
    d = C - 3**(m-1)
    assert d > 0
    a0 = v2(d)
    tail = d >> a0
    assert tail % 2 == 1
    return [a0] + recover_a(m-1, A-a0, tail)

def residue_of(a, sign=+1):
    """Unique x mod 2^(A+1) realising a: solve 3^m x + sign*C = 2^A (mod 2^(A+1))."""
    m = len(a); A = sum(a); C = C_of(a); mod = 1 << (A+1)
    rhs = (pow(2, A, mod) - sign*C) % mod
    x = rhs * pow(pow(3, m, mod), -1, mod) % mod
    assert x % 2 == 1
    return x

# ---------- 1. Exact enumeration: every vector realised, both signs ----------
def compositions(A, m):
    if m == 1:
        yield [A]; return
    for first in range(1, A-m+2):
        for rest in compositions(A-first, m-1):
            yield [first] + rest

n_vec = 0; collisions = Counter()
for A in range(1, 13):
    for m in range(1, A+1):
        seen_C = {}
        for a in compositions(A, m):
            n_vec += 1
            C = C_of(a)
            assert recover_a(m, A, C) == a, (a, C)
            assert C not in seen_C  # (m,A,C) injective on vectors
            seen_C[C] = a
            for sign in (+1, -1):
                r = residue_of(a, sign)
                # representative r and r + 2^(A+1) both realise a; landing affine check
                for x0 in (r, r + (1 << (A+1)), r + 3*(1 << (A+1))):
                    aa, land = segment(x0, m, sign)
                    assert aa == a, (a, sign, x0, aa)
                    assert (1 << A) * land == 3**m * x0 + sign * C
            collisions[(m, A)] += 1
print(f"[exact] vectors A<=12 all m: {n_vec}; every vector realised for BOTH signs;")
print(f"[exact] residue class mod 2^(A+1) unique realiser class; (m,A,C)->a recovery OK")
print(f"[exact] max #vectors sharing one coarse (m,A), A<=12: {max(collisions.values())} "
      f"at {max(collisions, key=collisions.get)}  [=C(A-1,m-1)]")

# C bounds sharpness
for m in range(1, 9):
    for A in range(m, 25):
        cs = [C_of(list(a)) for a in compositions(A, m)] if A <= 16 else None
        a_min = [1]*(m-1) + [A-m+1]
        a_max = [A-m+1] + [1]*(m-1)
        cmin, cmax = C_of(a_min), C_of(a_max)
        assert cmin == 3**m - 2**m
        if cs is not None:
            assert min(cs) == cmin and max(cs) == cmax
print("[exact] C_min = 3^m-2^m (a=(1,...,1,A-m+1)); C_max at a=(A-m+1,1,...,1); sharp for A<=16,m<=8")
for m, A in [(10, 16), (50, 79), (100, 158)]:
    cmin = 3**m - 2**m
    cmax = C_of([A-m+1] + [1]*(m-1))
    print(f"        m={m} A={A}: delta=C/2^A in [{cmin/2**A:.3e}, {cmax/2**A:.4f}], "
          f"Cmax/Cmin={cmax/cmin:.3e}, mu=3^m/2^A={3**m/2**A:.4f}")

# concatenation law + order matters
for _ in range(2000):
    a = [rng.randint(1, 6) for _ in range(rng.randint(1, 8))]
    b = [rng.randint(1, 6) for _ in range(rng.randint(1, 8))]
    assert C_of(a+b) == 3**len(b)*C_of(a) + 2**sum(a)*C_of(b)
print("[exact] concatenation C(a++b)=3^|b| C(a)+2^{A_a} C(b): 2000 random checks OK")

# ---------- 2. Unconditioned long segments vs iid Geometric(1/2) ----------
def stats(segs):
    flat = [e for a in segs for e in a]
    n = len(flat); mean = sum(flat)/n
    p1 = sum(e == 1 for e in flat)/n
    # lag-1 autocorrelation pooled within segments
    pairs = [(a[i], a[i+1]) for a in segs for i in range(len(a)-1)]
    mx = sum(p[0] for p in pairs)/len(pairs); my = sum(p[1] for p in pairs)/len(pairs)
    cov = sum((p[0]-mx)*(p[1]-my) for p in pairs)/len(pairs)
    vx = sum((p[0]-mx)**2 for p in pairs)/len(pairs); vy = sum((p[1]-my)**2 for p in pairs)/len(pairs)
    trans11 = (sum(1 for p in pairs if p[0] == 1 and p[1] == 1) /
               max(1, sum(1 for p in pairs if p[0] == 1)))
    # runs of 1s: mean length of maximal runs, max run
    runs = []
    for a in segs:
        r = 0
        for e in a + [0]:
            if e == 1: r += 1
            elif r: runs.append(r); r = 0
    return dict(mean=mean, p1=p1, lag1=cov/math.sqrt(vx*vy), trans11=trans11,
                mean_run=sum(runs)/len(runs), max_run=max(runs),
                meanA=sum(sum(a) for a in segs)/len(segs))

for sign, label in [(+1, "3x+1"), (-1, "3x-1")]:
    N, m = 20000, 100
    segs = []
    maxA = 0
    for _ in range(N):
        x = rng.getrandbits(512) | 1 | (1 << 511)
        a, land = segment(x, m, sign)
        segs.append(a); maxA = max(maxA, sum(a))
    s = stats(segs)
    # theory: mean 2 (se of mean over N*m iid, var=2), p1=1/2, lag1=0, trans11=1/2
    print(f"[mc {label}] N={N} starts uniform odd 512-bit, m={m}, maxA={maxA} (<<512: exact Haar regime)")
    print(f"        mean a={s['mean']:.5f} (theory 2, se~{math.sqrt(2/(N*m)):.5f}); "
          f"P(a=1)={s['p1']:.5f} (1/2); lag1={s['lag1']:+.5f} (0, se~{1/math.sqrt(N*(m-1)):.5f}); "
          f"P(next=1|a=1)={s['trans11']:.5f} (1/2)")
    print(f"        mean run of 1s={s['mean_run']:.4f} (theory 2); max run={s['max_run']}; mean A={s['meanA']:.3f} (200)")
    if sign == +1:
        real_segs = segs
        # triple pattern frequencies, capped at >=4
        cnt = Counter(tuple(min(e, 4) for e in a[i:i+3]) for a in segs for i in range(m-2))
        tot = sum(cnt.values()); worst = []
        for pat, c in cnt.items():
            p = 1.0
            for e in pat: p *= (0.5**e if e < 4 else 0.125)
            z = (c - tot*p)/math.sqrt(tot*p*(1-p)); worst.append((abs(z), pat, c, tot*p))
        worst.sort(reverse=True)
        print(f"        triples capped>=4: {len(cnt)}/64 patterns seen, worst |z|={worst[0][0]:.2f} "
              f"pat={worst[0][1]} obs={worst[0][2]} exp={worst[0][3]:.1f} (64 cells, |z|~2.5 expected by chance)")
        # coarse vs fine collisions / entropy of A
        coarse = Counter((m, sum(a)) for a in segs)
        fine = Counter(tuple(a) for a in segs)
        pA = Counter(sum(a) for a in segs)
        H_A = -sum((c/N)*math.log2(c/N) for c in pA.values())
        print(f"        collisions: distinct fine vectors={len(fine)}/{N}; distinct A values={len(pA)}; "
              f"empirical H(A)={H_A:.2f} bits vs H(fine)=2m=200 bits (theory)")

# ---------- 3. Permutation (shuffle) test: order-sensitive stats ----------
def order_stats(a):
    runs = 1 + sum(1 for i in range(1, len(a)) if (a[i] == 1) != (a[i-1] == 1))
    # max partial drift of S_k - 2k, and log10 C (order-sensitive)
    S = 0; drift = 0
    for k, e in enumerate(a, 1):
        S += e; drift = max(drift, abs(S - 2*k))
    return runs, drift, math.log10(C_of(a))

sub = real_segs[:2000]
real = [order_stats(a) for a in sub]
shuf = []
for a in sub:
    acc = [0.0]*3
    for _ in range(20):
        b = a[:]; rng.shuffle(b)
        o = order_stats(b)
        for i in range(3): acc[i] += o[i]/20
    shuf.append(acc)
for i, name in enumerate(["#runs(1 vs >1)", "max|S_k-2k|", "log10 C"]):
    d = [real[j][i] - shuf[j][i] for j in range(len(sub))]
    md = sum(d)/len(d); sd = math.sqrt(sum((v-md)**2 for v in d)/len(d))
    print(f"[perm] {name}: mean(real-shuffled)={md:+.5f}, se={sd/math.sqrt(len(d)):.5f}, z={md/(sd/math.sqrt(len(d))):+.2f}")

# ---------- 4. Selection bias demos ----------
# (a) small starts conditioned to survive >=40 odd steps before hitting 1
m = 40; surv = []; total = 0
for x0 in range(3, 200001, 2):
    total += 1; x = x0; a = []
    while x != 1 and len(a) < m:
        y = 3*x+1; e = v2(y); a.append(e); x = y >> e
    if len(a) == m and x != 1:
        surv.append(a)
s = stats(surv)
print(f"[bias] odd starts<200000: {len(surv)}/{total} survive {m} odd steps w/o hitting 1 "
      f"({100*len(surv)/total:.2f}%); conditioned mean a={s['mean']:.4f} (vs 2), P(a=1)={s['p1']:.4f} (vs 1/2), "
      f"mean A={s['meanA']:.2f} (vs {2*m})")
# (b) unconditioned segments conditioned post hoc on A/m < log2(3) (multiplier>1)
sel = [a for a in real_segs if sum(a)/len(a) < math.log2(3)]
s = stats(sel)
print(f"[bias] post-hoc A/m<log2(3) on unconditioned segs: {len(sel)}/{len(real_segs)} kept; "
      f"mean a={s['mean']:.4f}, P(a=1)={s['p1']:.4f} -- apparent 'forbidden large a' is pure conditioning")
# (c) segments starting at a local minimum below start... simple: start at record peak of own orbit
#     (peak-chasing selects preceding run, biases following a upward/downward?) report only.
peaks = []
for x0 in range(3, 50001, 2):
    x = x0; traj = []
    while x != 1 and len(traj) < 500:
        y = 3*x+1; e = v2(y); traj.append((x, e)); x = y >> e
    if len(traj) >= 60:
        i = max(range(len(traj)-40), key=lambda i: traj[i][0])
        peaks.append([traj[j][1] for j in range(i, i+40)])
s = stats(peaks)
print(f"[bias] 40 steps from own-orbit peak (starts<50000, {len(peaks)} orbits): mean a={s['mean']:.4f}, "
      f"P(a=1)={s['p1']:.4f}, first-step mean a={sum(a[0] for a in peaks)/len(peaks):.4f}")
# (d) permutation test on the survivor segments themselves: order vs own multiset
def ost2(a):
    runs = 1 + sum(1 for i in range(1, len(a)) if (a[i] == 1) != (a[i-1] == 1))
    return runs, math.log10(C_of(a)), a[0], sum(a[:10]), sum(a[-10:])
sub = surv[::23][:2000]
real = [ost2(a) for a in sub]; sh = []
for a in sub:
    acc = [0.0]*5
    for _ in range(20):
        b = a[:]; rng.shuffle(b); o = ost2(b)
        for i in range(5): acc[i] += o[i]/20
    sh.append(acc)
for i, name in enumerate(["#runs", "log10 C", "a0", "sum first10 a", "sum last10 a"]):
    d = [real[j][i] - sh[j][i] for j in range(len(sub))]
    md = sum(d)/len(d); sd = math.sqrt(sum((v-md)**2 for v in d)/len(d))
    print(f"[perm-surv] {name}: real={sum(r[i] for r in real)/len(real):.4f} "
          f"shuffled={sum(s[i] for s in sh)/len(sh):.4f} diff={md:+.4f} z={md/(sd/math.sqrt(len(d))):+.2f}")
print("DONE")
