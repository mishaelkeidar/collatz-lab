#!/usr/bin/env python3
"""Track C adversarial audit controls for Bridge.lean (30 Dec 2026).
Exact rational arithmetic only. accel_s(x) = (3x+s)/2^v2(3x+s), s=+1/-1,
for odd x (also negative odd x, where 3x+s != 0)."""
from fractions import Fraction as F

def v2(n):
    n = abs(n); a = 0
    while n % 2 == 0:
        n //= 2; a += 1
    return a

def accel(s, x):
    a = v2(3*x + s)
    return (3*x + s)//(2**a), a

def orbit(s, x0):
    xs, seen = [], {}
    x = x0
    while x not in seen:
        seen[x] = len(xs); xs.append(x)
        x, _ = accel(s, x)
    i = seen[x]
    assert i == 0, (s, x0, xs)
    return xs

def blocks(s, xs):
    """Block decomposition as in CycleBlocks: terminating positions
    q = {j<K: exp>=2}; block i starts just after q[i-1] cyclically,
    k = length incl. peak, ell = terminating exp - 1, T = recip sum.
    Returns list of dicts, or None if no terminating position."""
    K = len(xs)
    exps = [accel(s, x)[1] for x in xs]
    q = [j for j in range(K) if exps[j] >= 2]
    if not q:
        return None, exps
    m = len(q); out = []
    for i in range(m):
        start = (q[i-1] + 1) % K
        k = (q[i] - q[i-1]) % K or K
        terms = [xs[(start+t) % K] for t in range(k)]
        out.append(dict(n=terms[0], k=k, ell=exps[q[i]]-1,
                        peak=terms[-1], terms=terms,
                        T=sum(F(1, t) for t in terms)))
    return out, exps

def check_H(bl, X0):
    """Abstract H0-H6 of SegmentBound for cyclic block list, X0 Fraction.
    Returns dict of bools (H4/H5/H6 quantify over i with antecedent)."""
    m = len(bl)
    H = {}
    H['H0'] = all(b['k'] >= 1 and b['ell'] >= 1 for b in bl)
    H['H1'] = all(X0 < b['n'] for b in bl)
    H['H2'] = all(b['T'] < F(3, b['n']) for b in bl)
    H['H3'] = all(b['T'] <= (3 - 3*F(2,3)**b['k'])/b['n'] for b in bl)
    H['H4'] = all(b['ell'] != 1 or
                  F(1,2)*F(3,2)**b['k']*b['n'] <= bl[(i+1) % m]['n']
                  for i, b in enumerate(bl))
    H['H5'] = all(b['ell'] < 2 or 2*X0 <= b['n'] for b in bl)
    H['H6'] = all(not (b['k'] == 3 and b['ell'] == 1
                       and bl[(i+1) % m]['ell'] >= 2)
                  or F(32,27)*X0 < b['n'] for i, b in enumerate(bl))
    return H

def hpred_literal(xs, X0):
    """Literal hpred of segment_bound_of_cycle (accel = accel_+):
    forall y in xs, k>=1, 2^k | y+1, 3<=accelExp_+(accel_+^[k-1] y):
    X0+1 <= (y-1)//2. Returns (holds, list of triggering (y,k,peak,exp,pred))."""
    trig = []
    for y in set(xs):
        k = 1
        while (y+1) % (2**k) == 0:
            z = y
            for _ in range(k-1):
                z, _ = accel(+1, z)
            e = accel(+1, z)[1]
            if e >= 3:
                trig.append((y, k, z, e, (y-1)//2))
            k += 1
    return all(X0 + 1 <= t[4] for t in trig), trig

def report(name, s, x0, X0s):
    xs = orbit(s, x0)
    bl, exps = blocks(s, xs)
    print(f"\n== {name}: s={s:+d} cycle={xs} exps={exps} K={len(xs)}")
    print(f"   recip sum={sum(F(1,x) for x in xs)} "
          f"~{float(sum(F(1,x) for x in xs)):.6f}")
    if bl is None:
        print("   blocks: NONE (no terminating exp>=2; m=0)")
    else:
        for b in bl:
            print(f"   block n={b['n']} k={b['k']} ell={b['ell']} "
                  f"peak={b['peak']} terms={b['terms']} T={b['T']} "
                  f"~{float(b['T']):.6f}  H3rhs="
                  f"{(3-3*F(2,3)**b['k'])/b['n']} "
                  f"H4lhs={F(1,2)*F(3,2)**b['k']*b['n']}")
        for X0 in X0s:
            print(f"   X0={X0}: H={check_H(bl, X0)}  "
                  f"concl_full: {sum(b['T'] for b in bl)} < "
                  f"{F(97*len(bl)+73,54)/X0} ? "
                  f"{sum(b['T'] for b in bl) < F(97*len(bl)+73,54)/X0}")
    # literal Bridge hypotheses on the sequence xs (accel_+ step etc.)
    step_ok = all(accel(+1, xs[i])[0] == xs[(i+1) % len(xs)]
                  for i in range(len(xs))) if all(x > 0 for x in xs) else None
    print(f"   accel_+ images={[accel(+1,x)[0] if 3*x+1 != 0 else None for x in xs]}"
          f"  hstep(accel_+)={step_ok}")
    if all(x > 0 for x in xs):
        for X0 in X0s:
            ok, trig = hpred_literal(xs, X0)
            print(f"   X0={X0}: hmin={all(X0 < x for x in xs)} "
                  f"hpred_literal={ok} triggers={trig}")
    return xs, bl

# 1. Trivial cycle, accel_+
xs, bl = report("trivial +1", +1, 1, [F(1,2), F(1), F(2**71)])
assert xs == [1] and bl[0]['n'] == 1 and bl[0]['k'] == 1 and bl[0]['ell'] == 1
assert check_H(bl, F(1,2)) == {h: True for h in
       ['H0','H1','H2','H3','H4','H5','H6']}
assert check_H(bl, F(1))['H1'] is False
ok, trig = hpred_literal([1], F(2**71))
assert ok and trig == [], "hpred must be vacuous at trivial cycle"
print("ASSERT trivial: H0-H6 hold iff X0<1 (H1 sole failure at X0>=1);"
      " hpred vacuous for ALL X0; conclusion at X0=2^71 would be FALSE"
      " (1 < tiny), so hmin is the unique blocker.")

# 2. 3n-1 positive cycles
xs5, bl5 = report("3n-1 cycle 5", -1, 5, [F(1), F(4), F(2**71)])
xs17, bl17 = report("3n-1 cycle 17", -1, 17, [F(16), F(20), F(25), F(2**71)])
assert xs5 == [5, 7] and xs17 == [17, 25, 37, 55, 41, 61, 91]
# H3/H4 fail for minus blocks at every X0 (X0-independent)
for bl in (bl5, bl17):
    H = check_H(bl, F(1))
    assert H['H3'] is False and H['H4'] is False, H
print("ASSERT 3n-1 blocks: H3 and H4 FAIL (sign-sensitive growth),"
      " H0/H2 hold; H5/H6 as printed per X0.")
# merging predecessor, sign-flipped: pred=(n+1)/2 for ell>=2 blocks
for bl in (bl5, bl17):
    for b in bl:
        if b['ell'] >= 2:
            pred = (b['n']+1)//2
            print(f"   ell>=2 block n={b['n']} k={b['k']} ell={b['ell']} "
                  f"pred_-=(n+1)/2={pred}; pred orbit (accel_-):", end=" ")
            z, seq = pred, [pred]
            for _ in range(6):
                z, _ = accel(-1, z); seq.append(z)
            print(seq)
assert (41+1)//2 == 21 and 17 < 21 < 41
# literal hpred triggers
ok, trig = hpred_literal(xs5, F(4)); assert not ok and trig == [(5,1,5,4,2)]
ok, trig = hpred_literal(xs5, F(1)); assert ok
print("ASSERT literal hpred on [5,7]: trigger (y=5,k=1,exp=4,pred=2);"
      " holds iff X0<=1, although hmin holds for X0<5.")

# 3. Negative cycles of accel_+ (= negated 3n-1 cycles), and -1
for x0 in (-1, -5, -17):
    xs, bl = report(f"accel_+ negative {x0}", +1, x0, [F(1,2)])
print("NOTE negative cycles: not typeable as x:N->N with hxpos;"
      " block n<0 not typeable in SegmentBound (n:N->N);"
      " |n| block data = 3n-1 data above, H3/H4 fail; -1 has exp=1, ell=0, m=0.")

# 4. 3n-1 trivial cycle 1: exp=1, no blocks
xs, bl = report("3n-1 trivial 1", -1, 1, [F(1,2)])
assert bl is None

# 5. hpred is stronger than block-form: triggers at non-block-minima?
#    Search small odd y: trigger (k, peak exp>=3) with y not a block min
#    of its own run is impossible to phrase without a cycle; instead check
#    the structural claim: trigger => k = v2(y+1) (maximal), a=(y+1)/2^k odd.
bad = []
for y in range(1, 200000, 2):
    k = 1
    while (y+1) % (2**k) == 0:
        z = y
        for _ in range(k-1):
            z, _ = accel(+1, z)
        if accel(+1, z)[1] >= 3 and k != v2(y+1):
            bad.append((y, k))
        k += 1
assert bad == []
print("ASSERT (y<200000 odd): hpred trigger => k=v2(y+1) maximal,"
      " so cofactor a odd; Lemma-9 merge applies at any such y.")

# 6. Segment conclusion vs hmin alone: hmin gives sum < K/X0;
#    Bridge gives ~1.796*m/X0. Ratio K/m unbounded in principle.
print("\nALL CHECKS PASSED")

# 7. segment_bound_of_blocks hypotheses (literal accel_+) on 3n-1 block data
def blocks_hyps(bl, X0):
    m = len(bl); out = {}
    out['hnpos'] = all(b['n'] > 0 for b in bl)
    out['hnodd'] = all(b['n'] % 2 == 1 for b in bl)
    out['hk1'] = all(b['k'] >= 1 for b in bl)
    def it(y, t):
        for _ in range(t):
            y, _ = accel(+1, y)
        return y
    out['hrun'] = all(accel(+1, it(b['n'], t))[1] == 1
                      for b in bl for t in range(b['k']-1))
    out['hterm'] = all(accel(+1, it(b['n'], b['k']-1))[1] >= 2 for b in bl)
    out['hdvd'] = all((b['n']+1) % 2**b['k'] == 0 for b in bl)
    out['hTdef'] = all(b['T'] == sum(F(1, it(b['n'], t))
                       for t in range(b['k'])) for b in bl)
    out['hnext'] = all(bl[(i+1) % m]['n'] == it(b['n'], b['k'])
                       for i, b in enumerate(bl))
    out['hH1'] = all(X0 < b['n'] for b in bl)
    out['hpred_block'] = all(
        accel(+1, it(b['n'], b['k']-1))[1] - 1 < 2
        or X0 + 1 <= (b['n']-1)//2 for b in bl)
    out['literal_ell'] = [accel(+1, it(b['n'], b['k']-1))[1]-1 for b in bl]
    return out

bl_triv, _ = blocks(+1, [1])
for name, bl, X0 in [("trivial", bl_triv, F(1,2)), ("3n-1/5", bl5, F(4)),
                     ("3n-1/17", bl17, F(16))]:
    print(name, "segment_bound_of_blocks hyps:", blocks_hyps(bl, X0))
