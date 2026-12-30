#!/usr/bin/env python3
"""Track C adversarial audit of the 41 extra5 chains (30 Dec 2026).

Independent re-derivation, exact rational arithmetic (Fraction) for every
certificate; mpmath used ONLY to guess Farey candidates r/s, each then
certified exactly. Two forms per m_loc:

 (O) original extra5 Part II (experiments/track-a/trackA_2026-12-29_extra5.py):
     E = [ (97(m-h)+73)/(54*2^71)  (0 if h=m)
           + sum_{j<h} 3/2^{min(floor((ceil(Klo/m)-1)(200/317)^j),400)} ]
         / (3*Klo*ln2_lo),  h minimising E.
 (L) Lean form actually available to Tracks A/B (MlocChain.bootstrap_level):
     Sbound = (97(m-h)+73)/(54*2^71) + 3/2^{E0-1}   [segment term kept
              even at h=m; geometric tail instead of exact sum]
     E = Sbound/(3*Klo*(69/100))                     [ln2 >= 69/100]
     E0 maximal with E0+1 <= (200/317)^{h-1} * Klo/m (exact), E0>=1,
     h minimising E.  Farey side checks are the EXACT rational
     inequalities consumed by MlocChain.delta_gt_of_rat /
     delta_add_lt_of_rat (10^46 enclosures), not just pL/qL<delta etc.

Final crossing is checked against BOTH the true cited upper bound
1.4784*m*delta^m (delta enclosed exactly) and the crude Lean-usable
1.4784*m*(317/200)^m (delta < 317/200, CycleSBound.logb_two_three_bounds).
Also: m<=49 opening-vs-upper (incl. monotonicity and crude form), m=0,
and trivial / 3n-1 controls for hexcl90's statement shape.
"""
from fractions import Fraction as F
from math import floor, gcd
from mpmath import mp, mpf, log as mplog, floor as mpfloor
mp.dps = 80
DELTA_NUM = mplog(3) / mplog(2)

# ---- exact ln/delta enclosures (atanh series, geometric tail) ----
def ln_interval(y, N):
    partial = sum(F(2) * y ** (2 * k + 1) / (2 * k + 1) for k in range(N))
    tail = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail

ln2_lo, ln2_hi = ln_interval(F(1, 3), 60)
ln3_lo, ln3_hi = ln_interval(F(1, 2), 90)
d_lo, d_hi = ln3_lo / ln2_hi, ln3_hi / ln2_lo
assert F(79, 50) < d_lo < d_hi < F(317, 200)
assert 2 ** 317 > 3 ** 200 and 2 ** 79 < 3 ** 50

# Lean 10^46 enclosures (MlocChain.log_two_rat_bounds etc.), copied digits:
LN2_LO_R = F(6931471805599453094172321214581765680755001341, 10 ** 46)
LN2_HI_R = F(6931471805599453094172321214581765680755001346, 10 ** 46)
LN32_LO_R = F(4054651081081643819780131154643491365719904233, 10 ** 46)
LN32_HI_R = F(4054651081081643819780131154643491365719904236, 10 ** 46)
# sanity: these really enclose (against our independent enclosures)
assert LN2_LO_R < ln2_hi and ln2_lo < LN2_HI_R
assert LN32_LO_R < ln3_hi - ln2_lo and ln3_lo - ln2_hi < LN32_HI_R

K_OPEN = 700_000_000_000          # Lean form: 700000000000 <= K
X0 = 2 ** 71

def upper_true_hi(m):   # >= 1.4784*m*delta^m, exact
    return F(14784, 10000) * m * d_hi ** m
def upper_crude(m):     # > 1.4784*m*delta^m via delta<317/200, exact
    return F(14784, 10000) * m * F(317, 200) ** m

# ---- Farey certificate (guess numeric, certify exact, incl. Lean checks) ----
def _cf(x, n=120):
    a = []
    for _ in range(n):
        ai = int(mpfloor(x)); a.append(ai); x = 1 / (x - ai)
    return a
def _conv(a):
    pm2, pm1, qm2, qm1 = 0, 1, 1, 0
    for ai in a:
        p, q = ai * pm1 + pm2, ai * qm1 + qm2
        pm2, pm1, qm2, qm1 = pm1, p, qm1, q
    return pm1, qm1

def certify(E):
    """Return dict with r,s,pL,qL,pR,qR; assert every exact check,
    including the two rational inequalities delta_gt_of_rat /
    delta_add_lt_of_rat consume."""
    err = mpf(E.numerator) / mpf(E.denominator)
    A, B = _cf(DELTA_NUM), _cf(DELTA_NUM + err)
    k = 0
    while A[k] == B[k]:
        k += 1
    r, s = _conv(A[:k] + [min(A[k], B[k]) + 1])
    assert gcd(r, s) == 1 and s > 1
    inv = pow(r, -1, s)
    qL = inv % s or s;  pL = (r * qL - 1) // s
    qR = (-inv) % s or s; pR = (r * qR + 1) // s
    assert r * qL - pL * s == 1 and pR * s - r * qR == 1
    assert F(pL, qL) < d_lo and F(pR, qR) > d_hi + E
    # Lean-side exact checks:
    assert (F(pL, qL) - 1) * LN2_HI_R < LN32_LO_R, "delta_gt_of_rat fails"
    assert LN32_HI_R < (F(pR, qR) - 1 - E) * LN2_LO_R, "delta_add_lt_of_rat fails"
    return dict(r=r, s=s, pL=pL, qL=qL, pR=pR, qR=qR)

# ---- error bounds ----
def E_orig(Klo, h, m):
    Km = -(-Klo // m)
    negl = sum(F(3, 2 ** min(floor(F(Km - 1) * F(200, 317) ** j), 400))
               for j in range(h))
    first = F(97 * (m - h) + 73, 54 * X0) if h < m else F(0)
    return (first + negl) / (3 * Klo * ln2_lo)

def E_lean(Klo, h, m):
    """(E, E0) or None if no E0>=1 satisfies the exponent condition."""
    cap = F(200, 317) ** (h - 1) * F(Klo, m)     # need E0+1 <= cap
    # cap E0 at 400: still E0+1<=cap when cap>=401, and 3/2^399 is
    # negligible vs the segment term; uncapped E0 at small h is ~Klo/m
    # (2**E0 would be astronomically large -- also a Lean norm_num trap).
    E0 = min(floor(cap) - 1, 400)
    if E0 < 1:
        return None
    assert F(E0 + 1) <= cap
    Sbound = F(97 * (m - h) + 73, 54 * X0) + F(3, 2 ** (E0 - 1))
    return Sbound / (3 * Klo * F(69, 100)), E0

def run_chain(m, form):
    """Iterate from K_OPEN until s crosses crude upper; record levels.
    Returns (levels, crossed_true_at, crossed_crude_at)."""
    Klo, levels = K_OPEN, []
    while True:
        if form == 'O':
            h, E = min(((h, E_orig(Klo, h, m)) for h in range(1, m + 1)),
                       key=lambda t: t[1])
            E0 = None
        else:
            cands = [(E_lean(Klo, h, m), h) for h in range(1, m + 1)]
            cands = [(c, h) for c, h in cands if c is not None]
            assert cands, (m, Klo)
            (E, E0), h = min(cands, key=lambda t: t[0][0])
        cert = certify(E)
        levels.append(dict(Klo=Klo, h=h, E0=E0, E=E, **cert))
        s = cert['s']
        if s > upper_crude(m):
            return levels
        assert s > Klo, (m, form, Klo, s)   # stall would break the chain
        Klo = s
        assert len(levels) < 30

print("delta enclosure width ~ %.3e" % float(d_hi - d_lo))
print("\n== m<=49: opening vs upper (exact) ==")
# upper_m increasing in m (ratio (m+1)/m * delta > 1 since delta>79/50>... )
assert all(upper_true_hi(m + 1) > upper_true_hi(m) for m in range(1, 50))
assert all(upper_crude(m + 1) > upper_crude(m) for m in range(1, 50))
print("upper_true_hi(49) = %.6e  < 7e11: %s" % (float(upper_true_hi(49)),
      upper_true_hi(49) < K_OPEN))
print("upper_crude(49)   = %.6e  < 7e11: %s   ratio 7e11/crude = %.4f"
      % (float(upper_crude(49)), upper_crude(49) < K_OPEN,
         float(F(K_OPEN) / upper_crude(49))))
print("upper_crude(50)   = %.6e  > 7e11: %s  (so 49/50 split is sharp "
      "for opening-vs-upper alone)" % (float(upper_crude(50)),
      upper_crude(50) > K_OPEN))
print("m=0: upper formula gives 0 < K; but cited formula's range at m=0 "
      "is not in the journal -- m>=1 must come from dynamics "
      "(cycle_blocks_exist hm_pos), not from the cited bound.")

print("\n== 41 chains m=50..90, original (O) vs Lean (L) form ==")
print("%-4s %-6s %-6s %-22s %-10s %-22s %-10s" %
      ("m", "levO", "levL", "final s (O)", "s/crudeO", "final s (L)", "s/crudeL"))
summary = {}
for m in range(50, 91):
    lo, ll = run_chain(m, 'O'), run_chain(m, 'L')
    so, sl = lo[-1]['s'], ll[-1]['s']
    # both cross true upper a fortiori; record first crossing level
    assert so > upper_true_hi(m) and sl > upper_true_hi(m)
    summary[m] = (lo, ll)
    print("%-4d %-6d %-6d %-22d %-10.4f %-22d %-10.4f" %
          (m, len(lo), len(ll), so, float(F(so) / upper_crude(m)),
           sl, float(F(sl) / upper_crude(m))))

totO = sum(len(v[0]) for v in summary.values())
totL = sum(len(v[1]) for v in summary.values())
print("\ntotal levels: original %d, Lean-form %d (41 chains each)" % (totO, totL))
worst = min(summary, key=lambda m: float(F(summary[m][1][-1]['s']) / upper_crude(m)))
print("tightest Lean-form final margin vs crude upper: m=%d ratio %.6f"
      % (worst, float(F(summary[worst][1][-1]['s']) / upper_crude(worst))))
# Did any Lean chain need an extra level beyond first true-upper crossing
# because crude (317/200) upper is larger?
extra = []
for m, (lo, ll) in summary.items():
    first_true = next(i for i, lv in enumerate(ll) if lv['s'] > upper_true_hi(m))
    if first_true < len(ll) - 1:
        extra.append(m)
print("Lean chains needing extra level(s) solely for crude-vs-true upper: %s" % extra)
# h/E0 ranges actually used in Lean form (for A/B instantiation planning)
hs = [lv['h'] for _, ll in summary.values() for lv in ll]
e0s = [lv['E0'] for _, ll in summary.values() for lv in ll]
print("Lean-form h range %d..%d, E0 range %d..%d" % (min(hs), max(hs), min(e0s), max(e0s)))
# sanity: m=91 Lean chain reproduces MlocChain's six levels?
ll91 = run_chain(91, 'L') if False else None
Klo, seq91 = K_OPEN, []
while Klo < 205632218873398596256:
    cands = [(E_lean(Klo, h, 91), h) for h in range(1, 92)]
    cands = [(c, h) for c, h in cands if c is not None]
    (E, E0), h = min(cands, key=lambda t: t[0][0])
    s = certify(E)['s']; seq91.append((h, E0, Klo, s)); Klo = s
print("m=91 Lean-form re-derivation (h,E0,Klo->s):")
for t in seq91: print("   ", t)
assert [t[3] for t in seq91] == [5750934602875680, 397560349370386783,
    4640282259296926456, 27444133206411171953, 77692117359936589403,
    205632218873398596256], "does not match MlocChain plateau levels"
print("matches MlocChain.plateauK0_le_of_opening levels exactly")

for m in (70, 86, 90):
    print("m=%d Lean-form levels (h,E0,Klo->s): %s" % (m,
        [(lv['h'], lv['E0'], lv['Klo'], lv['s']) for lv in summary[m][1]]))

print("\n== controls: trivial cycle and 3n-1 cycles vs hexcl90 shape ==")
def v2(n):
    n = abs(n); a = 0
    while n % 2 == 0: n //= 2; a += 1
    return a
def accel(s, x):
    a = v2(3 * x + s); return (3 * x + s) // 2 ** a, a
def orbit(s, x0):
    xs, x = [], x0
    while x not in xs:
        xs.append(x); x, _ = accel(s, x)
    assert x == xs[0]
    return xs
for name, s, x0 in [("trivial +1", +1, 1), ("3n-1 cycle 1", -1, 1),
                    ("3n-1 cycle 5", -1, 5), ("3n-1 cycle 7/17", -1, 7),
                    ("negative -1", +1, -1), ("negative -5", +1, -5),
                    ("negative -17", +1, -17)]:
    xs = orbit(s, x0)
    exps = [accel(s, x)[1] for x in xs]
    mloc = sum(1 for e in exps if e >= 2)
    print("%-16s K=%-3d cycle=%s exps=%s m_loc=%d  (<=90: %s, opening "
          "7e11<=K: %s, hmin 2^71<min: %s)"
          % (name, len(xs), xs, exps, mloc, mloc <= 90,
             K_OPEN <= len(xs), all(2 ** 71 < x for x in xs)))
print("\nALL AUDIT CHECKS PASSED")
