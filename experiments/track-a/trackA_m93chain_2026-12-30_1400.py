"""Track A, 30 Dec 2026 14:00: extra5/extra6+Farey chain at m_loc = 93.

Question: does the chain that (modulo cited inputs) excluded
m_loc <= 92 also exclude m_loc = 93 itself?  If not, what K range
is forced, and what is the exact gap factor?

Answer certified here (exact rational arithmetic throughout;
mpmath only guesses continued-fraction / Farey candidates, every
candidate is then verified exactly):

NO -- the chain does not close at m_loc = 93, but it forces
K in {q, 2q} with q = 205,632,218,873,398,596,256 (the same
plateau as m_loc = 91, 92), modulo the cited inputs below.

1. Opening (m-independent, as at m_loc = 92): S <= K/X0 gives
   E0 = 1/(3 X0 ln2) and the exact Farey certificate K >=
   72,057,431,991, modulo cited verification X0 = 2^71 only.
2. Repaired extra5 chain (max-k block + backward chain + segment
   bound ((97*rem+73)/54)/X0, rem = 93-h) reaches the same
   plateau q and stalls: min_h E_seg is a factor ~30.6 above the
   plateau gap p/q - delta = 6.244681e-43.
3. extra6 counting at the plateau, m_loc = 93: x_(1) >= 30.03 and
   x_(2) >= 47.59 are BOTH below the verification cap 71, so two
   blocks contribute the full 3/X0 each:
   S <= 6.1875/X0, E_count/gap = 9.8138.  Deleting all r >= 3
   terms still leaves factor 9.516; the two small blocks alone
   are the obstruction.  (Sanity: m_loc = 91 gives 0.297 < 1,
   m_loc = 92 gives 5.0556, reproducing extra6 / the 92 chain.)
4. Refined Farey enumeration (as at m_loc = 92, now with the
   larger cited upper bound upper93 = 1.4784*93*delta^93
   < 5.49593e20, i.e. upper93/q = 2.6727):
   - A/K > p/q, A/K != p/q: gap >= gap_lo + 1/(upper93*q)
     > E_count(q) >= E_count(K).  Excluded.  (In fact this case
     is excluded for ALL K >= q without any upper bound:
     K*gap_lo + 1/q > S_bound(q)/(3 ln2_lo), checked exactly.)
   - A/K = p/q: q | K and q <= K < upper93 < 3q, so K = q or 2q.
     (Without the upper bound, K = t*q with t >= 3 is still
     excluded: forced S > 3*t*q*ln2*gap grows in t while the
     counting bound S_bound(t*q) <= S_bound(3q) already
     contradicts t = 3, checked exactly.)
   - delta < A/K < p/q: then p42/q42 < A/K < p/q for the
     consecutive convergents p42/q42 < delta < p/q (det = 1),
     so (A,K) = v(p,q) + u(p42,q42) with u,v >= 1 and
     K = v*q + u*q42.  Under K < upper93 the only possibilities
     are (u,v) in {(1,1),(2,1),(1,2)}, and all three fractions
     are < delta exactly.  Excluded.  (Why: A/K > delta forces
     v/u > T = (d_lo*q42-p42)/(p-d_lo*q) = 37...., so v >= 38,
     far beyond the upper bound.)
   Hence m_loc = 93 forces K in {q, 2q}, modulo cited inputs.
   The between-convergents case is the ONLY step using the
   upper bound at m_loc = 93.
5. Forced S at the two surviving values (exact identity
   gap = sum_x ln(1+1/(3x))/(K ln2) at A/K = p/q):
   K = q:  S*X0 = 0.63048942217073..., every n_i > 1.586069 X0,
           x_(3) >= 75.44, but TWO blocks may sit at scale X0
           (counting only gives x_(2) >= 47.59), so the twin-
           minima residue DFS that killed K = q at m_loc = 92
           does not apply as-is.
   K = 2q: S*X0 = 1.26097884434147..., x_(1) >= 60.06,
           x_(2) >= 95.19, rest (r>=2) <= 1.8e-7/X0, so
           T(n_(1))*X0 = 1.260979 up to 1.8e-7 and
           X0 < n_(1) < 2.379 X0: a single-small-minimum
           configuration, structurally like K = q at m_loc = 92
           but with doubled S target and tighter n_(1) window.
   No contradiction at either value from these inequalities.
6. Gap quantification: counting must improve by factor 9.8138
   (segment bound alone by ~30.6), or verification must reach
   X0' > 13.54 * 2^71 = 2^74.76 (then E_count < gap and the
   same enumeration excludes q and 2q as well), or new
   dynamical input must kill K = q and K = 2q at m_loc = 93.

Cited / assumed inputs (not proved here):
- Verification X0 = 2^71 (Bařina, cited).
- Simons-de Weger upper-bound FORMULA K < 1.4784*m*delta^m
  evaluated at m = 93.  WARNING: in REFERENCES.md the recorded
  cited form is restricted to 1 <= m_loc <= 91; using it at
  m = 92 (previous session) and m = 93 (here) extrapolates the
  formula beyond the recorded restriction.  Only step 4,
  third bullet, depends on it.
- Segment bound: proved on paper modulo X0 and formalised in
  Lean (SegmentBound/Bridge/PredVerification) modulo cited
  verification; counting lemma: paper (extra6).  Neither is
  re-proved here; their formulas are reconstructed from
  reports/track-a/trackA_2026-12-29_{extra5,extra6,2000}.md and
  the m_loc = 92 script, and sanity-checked against the known
  m_loc = 91 / 92 numbers.
No proof of the Collatz conjecture and no novelty claim.
"""
from fractions import Fraction
from math import floor, gcd

# ---------------------------------------------------------- ln enclosures
def ln_interval(y: Fraction, N: int):
    partial = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1)
                  for k in range(N))
    tail_upper = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail_upper

ln2_lo, ln2_hi = ln_interval(Fraction(1, 3), 60)
ln3_lo, ln3_hi = ln_interval(Fraction(1, 2), 90)
d_lo, d_hi = ln3_lo / ln2_hi, ln3_hi / ln2_lo
assert Fraction(79, 50) < d_lo < d_hi < Fraction(317, 200)
assert 2 ** 317 > 3 ** 200 and 2 ** 79 < 3 ** 50
D = Fraction(317, 200)
assert d_hi < D
print("delta enclosure width ~ %.3e" % float(d_hi - d_lo))

# ------------------------------------------- Farey denominator certificate
from mpmath import mp, mpf, log as mplog, floor as mpfloor
mp.dps = 80
_delta_num = mplog(3) / mplog(2)

def _cf(x, n=100):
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

def certify_denominator(E: Fraction):
    """Neighbours L,R of r/s with det 1, L < delta, R > delta+E
    => every fraction in (delta, delta+E) has denominator >= s."""
    err = mpf(E.numerator) / mpf(E.denominator)
    A, B = _cf(_delta_num), _cf(_delta_num + err)
    k = 0
    while A[k] == B[k]:
        k += 1
    r, s = _conv(A[:k] + [min(A[k], B[k]) + 1])   # numeric guess only
    assert gcd(r, s) == 1 and s > 1
    inv = pow(r, -1, s)
    qL = inv % s or s;  pL = (r * qL - 1) // s
    qR = (-inv) % s or s; pR = (r * qR + 1) // s
    assert r * qL - pL * s == 1 and pR * s - r * qR == 1
    assert Fraction(pL, qL) < d_lo
    assert Fraction(pR, qR) > d_hi + E
    return r, s

X0 = 2 ** 71          # cited verification bound
M = 93
upper93 = Fraction(14784, 10000) * M * d_hi ** M   # cited SdW formula at 93
print("cited-formula upper bound m_loc=93: K < %.6e" % float(upper93))

# ------------------------------------------------- 1. opening, no SdW
E0 = Fraction(1, 3 * X0) / ln2_lo
r0, K_open = certify_denominator(E0)
print("\nopening: E0 = %.6e -> K >= %d" % (float(E0), K_open))
assert K_open == 72057431991

# --------------------------------------- 2. repaired chain (extra5) m=93
def repaired_E(K_lower: int, h: int, X0v: int, m_loc: int) -> Fraction:
    Km = -(-K_lower // m_loc)
    negl = sum(Fraction(3, 2 ** min(
        floor(Fraction(Km - 1) * Fraction(200, 317) ** j), 400))
        for j in range(h))
    rem = m_loc - h
    first = Fraction(97 * rem + 73, 54 * X0v) if rem else Fraction(0)
    return (first + negl) / (3 * K_lower * ln2_lo)

print("\nrepaired chain, m_loc=93, X0=2^71:")
K = K_open
while True:
    h, E = min(((h, repaired_E(K, h, X0, M)) for h in range(1, M + 1)),
               key=lambda t: t[1])
    r, s = certify_denominator(E)
    print("K>=%-22d h=%2d E_seg<=%.4e -> K>=%d" % (K, h, float(E), s))
    if s <= K:
        assert s == K
        E_seg_stall, h_stall = E, h
        break
    K = s
q, p = K, r
assert q == 205632218873398596256
assert p == 325919355854421968365
assert gcd(p, q) == 1
gap_lo = Fraction(p, q) - d_hi
gap_hi = Fraction(p, q) - d_lo
print("plateau q = %d, p/q - delta in (%.6e, %.6e)"
      % (q, float(gap_lo), float(gap_hi)))
print("segment stall: min_h E_seg = %.6e (h=%d), factor %.4f above gap"
      % (float(E_seg_stall), h_stall, float(E_seg_stall / gap_lo)))
assert E_seg_stall > gap_hi        # stall certified: p/q in interval
assert q < upper93 < 3 * q          # so p/q case gives K in {q, 2q}
print("upper93/q = %.6f  (2q < upper93 < 3q)" % float(upper93 / q))

# --------------------------------------- 3. counting lemma (extra6) m=93
def counting(m_loc: int, K0: int, X0v: int):
    def G(r):
        return (D ** (m_loc - r + 1) - 1) / (D - 1) + (r - 1)
    terms, rows = [], []
    for r in range(1, m_loc + 1):
        s_r = Fraction(K0) / G(r)
        e = min(floor(s_r), 400)
        terms.append(Fraction(3, max(X0v + 1, 2 ** e - 1)))
        if r <= 6:
            rows.append((r, s_r))
    S = sum(terms)
    return G, terms, rows, S, S / (3 * K0 * ln2_lo)

G, terms, rows, S_bound, E_count = counting(M, q, X0)
print("\ncounting at plateau, m_loc=93:")
for r, s_r in rows:
    print("r=%d  x_(r) >= %.4f (floor %d)" % (r, float(s_r), floor(s_r)))
print("S <= %.6e = %.6f/X0 ; E_count <= %.6e ; E_count/gap = %.6f"
      % (float(S_bound), float(S_bound * X0), float(E_count),
         float(E_count / gap_lo)))
assert floor(rows[0][1]) == 30 and floor(rows[1][1]) == 47
assert floor(rows[2][1]) == 75
assert E_count > gap_hi            # counting does not cross plateau
assert certify_denominator(E_count) == (p, q)   # no Farey progress
rest3 = sum(terms[2:])
print("r>=3 terms sum to %.6f/X0; r=1+r=2 alone factor %.6f above "
      "needed S" % (float(rest3 * X0),
                    float(sum(terms[:2]) / (gap_lo * 3 * q * ln2_lo))))
# sanity controls: known m_loc=91 crossing / m_loc=92 gap reproduced
for m_s, expect in ((91, 0.297388), (92, 5.055596)):
    _, _, _, _, E_s = counting(m_s, q, X0)
    print("sanity m_loc=%d: E_count/gap = %.6f" % (m_s, float(E_s / gap_lo)))
    assert abs(float(E_s / gap_lo) - expect) < 1e-5
# monotonicity spot-checks (paper argument: terms nonincreasing in K)
for Ktest in (q, 2 * q, 3 * q):
    _, _, _, S_t, E_t = counting(M, Ktest, X0)
    print("counting at K=%d*q: S_bound*X0 = %.6f, E/gap = %.6f"
          % (Ktest // q, float(S_t * X0), float(E_t / gap_lo)))

# --------------------------------------- 4. refined Farey enumeration
cf = _cf(_delta_num, 60)
p42, q42 = _conv(cf[:43])
p43, q43 = _conv(cf[:44])
assert (p43, q43) == (p, q)
assert Fraction(p42, q42) < d_lo and Fraction(p, q) > d_hi
assert p * q42 - p42 * q == 1
print("\nconvergents: p42/q42 = %d/%d < delta < p/q, det = 1"
      % (p42, q42))
# (a) A/K > p/q excluded, with upper93 and in fact for all K >= q
above_lo = gap_lo + 1 / (upper93 * q)
print("fraction > p/q (K<upper93): gap > %.6e = %.4f * E_count(q)"
      % (float(above_lo), float(above_lo / E_count)))
assert above_lo > E_count
# all-K version: need K*gap_lo + 1/q > S_bound(q)/(3 ln2_lo) for K>=q
assert q * gap_lo + Fraction(1, q) > S_bound / (3 * ln2_lo)
print("fraction > p/q excluded for ALL K >= q (no upper bound needed):")
print("  q*gap_lo + 1/q = %.6e > S_bound(q)/(3 ln2_lo) = %.6e"
      % (float(q * gap_lo + Fraction(1, q)),
         float(S_bound / (3 * ln2_lo))))
# (b) A/K = p/q, K = t*q: t >= 3 excluded without upper bound
_, _, _, S_3q, _ = counting(M, 3 * q, X0)
S_forced_lo_3 = 3 * (3 * q) * ln2_lo * gap_lo   # S > 3K ln2 * gap
print("K=3q: forced S*X0 > %.6f but counting S_bound*X0 = %.3e"
      % (float(S_forced_lo_3 * X0), float(S_3q * X0)))
assert S_forced_lo_3 > S_3q
# (c) between convergents: enumerate (u,v) under upper93, all < delta
cands = [(u, v) for v in range(1, 5) for u in range(1, 6)
         if v * q + u * q42 < upper93]
print("between-case (u,v) with K<upper93:", cands)
assert sorted(cands) == [(1, 1), (1, 2), (2, 1)]
for u, v in cands:
    frac = Fraction(v * p + u * p42, v * q + u * q42)
    print("  (u,v)=(%d,%d) K=%d fraction-delta < %.3e (below delta)"
          % (u, v, v * q + u * q42, float(frac - d_lo)))
    assert frac < d_lo
# threshold explanation: A/K > delta forces v/u > T
T_thr = (d_lo * q42 - p42) / (p - d_lo * q)
print("threshold T = (d_lo*q42-p42)/(p-d_lo*q) = %.6f; v/u > T needed"
      % float(T_thr))
assert 37 < T_thr < 38
print("=> m_loc=93 forces K in {q, 2q} (modulo cited X0 + SdW upper")
print("   formula at m=93; only the between-case uses the upper bound)")

# --------------------------------------- 5. forced S at K = q and K = 2q
for t in (1, 2):
    Kt = t * q
    S_lo = 3 * Kt * ln2_lo * gap_lo
    S_hi = 3 * Kt * ln2_hi * gap_hi / (1 - Fraction(1, 6 * X0))
    _, terms_t, rows_t, S_b_t, _ = counting(M, Kt, X0)
    rest_t = sum(terms_t[1:])
    print("\nK=%d*q: forced S*X0 in (%.14f, %.14f); counting "
          "S_bound*X0=%.6f" % (t, float(S_lo * X0), float(S_hi * X0),
                               float(S_b_t * X0)))
    print("  x_(1)>=%.4f x_(2)>=%.4f x_(3)>=%.4f; rest(r>=2)*X0<=%.3e"
          % (float(rows_t[0][1]), float(rows_t[1][1]),
             float(rows_t[2][1]), float(rest_t * X0)))
    print("  every n_i > %.6f X0 (1/n_i <= T_i <= S)"
          % float(1 / (S_hi * X0)))
    assert S_lo < S_hi < S_b_t       # consistent, no contradiction
    if t == 2:
        T1_lo = S_lo - rest_t
        print("  T(n_(1))*X0 in [%.12f, %.12f]; X0 < n_(1) < %.6f X0"
              % (float(T1_lo * X0), float(S_hi * X0),
                 float(3 / (T1_lo * X0))))
        assert rest_t * X0 < Fraction(1, 10 ** 6)

# --------------------------------------- 6. verification sensitivity
Sneed_lo = gap_lo * 3 * q * ln2_lo
Xthr = 6 / (Sneed_lo - rest3)       # two cap terms 3/X0' each
print("\nverification threshold X0'/2^71 = %.6f (2^%.4f total)"
      % (float(Xthr / X0), 71 + float(mp.log(Xthr / X0) / mp.log(2))))
assert 13 * X0 < Xthr < 14 * X0 and Xthr < 2 ** 75 - 1
for f in (8, 13, 14):
    _, _, _, _, Ef = counting(M, q, f * X0)
    print("X0'=%d*2^71: E_count/gap = %.6f, Farey -> %d"
          % (f, float(Ef / gap_lo), certify_denominator(Ef)[1]))
    if f < 14:
        assert Ef > gap_hi
    else:
        assert Ef < gap_lo
        assert certify_denominator(Ef)[1] > upper93

# --------------------------------------- 7. sign controls (3n-1 / negative)
# 3n-1 cycle {5,7}: 5->14->7->20->10->5 (odd elements 5,7);
# negative 3n+1 cycle {-5,-7}: -5->-7->-10->-5.  Both give
# (K,A) = (2,3), A/K = 3/2 < delta: identity sign flips,
# prod(3-1/x) = 2^A, so (*) 0 < A/K-delta fails and the chain
# interval (delta, delta+E) correctly contains no such fraction.
assert Fraction(3, 2) < d_lo
assert (3 - Fraction(1, 5)) * (3 - Fraction(1, 7)) == 8
# trivial cycle x=1: K=1, A=2, A/K=2 > delta, S=1; consistent
# with (*) but n=1 is not > X0, so the opening step must not apply.
assert Fraction(2, 1) - d_hi < Fraction(1, 3) / ln2_lo
print("\ncontrols: 3n-1 {5,7} and negative {-5,-7} give A/K=3/2<delta")
print("  (sign flips, chain interval empty for them); trivial cycle")
print("  satisfies (*) but violates n>X0, opening inapplicable.")

print("\nALL EXACT CHECKS PASSED")
print("m_loc=93 NOT excluded by extra5/extra6+Farey; it forces")
print("K in {q, 2q}, q=%d, modulo cited X0=2^71 and the SdW upper" % q)
print("formula at m=93.  Gap: factor %.4f in E_count (two small"
      % float(E_count / gap_lo))
print("blocks), or verification X0' > %.4f*2^71, or new dynamical"
      % float(Xthr / X0))
print("input killing K=q (two small minima) and K=2q (one small).")
