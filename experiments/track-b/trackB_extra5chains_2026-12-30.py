"""Track B, extra session 30 Dec 2026: certificates for the 41 extra5
chains (m_loc = 50..90) in the exact form consumed by the Lean file
collatz-lean/CollatzLean/Extra5ChainsB.lean.

The Lean level step is `bootstrap_level` (MlocChain.lean), which is
slightly cruder than extra5 Part II (experiments/track-a/trackA_2026-12-29_extra5.py):
negligible blocks contribute 3/2^(E0-1) with
E0+1 <= (200/317)^(h-1) * (Klo/m), the segment term is
((97*(m-h)+73)/54)/2^71 even when m=h, and the error divisor uses
ln 2 >= 69/100.  This script regenerates every chain against THAT
bound, in exact rational arithmetic (fractions.Fraction / integers).

mpmath is used ONLY to guess the Farey candidate r/s (as in extra5);
every load-bearing inequality is then asserted exactly, including
the precise natural-number inequalities that the Lean Bool checker
`Extra5B.LevelCert.check` / `Extra5B.upperCheck` will decide:

  level check (m, Klo, h, E0, pL, qL, r, s, pR, qR):
    1 <= h <= m, 1 <= E0, 0 < Klo, Klo < s, qL <= pL,
    (E0+1)*m*317^(h-1) <= 200^(h-1)*Klo,
    r*qL = pL*s + 1, pR*s = r*qR + 1, gcd(r,s) = 1,
    (pL-qL)*L2HI < L32LO*qL                      [pL/qL < log2 3]
    ErrNum*Dden < Dnum*ErrDen                     [log2 3 + Err < pR/qR]
  where L2HI/L32LO etc. are the 10^-46 rational enclosures of
  ln 2 / ln(3/2) proved in MlocChain.lean, Err =
  (((97*(m-h)+73)/54)/2^71 + 3/2^(E0-1)) / (3*Klo*69/100),
  Err = ErrNum/ErrDen and Dnum/Dden = (pR/qR - 1) - L32HI/L2LO
  (as an unreduced, possibly truncated-at-0 numerator; the strict
  inequality then also forces Dnum > 0).

  upper check (m, s): 14784*m*P^m <= 10000*s*Q^m with
  P/Q = 1584962500721156182/10^18 > log2 3 (asserted exactly
  against the enclosures), i.e. (14784/10000)*m*(log2 3)^m <= s.

Cited inputs are NOT proved here: opening K >= 7*10^11, the
Simons-de Weger upper-bound formula, the 2^71 verification /
hmin/hpred, and (in Lean) Hercher's segment bound via Bridge.
Output: a summary table, plus Lean certificate lists written to
/tmp/extra5b_certs.lean.txt for pasting into Extra5ChainsB.lean.
No Collatz-proof or novelty claim.
"""
from fractions import Fraction
from math import floor, gcd

# ---- exact ln enclosures (atanh series, as in extra5) ----
def ln_interval(y: Fraction, N: int):
    partial = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1)
                  for k in range(N))
    tail_upper = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return partial, partial + tail_upper

ln2_lo, ln2_hi = ln_interval(Fraction(1, 3), 60)
ln3_lo, ln3_hi = ln_interval(Fraction(1, 2), 90)
d_lo, d_hi = ln3_lo / ln2_hi, ln3_hi / ln2_lo   # log2 3 enclosure
assert Fraction(79, 50) < d_lo < d_hi < Fraction(317, 200)

# ---- Lean 10^-46 enclosures (MlocChain.lean) ----
L2LO = 6931471805599453094172321214581765680755001341
L2HI = 6931471805599453094172321214581765680755001346
L32LO = 4054651081081643819780131154643491365719904233
L32HI = 4054651081081643819780131154643491365719904236
# script enclosure sits inside the Lean one (sanity, exact)
assert Fraction(L32LO, L2HI) < d_lo - 1 < d_hi - 1 < Fraction(L32HI, L2LO)
assert Fraction(L2LO, 10**46) < ln2_lo < ln2_hi < Fraction(L2HI, 10**46)

# ---- rational upper bound for delta = log2 3 ----
P, Q = 1584962500721156182, 10**18
assert d_hi < Fraction(P, Q)
# exact form of the Lean proof (delta_add_lt_of_rat, E = 0):
assert Fraction(L32HI, 10**46) < (Fraction(P, Q) - 1) * Fraction(L2LO, 10**46)

K_OPEN = 700_000_000_000

def upper_check(m: int, s: int) -> bool:
    return 14784 * m * P**m <= 10000 * s * Q**m

# m_loc <= 49: opening alone beats the upper bound (exact check at 49;
# monotonicity in m is proved in Lean).
assert upper_check(49, K_OPEN)

# ---- Farey candidate (mpmath guess only, exact certification) ----
from mpmath import mp, mpf, log as mplog, floor as mpfloor
mp.dps = 80
_delta_num = mplog(3) / mplog(2)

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

def certify(m, Klo, h, E0, Err: Fraction):
    """Return level tuple; assert every Lean-checker inequality exactly."""
    err = mpf(Err.numerator) / mpf(Err.denominator)
    A, B = _cf(_delta_num), _cf(_delta_num + err)
    k = 0
    while A[k] == B[k]:
        k += 1
    r, s = _conv(A[:k] + [min(A[k], B[k]) + 1])   # numeric guess only
    inv = pow(r, -1, s)
    qL = inv % s or s;  pL = (r * qL - 1) // s
    qR = (-inv) % s or s; pR = (r * qR + 1) // s
    # exact Farey / delta assertions (script enclosure)
    assert gcd(r, s) == 1 and s > 1
    assert r * qL - pL * s == 1 and pR * s - r * qR == 1
    assert Fraction(pL, qL) < d_lo
    assert Fraction(pR, qR) > d_hi + Err
    # exact Lean checker inequalities
    assert 1 <= h <= m and 1 <= E0 and 0 < Klo and qL <= pL
    assert (E0 + 1) * m * 317 ** (h - 1) <= 200 ** (h - 1) * Klo
    assert (pL - qL) * L2HI < L32LO * qL
    C = 97 * (m - h) + 73
    err_num = 100 * (C * 2 ** (E0 - 1) + 162 * 2 ** 71)
    err_den = 207 * Klo * 54 * 2 ** 71 * 2 ** (E0 - 1)
    assert Fraction(err_num, err_den) == Err
    d_num = (pR - qR) * L2LO - L32HI * qR
    d_den = qR * L2LO
    assert d_num > 0
    assert err_num * d_den < d_num * err_den
    return (h, E0, pL, qL, r, s, pR, qR)

def lean_Err(m, Klo, h, E0) -> Fraction:
    Sbound = Fraction(97 * (m - h) + 73, 54) / 2**71 \
        + Fraction(3, 2 ** (E0 - 1))
    return Sbound / (3 * Klo * Fraction(69, 100))

def chain(m: int):
    Klo = K_OPEN
    levels = []
    while True:
        best = None
        for h in range(1, m + 1):
            # max E0 with E0+1 <= (200/317)^(h-1) * Klo/m
            cap = Fraction(200, 317) ** (h - 1) * Fraction(Klo, m)
            # Cap E0 at 160: a smaller E0 still satisfies the
            # exponent bound, and 3/2^159 < 10^-47 is far below
            # the segment term; uncapped E0 ~ Klo/m would make
            # 2^(E0-1) astronomically large at small h.
            E0 = min(floor(cap) - 1, 160)
            if E0 < 1:
                continue
            Err = lean_Err(m, Klo, h, E0)
            if best is None or Err < best[0]:
                best = (Err, h, E0)
        assert best is not None, (m, Klo)
        Err, h, E0 = best
        lev = certify(m, Klo, h, E0, Err)
        s = lev[5]
        assert s > Klo, ("stall", m, Klo, s, h, E0)
        levels.append(lev)
        Klo = s
        if upper_check(m, Klo):
            return levels, Klo

all_chains = {}
total_levels = 0
for m in range(50, 91):
    levels, final = chain(m)
    all_chains[m] = levels
    total_levels += len(levels)
    # margin over the cited upper bound, exact Fraction -> float for display
    upper = Fraction(14784, 10000) * m * d_hi ** m
    print(f"m={m:2d} levels={len(levels)} final s={final} "
          f"s/upper={float(Fraction(final,1)/upper):.4f} "
          f"hs={[lev[0] for lev in levels]}")
print(f"\n41 chains, {total_levels} levels total, all exact checks passed.")
print("m<=49 opening-vs-upper exact check passed (upper_check 49).")

# ---- emit Lean certificate lists ----
with open("/tmp/extra5b_certs.lean.txt", "w") as f:
    for m in range(50, 91):
        f.write(f"def certs{m} : List LevelCert :=\n  [")
        rows = []
        for (h, E0, pL, qL, r, s, pR, qR) in all_chains[m]:
            rows.append(f"⟨{h}, {E0}, {pL}, {qL}, {r}, {s}, {pR}, {qR}⟩")
        f.write(",\n   ".join(rows))
        f.write("]\n\n")
print("Lean lists written to /tmp/extra5b_certs.lean.txt")
