#!/usr/bin/env python3
"""Synthesis track C checks, 2026-12-30.

Cheap computational checks for hidden-connection candidates:
1. Constants/clocks: I(alpha), delta*, per-step rate, per-bit uncovered
   rate r = 2^(delta*-1), stage rate rho; coincidence rejection values.
2. Exact uncovered-residue proportions u_k for k<=18 (symbolic affine
   descent criterion) vs Theta(k^-3/2 r^k) scaling.
3. Merging predecessor (Lemma 9 form): for odd x<200000 with block
   parameters k=v2(x+1)>=2, ell>=2: q=(x-1)/2 odd, q<x, accelerated
   orbits merge synchronously after k steps; q's terminating exponent
   is exactly 2. ell=1 iff a mod 4 is determined by k parity
   (x+1=2^k a). Ratio bound n_next/n > 9/8 when ell=1, k>=2, hence
   (9/8)^6 > 2 (first-six-blocks forcing arithmetic).
4. 3n-1 control: same q=(x-1)/2 does NOT merge in general; minimal
   positive cycle element 5 violates the ell/growth conclusions.
5. Threshold arithmetic: Simons-de Weger upper vs opening at m=49,50;
   Farey K bound vs sqrt(2^71) ratio (coincidence check vs 1.4784);
   segment-bound vs trivial-bound crossover min/X0 = 162/97.
6. Constructed long growth segment (1,1,2)^12 above 2^71: block minima,
   ell pattern, segment sum vs trivial bound (finite segment only;
   NOT an escaping orbit).
All checks are finite/numeric; nothing here proves the conjecture.
"""
import math
from fractions import Fraction

def v2(n):
    c = 0
    while n % 2 == 0:
        n //= 2; c += 1
    return c

def accel(x, sign=+1):
    y = 3 * x + sign
    e = v2(y)
    return y >> e, e

print("=== 1. Constants and clocks ===")
alpha = math.log2(3)
# tilted geometric q(a)=(1-r)r^(a-1), mean alpha
r_q = 1 - 1 / alpha
Hq = (-(1 - r_q) * math.log2(1 - r_q) - r_q * math.log2(r_q)) / (1 - r_q)
I = alpha - Hq                      # bits per accelerated step
delta_star = Hq / alpha
s_step = 2 ** (-I)                  # survival rate per accelerated step
r_bit = 2 ** (-I / alpha)           # per division-budget bit
print(f"alpha={alpha:.10f} H(q_alpha)={Hq:.10f} I={I:.10f} bits/step")
print(f"delta*={delta_star:.10f}  s_step=2^-I={s_step:.10f}")
print(f"r_bit=2^(-I/alpha)={r_bit:.10f}  2^(delta*-1)={2**(delta_star-1):.10f}")
assert abs(r_bit - 2 ** (delta_star - 1)) < 1e-15
assert abs(r_bit - 0.965907) < 1e-6
# stage rate rho = min_kappa f(kappa)
def f_stage(k):
    return (1 / (2 ** (k + 1) - 1)) * (1.5 ** k) / (2 - 1.5 ** k)
lo, hi = 0.0, 1.0
for _ in range(200):
    m1 = lo + (hi - lo) / 3; m2 = hi - (hi - lo) / 3
    if f_stage(m1) < f_stage(m2): hi = m2
    else: lo = m1
k0 = (lo + hi) / 2; rho = f_stage(k0)
print(f"kappa0={k0:.10f} rho_stage={rho:.10f} -ln rho={-math.log(rho):.10f}")
print(f"rho^(1/2)={rho**0.5:.10f} (mean 2 accel steps/stage, original measure)"
      f" != s_step={s_step:.10f}")
# coincidence candidates
print(f"CEGIS s*(K=10,no properness)=0.863061 vs rho={rho:.6f}: "
      f"diff={abs(0.863061-rho):.6f}; s* grows 0.8393(K=2)->3.0762(K=10), "
      f"so crossing rho is scale artefact, not identity")
print(f"delta*-s_step={delta_star-s_step:.6f} (close, distinct formulas)")
print(f"carry-prefix rate log2(phi)={math.log2((1+math.sqrt(5))/2):.6f} bits "
      f"vs H(q_alpha)={Hq:.6f}: no match")

print("\n=== 2. Uncovered residues u_k (exact, symbolic descent) ===")
def uncovered(k):
    """Residues mod 2^k not proved to descend by affine tracking while
    total divisions d<k: covered iff at some point 3^a < 2^d."""
    cnt = 0
    for res in range(1 << k):
        n_a, n_b, d = 0, res, 0   # value = (3^n_a * res + b)/2^d symbolic:
        # track parity sequence of the residue itself
        x, a_pow, d_pow = res, 1, 1
        covered = False
        while d_pow.bit_length() - 1 < k:
            if x % 2 == 0:
                x //= 2; d_pow *= 2
            else:
                x = 3 * x + 1; a_pow *= 3
                # now even; loop will divide
                if a_pow < d_pow:
                    covered = True; break
            if a_pow < d_pow:
                covered = True; break
        if not covered:
            cnt += 1
    return cnt

prev = None
for k in range(4, 19, 2):
    c = uncovered(k); u = c / (1 << k)
    scaled = u / (k ** -1.5 * r_bit ** k)
    ratio = (u / prev) ** 0.5 if prev else float('nan')
    print(f"k={k:2d} uncovered={c:7d} u_k={u:.6f} "
          f"u_k/(k^-1.5 r^k)={scaled:.3f} sqrt(u_k/u_k-2)={ratio:.4f} (r={r_bit:.4f})")
    prev = u

print("\n=== 3. Merging predecessor / ell=1 characterisation ===")
checked = merged = 0
for x in range(3, 200000, 2):
    k = v2(x + 1)
    if k < 2:
        continue
    a_odd = (x + 1) >> k
    # block: run of k-1 ones, terminating exponent ell+1
    y, exps = x, []
    for _ in range(k):
        y, e = accel(y); exps.append(e)
    assert exps[:-1] == [1] * (k - 1)
    ell = exps[-1] - 1
    # ell=1 iff a*3^k = 3 mod 4 iff a mod4 determined by k parity
    ell1_pred = (a_odd % 4 == (1 if k % 2 == 1 else 3))
    assert (ell == 1) == ell1_pred, (x, k, a_odd, ell)
    if ell >= 2:
        q = (x - 1) // 2
        assert q % 2 == 1 and 0 < q < x
        # synchronous merge after k accelerated steps
        yq, yx = q, x
        q_exps = []
        for _ in range(k):
            yq, e = accel(yq); q_exps.append(e)
            yx, _ = accel(yx)
        assert yq == yx, (x, q)
        # q's own block: k_q=k-1, run of k-2 ones then terminating exponent 2
        assert q_exps[:k - 2] == [1] * (k - 2) and q_exps[k - 2] == 2, (x, q, q_exps)
        merged += 1
    checked += 1
print(f"odd x<200000 with k>=2: {checked}; ell>=2 merging cases verified: {merged}")
# ratio bound when ell=1: n_next=(3^k a-1)/2, n=2^k a-1, k>=2 => ratio>9/8
worst = min(Fraction(3**k * a - 1, 2 * (2**k * a - 1))
            for k in range(2, 30) for a in range(1, 2000, 2))
print(f"min ratio n_next/n over k=2..29, odd a<2000 (ell=1 formula): "
      f"{float(worst):.6f} > 9/8={9/8}")
assert worst > Fraction(9, 8)
print(f"(9/8)^5={float(Fraction(9,8)**5):.6f} <2, (9/8)^6={float(Fraction(9,8)**6):.6f} >2"
      f"  => at most 6 consecutive blocks below 2x0+1 (ell_i=1 forced there)")

print("\n=== 4. 3n-1 control ===")
# minimal positive cycle {5,7}: exponents 1,2 ; q=(5-1)/2=2 even, no merge claim
y, e1 = accel(5, sign=-1); y2, e2 = accel(y, sign=-1)
print(f"3n-1 cycle 5->{y} (e={e1}) ->{y2} (e={e2}); q=(5-1)/2=2 even: "
      f"merging-predecessor argument does not apply")
fails = 0; total = 0
for x in range(3, 20000, 2):
    k = v2(x + 1)
    if k < 2:
        continue
    q = (x - 1) // 2
    if q % 2 == 0:
        continue
    total += 1
    yq, yx = q, x
    try:
        for _ in range(k):
            yq, _ = accel(yq, sign=-1); yx, _ = accel(yx, sign=-1)
    except Exception:
        fails += 1; continue
    if yq != yx:
        fails += 1
print(f"3n-1: synchronous merge after k steps fails for {fails}/{total} odd x<20000 (k>=2)")

print("\n=== 5. Threshold arithmetic ===")
for m in (49, 50, 91, 92, 93):
    upper = 1.4784 * m * alpha ** m
    print(f"m_loc={m}: SdW upper K<{upper:.6g} vs opening 7e11: "
          f"{'upper<opening (excluded by cited inputs alone)' if upper < 7e11 else 'upper>=opening'}")
Kfarey = 72057431991
print(f"Farey K>={Kfarey} ; sqrt(2^71)={2**35.5:.6g} ; ratio={Kfarey/2**35.5:.6f} "
      f"vs SdW constant 1.4784: diff={abs(Kfarey/2**35.5-1.4784):.6f} (not identity)")
print(f"segment vs trivial crossover: min/X0 = 162/97 = {162/97:.6f}; "
      f"above it 3/min beats (97/54)/X0 per block")

print("\n=== 6. Constructed growth segment (1,1,2)^12 above 2^71 ===")
# residue class for exponent word, lifted above 2^71 (finite segment only)
word = [1, 1, 2] * 12
A = sum(word)
# forward lifting: extend residue class one exponent at a time
r, mod, S = 1, 2, 0
for i, a_want in enumerate(word):
    found = []
    for t in range(2 ** a_want):
        cand = r + t * mod
        y, exps = cand, []
        for _ in range(i + 1):
            y, e = accel(y); exps.append(e)
        if exps == word[:i + 1]:
            found.append(cand)
    assert len(found) == 1
    r, S = found[0], S + a_want
    mod = 2 ** (S + 1); r %= mod
x = r + ((2 ** 71) // mod + 1) * mod
y, exps, vals = x, [], [x]
for _ in word:
    y, e = accel(y); exps.append(e); vals.append(y)
assert exps == word
print(f"x0={x} (>2^71), word ok, x_end/x0={vals[-1]/x:.1f}, A/m={A/len(word):.4f}")
# block minima: local minima where prev exponent>=2 and next exponent==1
mins = [vals[i] for i in range(1, len(vals) - 1)
        if exps[i - 1] >= 2 and exps[i] == 1]
print(f"internal block minima: {len(mins)}, all >2^71: {all(v > 2**71 for v in mins)}")
print("\nALL CHECKS PASSED")
