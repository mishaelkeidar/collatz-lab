"""Independent audit checks for trackA_twindow93_2026-12-30_extra_eve.py.

Written 2026-12-30 20:00 session, Track A.  This script does NOT import
the audited script.  It re-derives the windows with independent code,
checks the glo off-by-one, quantifies margins by independent enumeration
(t=2), tests weakening of constants, and checks sign/trivial controls.
Exact Fraction arithmetic for load-bearing inequalities; floats only for
margin reporting.  No proof claim, no novelty claim.
"""
import math
from fractions import Fraction
from math import gcd

# --- independent ln enclosures (atanh series, different truncation) ---
def ln_enc(y, N):
    s = sum(Fraction(2) * y ** (2 * k + 1) / (2 * k + 1) for k in range(N))
    tail = (2 * y ** (2 * N + 1) / (2 * N + 1)) / (1 - y * y)
    return s, s + tail

ln2_lo, ln2_hi = ln_enc(Fraction(1, 3), 80)
ln3_lo, ln3_hi = ln_enc(Fraction(1, 2), 120)
d_lo, d_hi = ln3_lo / ln2_hi, ln3_hi / ln2_lo
X0 = 2 ** 71
q = 205632218873398596256
p = 325919355854421968365
q42 = 127940101513462006853
p42 = 202780263237295321099
assert gcd(p, q) == 1
assert p * q42 - p42 * q == 1          # consecutive convergents, det 1
assert Fraction(p42, q42) < d_lo < d_hi < Fraction(p, q)
gap_lo, gap_hi = Fraction(p, q) - d_hi, Fraction(p, q) - d_lo
print(f"delta in ({float(d_lo):.15f},{float(d_hi):.15f}) "
      f"gap=({float(gap_lo):.6e},{float(gap_hi):.6e})")

def windows(t, D=Fraction(317, 200), X=X0, m=93):
    assert d_hi < D
    def G(r):
        return (D ** (m - r + 1) - 1) / (D - 1) + (r - 1)
    def Thr(r):
        return Fraction(t * q) / G(r)
    S_lo = 3 * t * q * ln2_lo * gap_lo
    S_hi = 3 * t * q * ln2_hi * gap_hi / (1 - Fraction(1, 6 * X))
    # rest bounds: T_(r) < 3/n_(r), n_(r) >= max(X+1, 2^floor(Thr(r)))
    def rest(r0):
        tot = Fraction(0)
        for r in range(r0, m + 1):
            if r < 13 and float(Thr(r)) < 400:
                t10 = math.floor(float(Thr(r)) * 10)
                while not (Fraction(t10, 10) < Thr(r)):
                    t10 -= 1
                while not (Thr(r) < Fraction(t10 + 1, 10)):
                    t10 += 1
                lo_, hi_ = 1 << (t10 // 10), 1 << (t10 // 10 + 2)
                while lo_ + 1 < hi_:
                    mid = (lo_ + hi_) // 2
                    if mid ** 10 <= 2 ** t10:
                        lo_ = mid
                    else:
                        hi_ = mid
                tot += Fraction(3, max(X + 1, lo_))
            else:
                e = min(math.floor(float(Thr(r))) if float(Thr(r)) < 400 else 400, 400)
                assert Fraction(e) < Thr(r) or e == 400
                tot += Fraction(3, max(X + 1, 1 << e))
        return tot
    rest2, rest3 = rest(2), rest(3)
    pair_lo, pair_hi = S_lo - rest3, S_hi
    RATIO = 3 * Fraction(X + 2, X + 1)
    T1_lo = max(pair_lo / (1 + RATIO), S_lo - rest2)
    T1_hi = S_hi
    glo_script = max(Fraction(X + 1), 1 / S_hi)       # as in audited script
    glo_corr = max(Fraction(X + 1), 1 / S_hi - 1)     # n1 > 1/S_hi - 1
    ghi = 3 / T1_lo
    return dict(Thr=Thr, S_lo=S_lo, S_hi=S_hi, rest2=rest2, rest3=rest3,
                pair_lo=pair_lo, pair_hi=pair_hi, T1_lo=T1_lo, T1_hi=T1_hi,
                glo_script=glo_script, glo_corr=glo_corr, ghi=ghi)

for t in (1, 2):
    w = windows(t)
    print(f"t={t}: S*X0=({float(w['S_lo']*X0):.12f},{float(w['S_hi']*X0):.12f})"
          f" pair*X0=[{float(w['pair_lo']*X0):.9f},{float(w['pair_hi']*X0):.9f}]"
          f" T1*X0=[{float(w['T1_lo']*X0):.9f},{float(w['T1_hi']*X0):.9f}]"
          f" rest2*X0={float(w['rest2']*X0):.6g} rest3*X0={float(w['rest3']*X0):.6g}")
    print(f"     Thr2={float(w['Thr'](2)):.6f} Thr3={float(w['Thr'](3)):.6f}"
          f" Thr4={float(w['Thr'](4)):.6f}"
          f" glo_script/X0={float(w['glo_script']/X0):.9f}"
          f" glo_corr/X0={float(w['glo_corr']/X0):.9f}"
          f" ghi/X0={float(w['ghi']/X0):.9f}"
          f" glo_script-glo_corr={float(w['glo_script']-w['glo_corr']):.3f}")
    # saturation margins (exact): D^j * xmax < Thr(j+2)
    xmax = 73 if t == 2 else 76
    assert w['ghi'] + 1 < 2 ** xmax
    for j in range(0, 6):
        print(f"     sat j={j}: D^{j}*{xmax}={float(Fraction(317,200)**j*xmax):.4f}"
              f" Thr{j+2}={float(w['Thr'](j+2)):.4f}"
              f" margin={float(w['Thr'](j+2)-Fraction(317,200)**j*xmax):.4f}"
              f" exact_ok={Fraction(317,200)**j*xmax < w['Thr'](j+2)}")

# --- glo off-by-one: is there an integer in [glo_corr, glo_script)? ---
w1 = windows(1)
lo_i = math.ceil(w1['glo_corr']); hi_i = math.ceil(w1['glo_script']) - 1
print(f"t=1 integers possibly excluded by glo_script: [{lo_i},{hi_i}] "
      f"count={max(0, hi_i-lo_i+1)} (relative width 1/X0={1/X0:.3e})")

# --- SdW extrapolation margin: between-convergents needs K < 38q+q42 ---
need = 38 * q + q42
print(f"between-case min K (u=1,v=38): {need} = {float(Fraction(need,q)):.6f} q; "
      f"upper93~2.6727q; margin factor vs upper93 = "
      f"{float(Fraction(need,q))/2.672698:.3f}")
# v>=38 from v/u > T: recompute T exactly as bracket
Tval = (d_lo * q42 - p42) / (p - d_lo * q)
print(f"v/u > T = {float(Tval):.6f} (exact bracket via d_lo)")

# --- D sensitivity: smaller D (still > delta) and larger D ---
for D in (Fraction(1584963, 10**6), Fraction(317, 200), Fraction(159, 100),
          Fraction(160, 100)):
    ok = d_hi < D
    if ok:
        w = windows(2, D=D)
        print(f"D={float(D):.6f} >delta:{ok} Thr2={float(w['Thr'](2)):.4f} "
              f"Thr3={float(w['Thr'](3)):.4f} rest2*X0={float(w['rest2']*X0):.3g} "
              f"T1_lo*X0={float(w['T1_lo']*X0):.9f}")
    else:
        print(f"D={float(D):.6f} >delta:{ok} (not certified)")

# --- X0 sensitivity for t=2 window (analytic part only) ---
for e in (71, 70, 69, 65):
    w = windows(2, X=2 ** e)
    print(f"X0=2^{e}: rest2*2^71={float(w['rest2']*X0):.6g} "
          f"T1_lo*2^71={float(w['T1_lo']*X0):.9f} ghi/2^71={float(w['ghi']/X0):.6f} "
          f"glo/2^71={float(w['glo_corr']/X0):.6f}")

# --- independent enumeration t=2 with margins + window weakening ---
def v2(n):
    return (n & -n).bit_length() - 1

def next_block(n):
    k = v2(n + 1); a = (n + 1) >> k
    ell = v2(a * 3 ** k - 1)
    return (a * 3 ** k - 1) >> ell, k, ell

def T_exact(n):
    k = v2(n + 1)
    return sum(Fraction(1 << s, 3 ** s * (n + 1) - (1 << s)) for s in range(k))

w2 = windows(2)
Thr2f, Thr3f = float(w2['Thr'](2)), float(w2['Thr'](3))

def enumerate_t2(T1_lo, T1_hi, glo, ghi, label):
    # k0 lower bound: x_b1 < 1 + log2(ghi+1) + k0*(delta-1), delta-1<117/200
    xmax = math.log2(float(ghi) + 1)
    kmin = 0
    while 1 + xmax + Fraction(117, 200) * kmin < w2['Thr'](2):
        kmin += 1
    kmin -= 1  # include borderline k0 for margin reporting
    cands = 0; best = None; surv = 0
    for k0 in range(kmin, 85):
        f = 3 * (1 - Fraction(2, 3) ** k0)
        lo_k = max(glo, f / T1_hi - 1); hi_k = min(ghi, f / T1_lo)
        a_lo = math.ceil((lo_k + 1) / (1 << k0))
        a_hi = math.floor((hi_k + 1) / (1 << k0))
        if a_lo % 2 == 0:
            a_lo += 1
        for a in range(a_lo, a_hi + 1, 2):
            n0 = a * (1 << k0) - 1
            if f / n0 < T1_lo or f / (n0 + 1) > T1_hi:
                continue
            if not (f / (n0 + 1) >= T1_lo and f / n0 <= T1_hi):
                Tv = T_exact(n0)
                if not (T1_lo <= Tv <= T1_hi):
                    continue
            cands += 1
            b1, _, _ = next_block(n0)
            b2, _, _ = next_block(b1)
            x1, x2 = math.log2(b1 + 1), math.log2(b2 + 1)
            score = min(x1 - Thr2f, x2 - Thr3f)   # >=0 would survive
            if best is None or score > best[0]:
                best = (score, n0, k0, x1, x2)
            if score >= 0:
                surv += 1
    print(f"enum {label}: kmin={kmin} cands_in_Twindow={cands} survivors={surv} "
          f"best_score={best[0]:.4f} at k0={best[2]} x_b1={best[3]:.4f} "
          f"(Thr2={Thr2f:.4f}) x_b2={best[4]:.4f} (Thr3={Thr3f:.4f})")
    return best

enumerate_t2(w2['T1_lo'], w2['T1_hi'], w2['glo_corr'], w2['ghi'], "exact window")
for eps in (Fraction(1, 10**7), Fraction(1, 10**6)):
    enumerate_t2(w2['T1_lo'] * (1 - eps), w2['T1_hi'] * (1 + eps),
                 Fraction(X0 + 1), 3 / (w2['T1_lo'] * (1 - eps)),
                 f"T-window widened rel {float(eps):.0e}")

# --- controls: trivial, 3n-1, negative ---
# trivial cycle {1}: K=1, A=2, n=1 not > X0, m_loc=1
n = 1; k = v2(n + 1); a = (n + 1) >> k; ell = v2(a * 3 ** k - 1)
print(f"trivial: n=1 k={k} a={a} ell={ell} next={(a*3**k-1)>>ell} "
      f"T(1)={T_exact(1)} K=1 A/K=2>delta, fails n>X0 and m=93,K in q,2q")
assert Fraction(3, 2) < d_lo
for name, cyc in (("3n-1 {5,7}", (5, 7)), ("3n+1 {-5,-7}", (-5, -7))):
    print(f"control {name}: (K,A)=(2,3) A/K=1.5<delta={float(d_lo):.6f}, "
          f"min={min(cyc)}<=X0, S-identity sign flips; windows inapplicable")

# --- t=1 conditional ratio window (added in later version of script) ---
def f_k(k):
    return 3 * (1 - Fraction(2, 3) ** k)

worst = Fraction(0)
for k0 in range(1, 200):
    f = f_k(k0)
    ratio = 3 * Fraction(X0 + 2, X0 + 1) / f
    Tlo = max(w1['T1_lo'], w1['pair_lo'] / (1 + ratio))
    worst = max(worst, f / Tlo)
print(f"t=1 conditional: max_k0 f/Tlo(k0) / X0 = {float(worst/X0):.6f} "
      f"(<12.3: {worst < Fraction(123,10)*X0}); "
      f"x_b0<log2(12.3*X0+1)={math.log2(12.3*X0+1):.4f} "
      f"D*x_b0<{float(Fraction(317,200))*math.log2(12.3*X0+1):.4f} "
      f"Thr4(1)={float(w1['Thr'](4)):.4f}")

# replicate audited random member search (seed 93) to check Tv=None bug
# and whether found members satisfy the conditional window
import random
def below_thr1(n, r):
    # exact via Thr bracket tenth: use float-free comparison with Thr(r)
    # x<Thr iff n+1 < 2^Thr; certify via tenth bracket like audited code
    thr = w1['Thr'](r)
    t10 = math.floor(float(thr) * 10)
    while not (Fraction(t10, 10) < thr):
        t10 -= 1
    while not (thr < Fraction(t10 + 1, 10)):
        t10 += 1
    if (n + 1) ** 10 <= 2 ** t10:
        return True
    if (n + 1) ** 10 >= 2 ** (t10 + 1):
        return False
    return None

def member_ok(n0, J=5):
    if not (w1['glo_script'] <= n0 < w1['ghi']):
        return False, None
    k0 = v2(n0 + 1); f = f_k(k0)
    if f / n0 < w1['T1_lo'] or f / (n0 + 1) > w1['T1_hi']:
        return False, None
    if f / (n0 + 1) >= w1['T1_lo'] and f / n0 <= w1['T1_hi']:
        Tv = None
    else:
        Tv = T_exact(n0)
        if not (w1['T1_lo'] <= Tv <= w1['T1_hi']):
            return False, None
    chain = [n0]; cur = n0
    for _ in range(J):
        cur, kk, ee = next_block(cur); chain.append(cur)
    for r in range(3, J + 4):
        flags = [below_thr1(n, r) for n in chain]
        if any(fl is None for fl in flags) or sum(flags) > r - 1:
            return False, None
    return True, (chain, Tv)

rng1 = random.Random(93); found = {}; trials = 0
while len(found) < 3 and trials < 20000:
    trials += 1
    k0 = rng1.randrange(4, 40)
    lo_a = max(1, int(w1['glo_script']) >> k0)
    hi_a = int(w1['ghi']) >> k0
    if hi_a <= lo_a:
        continue
    a = rng1.randrange(lo_a, hi_a) | 1
    n0 = a * (1 << k0) - 1
    ok, info = member_ok(n0)
    if ok and n0 not in found:
        found[n0] = info
print(f"replicated random search: trials={trials} found={len(found)}")
for n0, (chain, Tv) in found.items():
    k0 = v2(n0 + 1); f = f_k(k0)
    ratio = 3 * Fraction(X0 + 2, X0 + 1) / f
    Tlo_cond = max(w1['T1_lo'], w1['pair_lo'] / (1 + ratio))
    Tv_exact = T_exact(n0)
    print(f"  n0/X0={n0/X0:.4f} k0={k0} Tv_is_None={Tv is None} "
          f"T*X0={float(Tv_exact*X0):.6f} Tlo_cond*X0={float(Tlo_cond*X0):.6f} "
          f"cond_ok={Tv_exact >= Tlo_cond} n0<12.3X0={n0 < Fraction(123,10)*X0} "
          f"chain_x={[round(math.log2(n+1),2) for n in chain]}")
    # companion ordering check: need c in [n0, min(chain[1:])] to be n_(2)
    need_lo = w1['pair_lo'] - Tv_exact; need_hi = w1['pair_hi'] - Tv_exact
    print(f"    companion need T(c)*X0 in [{float(need_lo*X0):.6f},"
          f"{float(need_hi*X0):.6f}]; min successor x="
          f"{math.log2(min(chain[1:])+1):.2f}")

# glo parity using audited script's exact S_hi (ln truncations 60/90)
_ln2 = ln_enc(Fraction(1, 3), 60); _ln3 = ln_enc(Fraction(1, 2), 90)
_dlo, _dhi = _ln3[0] / _ln2[1], _ln3[1] / _ln2[0]
_Shi_aud = 3 * q * _ln2[1] * (Fraction(p, q) - _dlo) / (1 - Fraction(1, 6 * X0))
_glo_aud = 1 / _Shi_aud
_excl = math.ceil(_glo_aud - 1)
print(f"audited glo=1/S_hi: excluded integer in [glo-1,glo) is {_excl} "
      f"odd={_excl % 2 == 1} (n1 is odd, so off-by-one excludes no possible n1 "
      f"iff this is even)")

# explicit check of integers in [glo_corr, glo_script) for t=1
for n0 in range(lo_i, hi_i + 1):
    if n0 % 2 == 0:
        continue
    k0 = v2(n0 + 1); f = f_k(k0)
    ratio = 3 * Fraction(X0 + 2, X0 + 1) / f
    Tlo_cond = max(w1['T1_lo'], w1['pair_lo'] / (1 + ratio))
    Tv = T_exact(n0)
    chain = [n0]; cur = n0
    for _ in range(5):
        cur, kk, ee = next_block(cur); chain.append(cur)
    counts = {}
    for r in range(3, 9):
        flags = [below_thr1(n, r) for n in chain]
        counts[r] = (sum(1 for fl in flags if fl), r - 1,
                     any(fl is None for fl in flags))
    print(f"glo-gap integer n0={n0} odd k0={k0} T*X0={float(Tv*X0):.6f} "
          f"Tlo_cond*X0={float(Tlo_cond*X0):.6f} cond_ok={Tv>=Tlo_cond} "
          f"counting(below,allow,straddle)={counts} "
          f"chain_x={[round(math.log2(n+1),2) for n in chain]}")

print("AUDIT CHECKS DONE")
