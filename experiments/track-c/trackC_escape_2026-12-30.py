#!/usr/bin/env python3
"""
Track C, 30 Dec 2026: averaged-cylinder test for the remaining sign regime
w >= 0, uS <= 0, u2 <= 0 in phi = alpha' log2 x + w C(x) + uS S3(x)
+ u2 N2(x) + f(mantissa), f bounded.  (Gap left by trackA_deepen_2026-12-30.)

PRE-REGISTERED CRITERIA (written before running this script):
- Family: exponent pattern a_1..a_K in {1,2}, A=sum a, cylinder
  x = r0 + 2^(A+1) y, y uniform in [0, 3^J), J=3K, so
  T^K x = rp + 2*3^K y exactly.  Defects of a pattern:
    dS = S3(rp mod 3^K) - K,  dN = N2(rp mod 3^K) - K/3,
    dC = C(r0) - A/2   (C_- for the 3n-1 control).
  Averaged coefficients (derived in the report) satisfy
    E dCyl C  = delta/2 - dC + O(1),   delta = K log2 3 - A,
    E dCyl S3 = delta*log_3(2) + dS + O(1),
    E dCyl N2 = delta*log_3(2)/3 + dN + O(1).
- SUPPORT (averaged blocks close the sign regime): a periodic pattern
  (period <= 12, searched exhaustively) with delta/K >= 0.1 and defect
  rates dS/K, dN/K, dC/K all <= -0.05, exact rational rates from the
  digit cycles of its rational fixed point, and exact cylinder
  coefficients eC := E dCyl C - delta/2 > 0,
  eS := E dCyl S3 - delta log_3 2 < 0, e2 < 0 at large repetitions.
- BREAK: every periodic pattern period<=12 has a defect rate >= 0 or
  delta/K < 0.1, or the O(1) cylinder offsets grow linearly in K
  (eC + dC, eS - dS, e2 - dN unbounded as repetitions grow).
- INCONCLUSIVE: best defect rates within +-0.01 of 0 (O(1) offsets
  could decide), or controls disagree with the complement prediction.
- CONTROLS: (i) 3n-1 with the same pattern (defects predicted to flip
  sign by digit complementation) and its own best periodic pattern;
  (ii) iid survival-conditional patterns a_i in {1,2}, P(a=2)=1/3
  (geometric exponents conditioned on a<=2): mean defects should be
  O(1), sd O(sqrt K) -- the good periodic pattern is atypical.
Exact arithmetic: pattern data, defect averages, digit cycles and
cylinder C-average are exact integers/Fractions.  Log comparisons are
float (margins >> 1e-9).  No claim of a Collatz proof or novelty.
"""
import math
import random
from fractions import Fraction


# ---------- pattern data ----------
def pattern_data(a, sign=+1):
    """Return K,A,c,rp0,rp,r0 for exponent pattern a (list of 1/2).

    T_sign^K x = (3^K x + sign*c)/2^A on the cylinder x = r0 mod 2^(A+1),
    rp = T^K r0, rp0 = rp mod 3^K.  r0 in [0,2^(A+1)) is chosen (t=0..3)
    so the exponents of r0 are exactly a; verified exactly.
    """
    K = len(a); A = sum(a)
    c = 0; Apref = 0
    for i, ai in enumerate(a, start=1):
        c += pow(3, K - i) * pow(2, Apref)
        Apref += ai
    mod = pow(3, K)
    rp0 = (sign * c * pow(pow(2, A), -1, mod)) % mod
    for t in range(4):
        rp = rp0 + t * mod
        num = pow(2, A) * rp - sign * c
        if num % mod:
            continue
        r0 = num // mod
        if r0 <= 0 or r0 % 2 == 0 or r0 >= pow(2, A + 1):
            continue
        x = r0; ok = True
        for ai in a:
            v = 3 * x + sign; e = 0
            while v % 2 == 0:
                v //= 2; e += 1
            if e != ai:
                ok = False; break
            x = v
        if ok and x == rp:
            return K, A, c, rp0, rp, r0
    raise ValueError((a, sign))


def s3_n2(n):
    s = 0; n2 = 0
    while n:
        d = n % 3; s += d; n2 += (d == 2); n //= 3
    return s, n2


def defects(a, sign=+1):
    K, A, c, rp0, rp, r0 = pattern_data(a, sign)
    S, N = s3_n2(rp0)
    if sign == +1:
        Cval = 2 * r0.bit_count() + 1 - (3 * r0 + 1).bit_count()
    else:
        Cval = 2 * r0.bit_count() - 1 - (3 * r0 - 1).bit_count()
    return dict(K=K, A=A, rp0=rp0, rp=rp, r0=r0,
                dS=S - K, dN=N - Fraction(K, 3), dC=Cval - Fraction(A, 2))


# ---------- exact averaged popcount over y in [0,N) ----------
def floor_sum(n, m, a, b):
    """sum_{0<=i<n} floor((a i + b)/m), exact (AtCoder recursion)."""
    ans = 0
    while True:
        if a >= m:
            ans += (n - 1) * n * (a // m) // 2; a %= m
        if b >= m:
            ans += n * (b // m); b %= m
        y_max = a * n + b
        if y_max < m:
            break
        n = y_max // m; b = y_max % m; m, a = a, m
    return ans


def avg_pop(alpha, beta, N):
    """Exact E_{y<N} popcount(alpha y + beta) as a Fraction."""
    maxv = alpha * (N - 1) + beta
    total = 0; i = 0
    while (1 << i) <= maxv:
        Si = (alpha * N * (N - 1) // 2 + beta * N) if i == 0 \
            else floor_sum(N, 1 << i, alpha, beta)
        Sip1 = floor_sum(N, 1 << (i + 1), alpha, beta)
        total += Si - 2 * Sip1
        i += 1
    return Fraction(total, N)


def H_avg(M):
    """Exact average of S3, N2 over h in [0, 2^M)."""
    NN = 1 << M; totS = Fraction(0); totN = Fraction(0); i = 0
    while pow(3, i) <= NN:
        P = pow(3, i + 1); block = pow(3, i); q, rem = divmod(NN, P)
        for dig in range(3):
            cnt = q * block + max(0, min(block, rem - dig * block))
            totS += dig * cnt
            if dig == 2:
                totN += cnt
        i += 1
    return totS / NN, totN / NN


def cylinder_coeffs(a, sign=+1, J=None):
    """Exact averaged Delta C, and Delta S3/N2 up to a tiny explicit error.

    x = r0 + 2^(A+1) y, y uniform [0,3^J).  Low J ternary digits of x are
    a uniform residue mod 3^J (multiplier coprime to 3); high part
    floor(x/3^J) has counts differing from uniform over [0,2^(A+1)) by <1
    per value, giving the stated error bound.  T^K x = rp0 + 3^K (2y+t).
    """
    d = defects(a, sign); K = d['K']; A = d['A']; r0 = d['r0']; rp = d['rp']
    if J is None:
        J = 3 * K
    N = pow(3, J)
    Esx = avg_pop(pow(2, A + 1), r0, N)
    EsTx = avg_pop(2 * pow(3, K), rp, N)
    if sign == +1:
        ECx = 2 * Esx + 1 - avg_pop(3 * pow(2, A + 1), 3 * r0 + 1, N)
        ECTx = 2 * EsTx + 1 - avg_pop(6 * pow(3, K), 3 * rp + 1, N)
    else:
        ECx = 2 * Esx - 1 - avg_pop(3 * pow(2, A + 1), 3 * r0 - 1, N)
        ECTx = 2 * EsTx - 1 - avg_pop(6 * pow(3, K), 3 * rp - 1, N)
    cC = ECTx - ECx
    hs, hn = H_avg(A + 1)
    S_rp0, N_rp0 = s3_n2(d['rp0'])
    t = rp // pow(3, K)
    y0 = -((t - N) // 2)          # first y with 2y + t >= 3^J
    high_avg = Fraction(N - y0, N) if y0 < N else Fraction(0)
    cS = Fraction(S_rp0) + high_avg - hs
    c2 = Fraction(N_rp0) - hn
    err = Fraction(pow(2, A + 1), N) * hs
    delta = K * math.log2(3) - A
    eC = float(cC) - delta / 2
    eS = float(cS) - delta * math.log(2, 3)
    e2 = float(c2) - delta * math.log(2, 3) / 3
    return dict(d=d, J=J, delta=delta, cC=cC, cS=cS, c2=c2, err=err,
                eC=eC, eS=eS, e2=e2)


# ---------- rational fixed point digit cycles ----------
def fixed_point(pat, sign=+1):
    p = len(pat); A = sum(pat); c = 0; Ap = 0
    for i, ai in enumerate(pat, start=1):
        c += pow(3, p - i) * pow(2, Ap); Ap += ai
    return Fraction(sign * c, pow(2, A) - pow(3, p)), c, A


def digit_cycle(x, base):
    """Preperiod and cycle of the base-`base` expansion of rational x
    in Z_base (denominator coprime to base), exact state recursion."""
    u, v = x.numerator, x.denominator
    assert v > 0 and math.gcd(v, base) == 1
    w = u; seen = {}; digits = []
    while w not in seen:
        seen[w] = len(digits)
        d = (w * pow(v, -1, base)) % base
        digits.append(d)
        assert (w - v * d) % base == 0
        w = (w - v * d) // base
    start = seen[w]
    return digits[:start], digits[start:]


def defect_rates(pat, sign=+1):
    x, c, A = fixed_point(pat, sign)
    _, cyc2 = digit_cycle(x, 2)
    _, cyc2b = digit_cycle(3 * x + sign, 2)
    _, cyc3 = digit_cycle(x, 3)
    f2 = Fraction(sum(cyc2), len(cyc2))
    f2b = Fraction(sum(cyc2b), len(cyc2b))
    mean3 = Fraction(sum(cyc3), len(cyc3))
    freq2 = Fraction(cyc3.count(2), len(cyc3))
    alpha = Fraction(A, len(pat))
    return dict(x=x, alpha=alpha, f2=f2, f2b=f2b, mean3=mean3, freq2=freq2,
                rateS=mean3 - 1, rateN=freq2 - Fraction(1, 3),
                rateC=alpha * (2 * f2 - f2b) - alpha / 2,
                cyc2_len=len(cyc2), cyc3_len=len(cyc3))


def main():
    # sanity: avg_pop vs brute force
    for alpha, beta, N in [(3, 5, 100), (6, 7, 81), (10, 3, 50)]:
        brute = Fraction(sum((alpha * y + beta).bit_count()
                             for y in range(N)), N)
        assert avg_pop(alpha, beta, N) == brute
    print("avg_pop brute-force checks passed")

    print("\n[1] Exact weighted pattern averages (weight 2^-A = iid a in {1,2} cond.)")
    print("K   E[dS]    E[dN]    E[dC]")
    for K in range(2, 17):
        tot = Fraction(0); sS = Fraction(0); sN = Fraction(0); sC = Fraction(0)
        for mask in range(1 << K):
            a = [2 if (mask >> i) & 1 else 1 for i in range(K)]
            d = defects(a); w = Fraction(1, 2 ** d['A'])
            tot += w; sS += w * d['dS']; sN += w * d['dN']; sC += w * d['dC']
        print(f"{K:2d}  {float(sS/tot):+.4f}  {float(sN/tot):+.4f}  {float(sC/tot):+.4f}")

    print("\n[2] IID survival-conditional control: random patterns P(a=2)=1/3")
    rng = random.Random(12345)
    for K in [30, 60, 90, 150, 240]:
        vals = [defects([2 if rng.random() < 1/3 else 1
                          for _ in range(K)]) for _ in range(400)]
        out = []
        for key in ['dS', 'dN', 'dC']:
            v = [float(x[key]) for x in vals]
            m = sum(v) / len(v)
            sd = (sum((z - m) ** 2 for z in v) / len(v)) ** 0.5
            out.append(f"{key} mean {m:+.2f} sd {sd:.2f}")
        print(f"K={K:3d}  " + " | ".join(out))

    print("\n[3] Exhaustive periodic search, period<=12, rates at 30 repetitions")
    print("    balanced score = min(delta/K, -dS/K, -3 dN/K, -2 dC/K)")
    best = {}
    for sign in [+1, -1]:
        rows = []
        for p in range(1, 13):
            for mask in range(1 << p):
                pat = [2 if (mask >> i) & 1 else 1 for i in range(p)]
                if sum(pat) / p >= 1.58:
                    continue
                rots = [pat[i:] + pat[:i] for i in range(p)]
                if pat != min(rots):
                    continue
                d = defects(pat * 30, sign)
                K = d['K']; delta = K * math.log2(3) - d['A']
                score = min(delta / K, -d['dS'] / K,
                            -3 * float(d['dN']) / K, -2 * float(d['dC']) / K)
                rows.append((score, ''.join(map(str, pat)), delta / K,
                             d['dS'] / K, float(d['dN']) / K,
                             float(d['dC']) / K))
        rows.sort(reverse=True)
        best[sign] = rows[0]
        print(f" sign={sign:+d} best 5:")
        for r in rows[:5]:
            print(f"   score {r[0]:+.4f} pat {r[1]:12s} delta/K {r[2]:.4f} "
                  f"dS/K {r[3]:+.4f} dN/K {r[4]:+.4f} dC/K {r[5]:+.4f}")

    pat = [int(ch) for ch in best[+1][1]]
    print(f"\n[4] Selected sign+ pattern {best[+1][1]}: exact fixed-point rates")
    r = defect_rates(pat, +1)
    print(f" x* = {r['x']}  alpha=A/p={r['alpha']}  "
          f"bit freq f2={r['f2']} f2(3x*+1)={r['f2b']} "
          f"(cycle len {r['cyc2_len']})")
    print(f" ternary mean digit={r['mean3']} freq2={r['freq2']} "
          f"(cycle len {r['cyc3_len']})")
    print(f" defect rates: dS/K={r['rateS']}  dN/K={r['rateN']}  "
          f"dC/K={r['rateC']}")
    assert r['rateS'] <= Fraction(-1, 20)
    assert r['rateN'] <= Fraction(-1, 20)
    assert r['rateC'] <= Fraction(-1, 20)

    print("\n[5] Repetitions: defects and exact cylinder coefficients (J=3K)")
    for sign in [+1, -1]:
        print(f" sign={sign:+d} pattern {best[+1][1]}")
        for reps in [5, 10, 20, 40]:
            d = defects(pat * reps, sign)
            line = (f"  reps={reps:2d} K={d['K']:3d} A={d['A']:3d} "
                    f"dS={d['dS']:+4d} dN={float(d['dN']):+.2f} "
                    f"dC={float(d['dC']):+.2f}")
            if reps <= 20:
                cc = cylinder_coeffs(pat * reps, sign)
                line += (f" | delta={cc['delta']:.3f} eC={cc['eC']:+.3f} "
                         f"eS={cc['eS']:+.3f} e2={cc['e2']:+.3f} "
                         f"err<={float(cc['err']):.2g} "
                         f"offC={cc['eC']+float(d['dC']):+.3f} "
                         f"offS={cc['eS']-d['dS']:+.3f} "
                         f"off2={cc['e2']-float(d['dN']):+.3f}")
                if sign == +1 and reps >= 10:
                    assert cc['eC'] > 0 and cc['eS'] < 0 and cc['e2'] < 0
            print(line)

    print("\n[6] 3n-1 control: its own best periodic pattern")
    patm = [int(ch) for ch in best[-1][1]]
    rm = defect_rates(patm, -1)
    print(f" pattern {best[-1][1]} x*={rm['x']} rates dS/K={rm['rateS']} "
          f"dN/K={rm['rateN']} dC/K={rm['rateC']}")
    cc = cylinder_coeffs(patm * 20, -1)
    print(f" reps=20 K={cc['d']['K']} delta={cc['delta']:.3f} "
          f"eC={cc['eC']:+.3f} eS={cc['eS']:+.3f} e2={cc['e2']:+.3f}")

    print("\n[7] Properness interval averages: odd x < 2^J (exact enumeration)")
    print("J   E[C]/J   E[S3]/J  E[N2]/J  E[log2 x]/J   targets .5, log_3(2), /3, 1")
    for J in [12, 14, 16]:
        xs = range(1, 1 << J, 2); n = 1 << (J - 1)
        EC = sum(2 * x.bit_count() + 1 - (3 * x + 1).bit_count()
                 for x in xs) / n
        ES = sum(s3_n2(x)[0] for x in xs) / n
        EN = sum(s3_n2(x)[1] for x in xs) / n
        EL = sum(math.log2(x) for x in xs) / n
        print(f"{J}  {EC/J:.4f}   {ES/J:.4f}   {EN/J:.4f}   {EL/J:.4f}")

    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
