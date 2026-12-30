#!/usr/bin/env python3
"""
Track C audit, 30 Dec 2026: adversarial audit of the averaged-cylinder
paper proof closing sign regime w>=0, uS,u2<=0 for
  phi(x) = alpha' log2 x + w C(x) + uS S3(x) + u2 N2(x) + f(mantissa),
  C(x) = 2 s(x) + 1 - s(3x+1)   (s = popcount),
  S3 = ternary digit sum, N2 = number of ternary digits equal to 2,
f bounded, properness phi >= beta log2 x - O(1), beta > 0, and uniform
block descent phi(T^K0 x) - phi(x) <= -delta0 for all large odd x,
T x = (3x+1)/2^{v2(3x+1)}.

AUDIT QUESTIONS (fixed before running):
1. Re-derive the averaged identity on the cylinder x = r0 + 2^{A+1} y,
   y uniform in [0, 3^J), J = 3K, with EXPLICIT O(1) constants:
     |E dlog2 x - delta| <= 1.4,
     |E dC  - delta/2 + dC_defect| <= 31.5,
     |E dS3 - delta*log_3(2) - dS_defect| <= 6,
     |E dN2 - delta*log_3(2)/3 - dN_defect| <= 4,
   delta = K log2 3 - A.  (Proofs in the report; numerics here.)
2. Reproduce defect rates of pattern 111112 exactly:
   dC/K -> -7/60, dS/K -> -1/5, dN/K -> -2/25.
3. Mixed sign regimes: exhaustive canonical periodic patterns of period
   <= 12 with alpha = A/p < log2 3, exact rational defect rates from
   digit cycles.  For each of the 8 required defect-sign combinations
   (need sign(dC) = -sign(w), sign(dS) = sign(uS), sign(dN) = sign(u2))
   find a pattern with all signed rates > 0.  Same for the 3n-1 control
   via the digit-complementation transform, verified directly.
4. Controls: 3n-1 same pattern (rates flip), 3n-1 all-ones pattern,
   iid survival-conditional patterns (exact weighted means to K=16,
   Monte Carlo to K=240): mean defects O(1), not linear.
5. Brute-force cylinder averages at small J vs the identity.

Exact arithmetic (integers/Fractions) except logs and Monte Carlo.
No claim of a Collatz proof or of novelty: this only negates one
linear potential family.
"""
import itertools
import math
import random
from fractions import Fraction

LOG2_3 = math.log2(3)
LOG_3_2 = math.log(2, 3)


# ---------- pattern data (independent construction) ----------
def pattern_data(a, sign=+1):
    """Pattern a_1..a_K in {1,2}; T_sign^K x = (3^K x + sign*c)/2^A.

    r0 in [0, 2^{A+1}) is the unique residue with these exponents:
    3^K r0 + sign*c = 2^A * rp with rp odd, i.e.
    r0 = (2^A - sign*c) * (3^K)^{-1} mod 2^{A+1}.
    rp = T^K r0, rp0 = rp mod 3^K.
    Cylinder: x = r0 + 2^{A+1} y  =>  T^K x = rp + 2*3^K y.
    """
    K = len(a)
    A = sum(a)
    c = 0
    Apref = 0
    for i, ai in enumerate(a, start=1):
        c += pow(3, K - i) * pow(2, Apref)
        Apref += ai
    mod = 1 << (A + 1)
    r0 = ((1 << A) - sign * c) * pow(pow(3, K), -1, mod) % mod
    rp = (pow(3, K) * r0 + sign * c) // (1 << A)
    assert r0 % 2 == 1 and rp % 2 == 1 and rp > 0
    return K, A, c, rp % pow(3, K), rp, r0


def simulate(a, x, sign=+1):
    """Apply T_sign following pattern a; assert exponents match."""
    for ai in a:
        v = 3 * x + sign
        e = (v & -v).bit_length() - 1
        assert e == ai, (a, sign, x, e)
        x = v >> e
    return x


def s3_n2(n):
    s = 0
    n2 = 0
    while n:
        d = n % 3
        s += d
        n2 += (d == 2)
        n //= 3
    return s, n2


def Cval(x, sign=+1):
    if sign > 0:
        return 2 * x.bit_count() + 1 - (3 * x + 1).bit_count()
    return 2 * x.bit_count() - 1 - (3 * x - 1).bit_count()


def defects(a, sign=+1):
    K, A, c, rp0, rp, r0 = pattern_data(a, sign)
    S, N = s3_n2(rp0)
    return dict(K=K, A=A, c=c, rp0=rp0, rp=rp, r0=r0,
                dS=S - K, dN=N - Fraction(K, 3),
                dC=Cval(r0, sign) - Fraction(A, 2))


# ---------- exact averaged popcount ----------
def floor_sum(n, m, a, b):
    """sum_{0<=i<n} floor((a i + b)/m), exact (AtCoder recursion)."""
    ans = 0
    while True:
        if a >= m:
            ans += (n - 1) * n * (a // m) // 2
            a %= m
        if b >= m:
            ans += n * (b // m)
            b %= m
        y_max = a * n + b
        if y_max < m:
            break
        n = y_max // m
        b = y_max % m
        m, a = a, m
    return ans


def avg_pop(alpha, beta, N):
    """Exact E_{y<N} popcount(alpha y + beta) as a Fraction.

    Bit i count = S_i - 2 S_{i+1}, S_i = sum_y floor((alpha y+beta)/2^i).
    """
    maxv = alpha * (N - 1) + beta
    total = 0
    i = 0
    while (1 << i) <= maxv:
        Si = (alpha * N * (N - 1) // 2 + beta * N) if i == 0 \
            else floor_sum(N, 1 << i, alpha, beta)
        Sip1 = floor_sum(N, 1 << (i + 1), alpha, beta)
        total += Si - 2 * Sip1
        i += 1
    return Fraction(total, N)


def H_avg(M):
    """Exact average of S3, N2 over h in [0, 2^M) by digit counting."""
    NN = 1 << M
    totS = Fraction(0)
    totN = Fraction(0)
    i = 0
    while pow(3, i) <= NN:
        P = pow(3, i + 1)
        block = pow(3, i)
        q, rem = divmod(NN, P)
        for dig in range(3):
            cnt = q * block + max(0, min(block, rem - dig * block))
            totS += dig * cnt
            if dig == 2:
                totN += cnt
        i += 1
    return totS / NN, totN / NN


def cylinder_coeffs(a, sign=+1, J=None):
    """Averaged Delta C exactly; Delta S3/N2 up to explicit tiny error.

    x = r0 + 2^{A+1} y, y uniform [0, 3^J), J = 3K.
    E S3(x) = J + E S3(floor(x/3^J)); the high part counts differ from
    uniform on [0, 2^{A+1}) by < 1 per value, error <= (2^{A+1}/3^J)*hs.
    E S3(T^K x) = S3(rp0) + J + E floor((2y+t)/3^J), t = rp // 3^K <= 2
    (exact: low J ternary digits of 2y+t are a permutation mod 3^J,
    high part is 0, 1 or 2 with digit sum = itself).
    E N2(T^K x) = N2(rp0) + J/3 + P(floor((2y+t)/3^J) = 2).
    """
    d = defects(a, sign)
    K, A, r0, rp = d['K'], d['A'], d['r0'], d['rp']
    if J is None:
        J = 3 * K
    N = pow(3, J)
    Esx = avg_pop(pow(2, A + 1), r0, N)
    EsTx = avg_pop(2 * pow(3, K), rp, N)
    if sign > 0:
        ECx = 2 * Esx + 1 - avg_pop(3 * pow(2, A + 1), 3 * r0 + 1, N)
        ECTx = 2 * EsTx + 1 - avg_pop(6 * pow(3, K), 3 * rp + 1, N)
    else:
        ECx = 2 * Esx - 1 - avg_pop(3 * pow(2, A + 1), 3 * r0 - 1, N)
        ECTx = 2 * EsTx - 1 - avg_pop(6 * pow(3, K), 3 * rp - 1, N)
    cC = ECTx - ECx
    hs, hn = H_avg(A + 1)
    S_rp0, N_rp0 = s3_n2(d['rp0'])
    t = rp // pow(3, K)
    assert t <= 2

    def count_ge(thr):
        # #{y < N : 2y + t >= thr}
        y0 = -((t - thr) // 2)
        return max(0, N - max(0, y0))

    e_floor = Fraction(count_ge(N) + count_ge(2 * N), N)
    p_floor2 = Fraction(count_ge(2 * N) - count_ge(3 * N), N)
    cS = Fraction(S_rp0) + e_floor - hs
    c2 = Fraction(N_rp0) + p_floor2 - hn
    errS = Fraction(pow(2, A + 1), N) * hs
    errN = Fraction(pow(2, A + 1), N) * hn
    delta = K * LOG2_3 - A
    return dict(d=d, J=J, delta=delta, cC=cC, cS=cS, c2=c2,
                errS=errS, errN=errN,
                eC=float(cC) - delta / 2,
                eS=float(cS) - delta * LOG_3_2,
                e2=float(c2) - delta * LOG_3_2 / 3)


# ---------- digit cycles of the rational fixed point ----------
def fixed_point(pat, sign=+1):
    p = len(pat)
    A = sum(pat)
    c = 0
    Ap = 0
    for i, ai in enumerate(pat, start=1):
        c += pow(3, p - i) * pow(2, Ap)
        Ap += ai
    return Fraction(sign * c, pow(2, A) - pow(3, p)), c, A


def digit_cycle(x, base):
    """Preperiod and cycle of the base-`base` expansion of rational x
    in Z_base (denominator coprime to base), exact state recursion
    w -> (w - v*d)/base, d = w * v^{-1} mod base."""
    u, v = x.numerator, x.denominator
    assert v > 0 and math.gcd(v, base) == 1
    inv = pow(v, -1, base)
    w = u
    seen = {}
    digits = []
    while w not in seen:
        seen[w] = len(digits)
        d = (w * inv) % base
        digits.append(d)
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
    return dict(x=x, alpha=alpha, f2=f2, f2b=f2b, mean3=mean3,
                freq2=freq2, rateS=mean3 - 1,
                rateN=freq2 - Fraction(1, 3),
                rateC=alpha * (2 * f2 - f2b) - alpha / 2,
                cyc2_len=len(cyc2), cyc3_len=len(cyc3))


def digits_via_truncation(x, base, count):
    """First `count` base-`base` digits of x in Z_base, computed from
    representatives x mod base^{i+1} (independent of digit_cycle)."""
    out = []
    prev = 0
    for i in range(count):
        mod = pow(base, i + 1)
        rep = (x.numerator * pow(x.denominator, -1, mod)) % mod
        out.append((rep - prev) // pow(base, i))
        prev = rep
    return out


def main():
    # ---- [1] cylinder formula, brute, all patterns length <= 8 ----
    for sign in (+1, -1):
        for K in range(1, 9):
            for mask in range(1 << K):
                a = [2 if (mask >> i) & 1 else 1 for i in range(K)]
                _, A, c, rp0, rp, r0 = pattern_data(a, sign)
                assert simulate(a, r0, sign) == rp
                for y in range(20):
                    x = r0 + pow(2, A + 1) * y
                    assert simulate(a, x, sign) == rp + 2 * pow(3, K) * y
                # rp bound used in the explicit O(1) constants
                assert rp < 2 * pow(3, K) + Fraction(3, 2) ** K
    print("[1] cylinder formula + rp bound: all patterns len<=8, both signs OK")

    # avg_pop vs brute force
    rng = random.Random(999)
    for _ in range(60):
        alpha = rng.randint(1, 60)
        beta = rng.randint(0, 60)
        N = rng.randint(1, 300)
        brute = Fraction(sum((alpha * y + beta).bit_count()
                             for y in range(N)), N)
        assert avg_pop(alpha, beta, N) == brute
    print("    avg_pop brute-force validation OK")

    # ---- [2] Lemma 1 explicit bounds, brute over odd x < 2^J ----
    print("[2] properness averages over odd x<2^J "
          "(targets EC-J/2 in [1.5,2.5], |ES3-J*L|<=19, |EN2-J*L/3|<=10, "
          "log deficit <= 1+1/ln2=2.443)")
    for J in (10, 12, 14, 16):
        xs = range(1, 1 << J, 2)
        n = 1 << (J - 1)
        EC = sum(Cval(x) for x in xs) / n
        ES = sum(s3_n2(x)[0] for x in xs) / n
        EN = sum(s3_n2(x)[1] for x in xs) / n
        EL = sum(math.log2(x) for x in xs) / n
        print(f"    J={J} EC-J/2={EC - J/2:+.4f} ES3-J*L={ES - J*LOG_3_2:+.4f} "
              f"EN2-J*L/3={EN - J*LOG_3_2/3:+.4f} J-Elog={J - EL:.4f}")
        assert 1.5 <= EC - J / 2 <= 2.5
        assert abs(ES - J * LOG_3_2) <= 19
        assert abs(EN - J * LOG_3_2 / 3) <= 10
        assert 0 <= J - EL <= 1 + 1 / math.log(2)
    # H_avg bounds |hs(M)-M*L|<=4, |hn(M)-M*L/3|<=2
    worstS = worstN = 0.0
    for M in range(2, 201):
        hs, hn = H_avg(M)
        worstS = max(worstS, abs(float(hs) - M * LOG_3_2))
        worstN = max(worstN, abs(float(hn) - M * LOG_3_2 / 3))
    print(f"    H_avg M<=200: max|hs-M*L|={worstS:.4f} (<=4), "
          f"max|hn-M*L/3|={worstN:.4f} (<=2)")
    assert worstS <= 4 and worstN <= 2

    # ---- [3] popcount lemma numeric: |E s(alpha y+beta)-log2(alpha N)/2|<=5
    worst = 0.0
    for K in (6, 12, 24, 48):
        N = pow(3, 3 * K)
        for alpha in (1, 3, 2 * pow(3, K), 6 * pow(3, K)):
            for beta in (0, 1, 2, alpha // 2, alpha, 2 * alpha):
                val = float(avg_pop(alpha, beta, N))
                diff = abs(val - 0.5 * math.log2(alpha * N))
                worst = max(worst, diff)
    print(f"[3] popcount lemma: max deviation over test cases = {worst:.4f} (<=5)")
    assert worst <= 5

    # ---- [4] original pattern 111112: rates, convergence, cylinder ----
    pat = [1, 1, 1, 1, 1, 2]
    r = defect_rates(pat, +1)
    print(f"[4] pattern 111112 x*={r['x']} f2={r['f2']} f2(3x*+1)={r['f2b']} "
          f"mean3={r['mean3']} freq2={r['freq2']} "
          f"cyc2={r['cyc2_len']} cyc3={r['cyc3_len']}")
    print(f"    rates dC/K={r['rateC']} dS/K={r['rateS']} dN/K={r['rateN']}")
    assert r['x'] == Fraction(-665, 601)
    assert r['rateC'] == Fraction(-7, 60)
    assert r['rateS'] == Fraction(-1, 5)
    assert r['rateN'] == Fraction(-2, 25)
    # digit sequences via independent truncation method
    for base in (2, 3):
        pre, cyc = digit_cycle(r['x'], base)
        seq = digits_via_truncation(r['x'], base, len(pre) + 2 * len(cyc))
        assert seq == pre + cyc + cyc
    print("    digit cycles validated by modular truncation")
    # congruences r0 = x* mod 2^{A+1}, rp0 = x* mod 3^K; defect convergence
    for reps in (1, 3, 7, 100, 1000):
        d = defects(pat * reps, +1)
        K, A = d['K'], d['A']
        assert d['r0'] == (r['x'].numerator *
                           pow(r['x'].denominator, -1, 1 << (A + 1))) % (1 << (A + 1))
        assert d['rp0'] == (r['x'].numerator *
                            pow(r['x'].denominator, -1, pow(3, K))) % pow(3, K)
        if reps == 1000:
            print(f"    reps=1000 K={K} dC/K={float(d['dC'])/K:.5f} "
                  f"dS/K={d['dS']/K:.5f} dN/K={float(d['dN'])/K:.5f}")
            assert abs(float(d['dC']) / K + 7 / 60) < 0.01
            assert abs(d['dS'] / K + 0.2) < 0.01
            assert abs(float(d['dN']) / K + 2 / 25) < 0.01
    print("    reps  eC       eS       e2       offC=eC+dC  offS=eS-dS  off2=e2-dN")
    for reps in (5, 10, 20, 40):
        cc = cylinder_coeffs(pat * reps, +1)
        d = cc['d']
        offC = cc['eC'] + float(d['dC'])
        offS = cc['eS'] - d['dS']
        off2 = cc['e2'] - float(d['dN'])
        print(f"    {reps:4d}  {cc['eC']:+.3f}  {cc['eS']:+.3f}  {cc['e2']:+.3f}"
              f"   {offC:+.3f}      {offS:+.3f}      {off2:+.3f}"
              f"   errS<={float(cc['errS']):.2g}")
        assert abs(offC) <= 31.5 and abs(offS) <= 6 and abs(off2) <= 4
        if reps >= 10:
            assert cc['eC'] > 0 and cc['eS'] < 0 and cc['e2'] < 0

    # brute cylinder averages, small J, vs identity (incl. log term)
    reps, J = 1, 11
    a = pat * reps
    d = defects(a, +1)
    K, A, r0, rp = d['K'], d['A'], d['r0'], d['rp']
    N = pow(3, J)
    s_log = s_C = s_S = s_N = 0.0
    for y in range(N):
        x = r0 + pow(2, A + 1) * y
        Tx = rp + 2 * pow(3, K) * y
        s_log += math.log2(Tx) - math.log2(x)
        s_C += Cval(Tx) - Cval(x)
        s_S += s3_n2(Tx)[0] - s3_n2(x)[0]
        s_N += s3_n2(Tx)[1] - s3_n2(x)[1]
    delta = K * LOG2_3 - A
    print(f"    brute J={J} N={N}: E dlog-delta={s_log/N - delta:+.4f} (|.|<=1.4) "
          f"E dC-delta/2+dC={s_C/N - delta/2 + float(d['dC']):+.4f} (|.|<=31.5)")
    print(f"                     E dS-delta*L-dS={s_S/N - delta*LOG_3_2 - d['dS']:+.4f} "
          f"(|.|<=6)  E dN-delta*L/3-dN={s_N/N - delta*LOG_3_2/3 - float(d['dN']):+.4f} (|.|<=4)")
    assert abs(s_log / N - delta) <= 1.4
    assert abs(s_C / N - delta / 2 + float(d['dC'])) <= 31.5
    assert abs(s_S / N - delta * LOG_3_2 - d['dS']) <= 6
    assert abs(s_N / N - delta * LOG_3_2 / 3 - float(d['dN'])) <= 4

    # ---- [5] exhaustive canonical period<=12, all sign combinations ----
    print("[5] exhaustive canonical periodic patterns period<=12, "
          "alpha<log2(3): exact rates")
    rows = []
    for p in range(1, 13):
        for mask in range(1 << p):
            pat_p = [2 if (mask >> i) & 1 else 1 for i in range(p)]
            if sum(pat_p) / p >= LOG2_3:
                continue
            if pat_p != min(pat_p[i:] + pat_p[:i] for i in range(p)):
                continue
            rr = defect_rates(pat_p, +1)
            rows.append((pat_p, LOG2_3 - sum(pat_p) / p, rr))
    print(f"    {len(rows)} canonical patterns")
    best_plus = {}
    best_minus = {}
    for sC, sS, sN in itertools.product([1, -1], repeat=3):
        for store, transform in ((best_plus, lambda rr: (rr['rateC'], rr['rateS'], rr['rateN'])),
                                 (best_minus, lambda rr: (-rr['rateC'], -rr['rateS'],
                                                          rr['rateN'] - rr['rateS']))):
            best = None
            for pat_p, dlt, rr in rows:
                rC, rS, rN = transform(rr)
                margin = min(dlt, float(sC * rC), float(sS * rS), float(sN * rN))
                if best is None or margin > best[0]:
                    best = (margin, pat_p, dlt, rC, rS, rN, rr['x'])
            store[(sC, sS, sN)] = best
    print("    3n+1: need sign(dC,dS,dN) -> pattern, delta/K, rates (dC,dS,dN)/K, margin")
    for key in sorted(best_plus, reverse=True):
        margin, pat_p, dlt, rC, rS, rN, x = best_plus[key]
        print(f"      {key} {''.join(map(str, pat_p)):12s} delta/K={dlt:.4f} "
              f"rates {rC}, {rS}, {rN}  margin={margin:.4f} x*={x}")
        assert margin > 0
    print("    3n-1 (via complement transform, verified directly below):")
    for key in sorted(best_minus, reverse=True):
        margin, pat_p, dlt, rC, rS, rN, x = best_minus[key]
        print(f"      {key} {''.join(map(str, pat_p)):12s} delta/K={dlt:.4f} "
              f"rates {rC}, {rS}, {rN}  margin={margin:.4f}")
        assert margin > 0
        # direct verification of the transform for this pattern
        rm = defect_rates(pat_p, -1)
        assert (rm['rateC'], rm['rateS'], rm['rateN']) == (rC, rS, rN)
    # finite-repetition defect convergence for the 8 plus-candidates
    for key, (margin, pat_p, dlt, rC, rS, rN, x) in best_plus.items():
        reps = max(1, 6000 // len(pat_p))
        d = defects(pat_p * reps, +1)
        K = d['K']
        assert abs(float(d['dC']) / K - float(rC)) < 0.02, (key, pat_p)
        assert abs(d['dS'] / K - float(rS)) < 0.02, (key, pat_p)
        assert abs(float(d['dN']) / K - float(rN)) < 0.02, (key, pat_p)
        # cylinder offsets within explicit bounds at reps=10
        cc = cylinder_coeffs(pat_p * 10, +1)
        dd = cc['d']
        assert abs(cc['eC'] + float(dd['dC'])) <= 31.5
        assert abs(cc['eS'] - dd['dS']) <= 6
        assert abs(cc['e2'] - float(dd['dN'])) <= 4
    print("    all 8+8 sign combinations have a pattern with signed rates > 0;")
    print("    finite-rep defects converge to rates; cylinder offsets in bounds")

    # ---- [6] controls ----
    print("[6] controls")
    rm = defect_rates(pat, -1)
    print(f"    3n-1 pattern 111112 x*={rm['x']} rates dC/K={rm['rateC']} "
          f"dS/K={rm['rateS']} dN/K={rm['rateN']}")
    assert (rm['rateC'], rm['rateS'], rm['rateN']) == \
        (Fraction(7, 60), Fraction(1, 5), Fraction(3, 25))
    cc = cylinder_coeffs(pat * 20, -1)
    print(f"    3n-1 cylinder reps=20: eC={cc['eC']:+.3f} eS={cc['eS']:+.3f} "
          f"e2={cc['e2']:+.3f}")
    r1 = defect_rates([1], -1)
    print(f"    3n-1 all-ones x*={r1['x']} rates dC/K={r1['rateC']} "
          f"dS/K={r1['rateS']} dN/K={r1['rateN']}")
    assert (r1['rateC'], r1['rateS'], r1['rateN']) == \
        (Fraction(-1, 2), Fraction(-1), Fraction(-1, 3))
    cc = cylinder_coeffs([1] * 120, -1)
    print(f"    3n-1 all-ones cylinder K=120: eC={cc['eC']:+.3f} "
          f"eS={cc['eS']:+.3f} e2={cc['e2']:+.3f}")
    assert cc['eC'] > 0 and cc['eS'] < 0 and cc['e2'] < 0
    # iid survival-conditional: exact weighted means (weight 2^{-A})
    print("    iid exact weighted mean defects (weight 2^-A):")
    for K in (4, 8, 12, 16):
        tot = sS = sN = sC = Fraction(0)
        for mask in range(1 << K):
            a = [2 if (mask >> i) & 1 else 1 for i in range(K)]
            d = defects(a, +1)
            w = Fraction(1, 1 << d['A'])
            tot += w
            sS += w * d['dS']
            sN += w * d['dN']
            sC += w * d['dC']
        print(f"      K={K:2d} E[dS]={float(sS/tot):+.4f} E[dN]={float(sN/tot):+.4f} "
              f"E[dC]={float(sC/tot):+.4f}")
    rng = random.Random(12345)
    for K in (60, 240):
        vals = [defects([2 if rng.random() < 1 / 3 else 1
                          for _ in range(K)], +1) for _ in range(400)]
        out = []
        for key in ('dS', 'dN', 'dC'):
            v = [float(x[key]) for x in vals]
            m = sum(v) / len(v)
            sd = (sum((z - m) ** 2 for z in v) / len(v)) ** 0.5
            out.append(f"{key} mean {m:+.2f} sd {sd:.2f}")
        print(f"    iid MC K={K}: " + " | ".join(out))

    # ---- [7] exceptional-y contribution scale ----
    for K in (60, 120):
        print(f"[7] exceptional-y factor K/3^(3K) at K={K}: "
              f"{K / 3.0**(3*K):.3g} (times O_phi(1) and threshold X0)")

    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
