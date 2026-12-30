#!/usr/bin/env python3
"""Track B (2026-12-30): pigeonhole / compactness / signature repeats for Collatz.

Exact checks + controlled computational search.  No proof claim.
Accelerated map on odd x: T(x) = (3x+eps)/2^a, a = v2(3x+eps), eps=+1 (Collatz)
or eps=-1 (control).  Segment of m steps, A = sum a_i:
    2^A x_m = 3^m x_0 + eps*C,   C = sum_t 3^(m-1-t) 2^(S_t) > 0, C odd.
"""
import itertools
import math
import random
from fractions import Fraction

import numpy as np

ALPHA = math.log2(3.0)
rng = random.Random(20261230)


def v2(n):
    return (n & -n).bit_length() - 1


def segment_C(vec):
    m = len(vec)
    S = 0
    C = 0
    for t, a in enumerate(vec):
        C += 3 ** (m - 1 - t) * 2 ** S
        S += a
    return C, S


def run_segment(x, m, eps=+1):
    """Return (exponents, endpoint) for m accelerated steps from odd x."""
    vec = []
    for _ in range(m):
        y = 3 * x + eps
        a = v2(y)
        vec.append(a)
        x = y >> a
    return vec, x


# ---------------------------------------------------------------- exact checks
def check_mod2k_repeat_never_forbidden():
    """T1: for every exponent vector and k, exactly one lift class mod 2^(A+k)
    (among the 2^(k-1) lifts of the cylinder class) has x_m == x_0 (mod 2^k)."""
    total = 0
    for m in range(1, 6):
        for vec in itertools.product(range(1, 5), repeat=m):
            C, A = segment_C(vec)
            # cylinder residue r mod 2^(A+1); lifts x = r + t*2^(A+1), t < 2^(k-1)
            # enumerate exactly the lift classes mod 2^(A+k)
            mod = 1 << (A + 1)
            r = ((1 << A) - C) * pow(3 ** m, -1, mod) % mod
            for k in range(1, 9):
                hits = 0
                for t in range(1 << (k - 1)):
                    x = r + t * mod
                    got, y = run_segment(x, m)
                    assert got == list(vec), (vec, k, t)
                    if y % (1 << k) == x % (1 << k):
                        hits += 1
                assert hits == 1, (vec, k, hits)
                total += 1
    print(f"[exact] T1 mod-2^k repeat: {total} (vector,k) pairs, "
          f"exactly 1 of 2^(k-1) lifts repeats in every case")


def check_modM_forbidden_and_allowed():
    """T2: endpoint repeat mod M iff (3^m-2^A)x + C == 0 (mod M).
    Example forbidden: vec=(1,3), M=7.  Count allowed vectors mod 7 vs mod 8."""
    vec, M = (1, 3), 7
    C, A = segment_C(vec)
    assert (C, A) == (5, 4)
    assert (3 ** 2 - 2 ** 4) % 7 == 0 and C % 7 != 0
    # brute force over a full period mod 2^(A+1)*7
    period = (1 << (A + 1)) * M
    found = 0
    for x in range(1, period, 2):
        got, y = run_segment(x, 2)
        if got == list(vec) and y % M == x % M:
            found += 1
    assert found == 0
    print(f"[exact] T2 forbidden example: vec=(1,3), C=5, A=4, "
          f"3^2-2^4=-7; no x with endpoints congruent mod 7 (brute mod {period})")

    for M in (7, 11, 25):
        allowed = total = 0
        for m in range(1, 7):
            for vec in itertools.product(range(1, 5), repeat=m):
                C, A = segment_C(vec)
                d = math.gcd(3 ** m - 2 ** A, M)
                total += 1
                allowed += (C % d == 0)
        print(f"[exact] T2 vectors m<=6, a_i<=4 repeatable mod {M}: "
              f"{allowed}/{total} = {allowed/total:.3f} (mod 2^k: 1.000 always)")


def check_extreme_segments_repeat_modM():
    """T2/T3 constructions: all-ones segment (A/m=1) with every point == -1 mod M,
    all-twos segment (A/m=2) with every point == +1 mod M, M odd, any length."""
    for M in (7, 9, 25, 1001):
        for m in (1, 5, 30, 60):
            # ones: x == -1 mod 2^(m+1) and mod M
            L = math.lcm(1 << (m + 1), M)
            x = L - 1
            pts = [x]
            for _ in range(m):
                _, x = run_segment(x, 1)
                pts.append(x)
            vec, _ = run_segment(L - 1, m)
            assert vec == [1] * m and all(p % M == M - 1 for p in pts)
            # twos: x == 1 mod 2^(2m+1) and mod M
            L = math.lcm(1 << (2 * m + 1), M)
            x = 1 + L
            pts = [x]
            for _ in range(m):
                _, x = run_segment(x, 1)
                pts.append(x)
            vec, _ = run_segment(1 + L, m)
            assert vec == [2] * m and all(p % M == 1 for p in pts)
    print("[exact] T2/T3 extremes: A/m=1 and A/m=2 segments of length up to 60 "
          "with ALL points congruent mod M in {7,9,25,1001}")


def balanced_vector(m, A):
    """a_i in {1,2}, sum A, Sturmian ordering: partial defect |t*alpha-A_t|<1
    when A is the nearest integer to m*alpha (checked numerically by caller)."""
    e = A - m
    assert 0 <= e <= m
    return [1 + ((i + 1) * e // m - i * e // m) for i in range(m)]


def cylinder_lift(vec, min_bits):
    """Smallest lift >= 2^min_bits of the cylinder class of vec (eps=+1):
    solve 3^m r + C == 2^A (mod 2^(A+1)), then add multiples of 2^(A+1)."""
    m = len(vec)
    C, A = segment_C(vec)
    mod = 1 << (A + 1)
    inv = pow(3 ** m, -1, mod)
    r = ((1 << A) - C) * inv % mod
    assert r % 2 == 1
    target = 1 << min_bits
    if r < target:
        r += mod * ((target - r + mod - 1) // mod)
    return r


def check_near_critical_segments():
    """Arbitrarily long near-critical bounded excursions at arbitrary height:
    convergent lengths m, A = round(m*alpha), balanced {1,2}-vector, huge lift.
    Also impose endpoint repeat mod 2^16 simultaneously (T1 lift choice)."""
    print("[exact] near-critical balanced segments (eps=+1), lift > 2^200:")
    for m in (5, 12, 41, 53, 306, 665):
        A = round(m * ALPHA)
        vec = balanced_vector(m, A)
        assert sum(vec) == A
        C, A2 = segment_C(vec)
        assert A2 == A
        # exact sign of 3^m - 2^A and defect size via Fraction-free comparison
        sign = (3 ** m > 2 ** A) - (3 ** m < 2 ** A)
        defect = m * ALPHA - A
        x = cylinder_lift(vec, 200)
        got, y = run_segment(x, m)
        assert got == vec
        assert (1 << A) * y - 3 ** m * x == C  # exact affine identity
        # intermediate ratios
        ratios = []
        z = x
        for _ in range(m):
            _, z = run_segment(z, 1)
            ratios.append(z / x)
        # now also force y == x (mod 2^16) by choosing the lift class mod 2^(A+16):
        # search the 2^15 lifts of the cylinder class (only feasible for m<=53 here;
        # for larger m solve the linear congruence for the lift parameter directly).
        k = 16
        mod = 1 << (A + 1)
        r = x % mod
        # x(t) = r + t*2^(A+1); y(t) = y0 + t*2*3^m where y0 = endpoint at t=0 lift r
        _, y0 = run_segment(r, m)
        # solve y0 + t*2*3^m == r + t*2^(A+1) (mod 2^k); divide by 2 (both sides odd)
        coef = (3 ** m - (1 << A)) % (1 << (k - 1))  # (2*3^m-2^(A+1))/2 mod 2^(k-1)
        rhs = ((r - y0) // 2) % (1 << (k - 1))
        t = rhs * pow(coef, -1, 1 << (k - 1)) % (1 << (k - 1))
        x2 = r + t * mod
        step = mod << (k - 1)  # preserve class mod 2^(A+k)
        target = 1 << 200
        if x2 < target:
            x2 += step * ((target - x2 + step - 1) // step)
        got2, y2 = run_segment(x2, m)
        assert got2 == vec and y2 % (1 << k) == x2 % (1 << k)
        print(f"  m={m:4d} A={A:4d} defect m*alpha-A={defect:+.6f} "
              f"sign(3^m-2^A)={sign:+d} y/x={y/x:.6f} "
              f"intermediate ratio in [{min(ratios):.3f},{max(ratios):.3f}] "
              f"x~2^{x.bit_length()} repeat mod 2^16 also imposed: OK")


def check_tail_minimum_segment():
    """Exact tail-minimum-shaped segment: m = record low of {t*alpha},
    vec_t = floor(t*alpha)-floor((t-1)*alpha) in {1,2}, huge lift.
    Verify x_0 < x_m < x_t for all 0<t<m, first a=1, last a=2."""
    best, recs = 1.0, []
    for t in range(1, 5001):
        f = (t * ALPHA) % 1.0
        if f < best:
            best = f
            recs.append(t)
    print(f"[exact] record lows of {{t*alpha}} up to 5000: {recs}")
    for m in (53, 665):
        vec = [math.floor(t * ALPHA) - math.floor((t - 1) * ALPHA)
               for t in range(1, m + 1)]
        A = sum(vec)
        assert A == math.floor(m * ALPHA) and set(vec) <= {1, 2}
        assert vec[0] == 1 and vec[-1] == 2
        # lift high enough that epsilon << gap between prefix defects
        defects = [(t * ALPHA) % 1.0 for t in range(1, m + 1)]
        gap = min(defects[:-1]) - defects[-1]
        assert gap > 0
        min_bits = int(math.log2(m / gap)) + 60
        x = cylinder_lift(vec, min_bits)
        pts = [x]
        for _ in range(m):
            _, x = run_segment(x, 1)
            pts.append(x)
        got, y = run_segment(pts[0], m)
        assert got == vec and y == pts[-1]
        assert pts[0] < y < min(pts[1:-1])
        print(f"  tail-min shape m={m} A={A} defect={defects[-1]:.6f} "
              f"gap={gap:.6f} x~2^{pts[0].bit_length()} "
              f"y/x={y/pts[0]:.6f} min intermediate/y={min(pts[1:-1])/y:.6f}")


# ---------------------------------------------------------------- orbit search
def orbit(x0, eps, max_steps=4000, stop_below=1 << 64):
    xs, avec = [x0], []
    seen = {x0}
    x = x0
    for _ in range(max_steps):
        y = 3 * x + eps
        a = v2(y)
        x = y >> a
        avec.append(a)
        xs.append(x)
        if x < stop_below or x in seen:
            break
        seen.add(x)
    return xs, avec


def iid_exponents(n):
    out = []
    for _ in range(n):
        bits = rng.getrandbits(64)
        # a = 1 + (# trailing 1-bits), so P(a=j) = 2^-j
        a = 1
        while bits & 1:
            a += 1
            bits >>= 1
        out.append(a)
    return out


def segment_search(prefixA, logx, min_m=30, min_log=128.0):
    """All pairs i<j, m=j-i>=min_m, endpoints log2>=min_log, |log2(y/x)|<=1.
    Return (count, best) where best minimizes |A-m*alpha|; also growth counts."""
    PA = np.asarray(prefixA, dtype=np.float64)
    LX = np.asarray(logx, dtype=np.float64)
    idx = np.arange(len(PA))
    # matrices over (i, j): m = j-i, A = PA[j]-PA[i], dlogx = LX[j]-LX[i]
    m = idx[None, :] - idx[:, None]
    A = PA[None, :] - PA[:, None]
    dlogx = LX[None, :] - LX[:, None]
    ok = (LX[:, None] >= min_log) & (LX[None, :] >= min_log)
    defect = A - m * ALPHA
    growth = {}
    total_pairs = {}
    for thr in (30, 60, 100):
        sel = ok & (m >= thr)
        total_pairs[thr] = int(sel.sum())
        growth[thr] = int((sel & (defect < 0)).sum())
    sel = ok & (m >= min_m) & (np.abs(dlogx) <= 1.0)
    count = int(sel.sum())
    best = None
    if count:
        flat = np.argmin(np.where(sel, np.abs(defect), np.inf))
        i, j = np.unravel_index(flat, defect.shape)
        best = (abs(float(defect[i, j])), int(i), int(j), int(m[i, j]),
                int(A[i, j]), float(dlogx[i, j]))
    return count, best, growth, total_pairs


def run_orbit_experiment(n_orbits=200, bits=192):
    print(f"[search] {n_orbits} starts, odd {bits}-bit, stop below 2^64; "
          f"segments m>=30, endpoints >=2^128, |log2(y/x)|<=1")
    starts = [rng.getrandbits(bits) | (1 << (bits - 1)) | 1 for _ in range(n_orbits)]
    results = {}
    stored = {}
    for name, eps in (("3n+1", +1), ("3n-1", -1)):
        tot_count = 0
        best_overall = None
        growth = {30: 0, 60: 0, 100: 0}
        pairs = {30: 0, 60: 0, 100: 0}
        lengths = []
        for oi, x0 in enumerate(starts):
            xs, avec = orbit(x0, eps)
            lengths.append(len(avec))
            prefixA = [0]
            for a in avec:
                prefixA.append(prefixA[-1] + a)
            logx = [math.log2(x) for x in xs]
            count, best, g, tp = segment_search(prefixA, logx)
            tot_count += count
            for thr in growth:
                growth[thr] += g[thr]
                pairs[thr] += tp[thr]
            if best and (best_overall is None or best[0] < best_overall[0][0]):
                best_overall = (best, oi, xs)
        results[name] = (tot_count, best_overall, growth, pairs, lengths)
        stored[name] = best_overall
        b, oi, xs = best_overall
        # exact verification of the best segment
        _, i, j, m, A, dlogx = b
        vec, y = run_segment(xs[i], m, eps)
        C, A2 = segment_C(vec)
        assert A2 == A and y == xs[j]
        assert (1 << A) * y - 3 ** m * xs[i] == eps * C
        print(f"  {name}: median orbit length {sorted(lengths)[len(lengths)//2]}, "
              f"bounded-endpoint segments m>=30: {tot_count}")
        print(f"    best |A-m*alpha| = {b[0]:.6f} at m={m}, A={A}, "
              f"log2(y/x)={dlogx:+.6f}, x~2^{xs[i].bit_length()}, "
              f"sign(3^m-2^A)={(3**m>2**A)-(3**m<2**A):+d} (exact identity verified)")
        for thr in (30, 60, 100):
            frac = growth[thr] / pairs[thr] if pairs[thr] else float('nan')
            print(f"    growth segments (A<m*alpha) m>={thr}: "
                  f"{growth[thr]}/{pairs[thr]} = {frac:.4f}")

    # iid geometric control, lengths matched to 3n+1 orbit lengths
    lengths = results["3n+1"][4]
    tot_count = 0
    best_overall = None
    growth = {30: 0, 60: 0, 100: 0}
    pairs = {30: 0, 60: 0, 100: 0}
    for oi, n in enumerate(lengths):
        avec = iid_exponents(n)
        prefixA = [0]
        for a in avec:
            prefixA.append(prefixA[-1] + a)
        # synthetic log-height: start 192, drift alpha-a_i (eps=0 model)
        logx = [192.0]
        for a in avec:
            logx.append(logx[-1] + ALPHA - a)
        count, best, g, tp = segment_search(prefixA, logx)
        tot_count += count
        for thr in growth:
            growth[thr] += g[thr]
            pairs[thr] += tp[thr]
        if best and (best_overall is None or best[0] < best_overall[0]):
            best_overall = best
    print(f"  iid geometric: bounded-endpoint segments m>=30: {tot_count}")
    print(f"    best |A-m*alpha| = {best_overall[0]:.6f} at m={best_overall[3]}, "
          f"A={best_overall[4]}, log2(y/x)={best_overall[5]:+.6f}")
    for thr in (30, 60, 100):
        frac = growth[thr] / pairs[thr] if pairs[thr] else float('nan')
        print(f"    growth segments (A<m*alpha) m>={thr}: "
              f"{growth[thr]}/{pairs[thr]} = {frac:.4f}")


def residue_repeats_and_agreement(n_orbits=200, bits=192):
    """First repeat distance mod 2^12 / mod 7 / mod 1000 in 3n+1 orbits;
    future-exponent agreement horizon after a mod-2^k repeat."""
    print("[search] first residue repeats in 3n+1 orbits (200 starts, 192-bit):")
    starts = [rng.getrandbits(bits) | (1 << (bits - 1)) | 1 for _ in range(n_orbits)]
    for M in (1 << 12, 7, 1000):
        dists, ratios = [], []
        for x0 in starts:
            xs, avec = orbit(x0, +1)
            seen = {}
            prefixA = [0]
            for a in avec:
                prefixA.append(prefixA[-1] + a)
            for j, x in enumerate(xs):
                r = x % M
                if r in seen:
                    i = seen[r]
                    dists.append(j - i)
                    ratios.append((prefixA[j] - prefixA[i]) / (j - i))
                    break
                seen[r] = j
        dists.sort()
        ratios.sort()
        med = lambda v: v[len(v) // 2]
        print(f"  mod {M}: repeats found {len(dists)}/{n_orbits}, "
              f"median distance m={med(dists)}, median A/m={med(ratios):.3f} "
              f"(alpha={ALPHA:.3f}, iid mean=2)")
    # agreement horizon: pairs x==y mod 2^k in one long orbit, compare futures
    k = 12
    agree_cumA = []
    for x0 in starts[:50]:
        xs, avec = orbit(x0, +1)
        seen = {}
        for j, x in enumerate(xs):
            r = x % (1 << k)
            if r in seen:
                i = seen[r]
                # compare exponent futures from i and j
                cum = 0
                s = 0
                while (i + s < len(avec) and j + s < len(avec)
                       and avec[i + s] == avec[j + s]):
                    cum += avec[i + s]
                    s += 1
                agree_cumA.append((s, cum))
                break
            seen[r] = j
    steps = sorted(s for s, _ in agree_cumA)
    cums = sorted(c for _, c in agree_cumA)
    print(f"  mod 2^{k} repeat -> future exponents agree for median "
          f"{steps[len(steps)//2]} steps, cumulative A median {cums[len(cums)//2]} "
          f"(guaranteed while cumulative A <= {k-1}); segment distance is typically "
          f"much larger than this horizon")


def record_maxima_segments():
    """Successive record-maxima segments in orbits from small starts."""
    print("[search] record-maxima segments, odd starts < 2^18, orbit to 1:")
    segs = []
    for x0 in range(3, 1 << 18, 2):
        xs, avec = [], []
        x = x0
        while x != 1:
            xs.append(x)
            y = 3 * x + 1
            a = v2(y)
            avec.append(a)
            x = y >> a
        xs.append(1)
        rec_idx = [0]
        for i in range(1, len(xs)):
            if xs[i] > xs[rec_idx[-1]]:
                rec_idx.append(i)
        prefixA = [0]
        for a in avec:
            prefixA.append(prefixA[-1] + a)
        for u, w in zip(rec_idx, rec_idx[1:]):
            m = w - u
            A = prefixA[w] - prefixA[u]
            segs.append((m, A, xs[u], xs[w]))
    long_segs = [s for s in segs if s[0] >= 20]
    defects = [s[0] * ALPHA - s[1] for s in long_segs]
    ratios = [math.log2(s[3] / s[2]) for s in long_segs]
    print(f"  total inter-record segments {len(segs)}, with m>=20: {len(long_segs)}")
    if long_segs:
        print(f"  m>=20: max m={max(s[0] for s in long_segs)}, "
              f"defect m*alpha-A in [{min(defects):.3f},{max(defects):.3f}], "
              f"log2(R_next/R) in [{min(ratios):.4f},{max(ratios):.4f}] "
              f"(theory: ratio<=log2(3/2)={math.log2(1.5):.4f}, "
              f"defect = log2 ratio - eps, eps>0)")
        # exact check of ratio bound on all segments: 2*R_next <= 3*R+1
        assert all(2 * s[3] <= 3 * s[2] + 1 for s in segs)
        print("  exact: 2*R_next <= 3*R+1 for every inter-record segment")


if __name__ == "__main__":
    check_mod2k_repeat_never_forbidden()
    check_modM_forbidden_and_allowed()
    check_extreme_segments_repeat_modM()
    check_near_critical_segments()
    check_tail_minimum_segment()
    run_orbit_experiment()
    residue_repeats_and_agreement()
    record_maxima_segments()
    print("ALL CHECKS PASSED")
