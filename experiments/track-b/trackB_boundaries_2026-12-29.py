#!/usr/bin/env python3
"""
Track B (29 Dec 2026, late afternoon): boundaries between behavior regions.

T(x) = (3x+1)/2^{a(x)}, a(x)=v2(3x+1), x odd.
For a segment of s accelerated steps with exponents a_0..a_{s-1}, A=sum a_i,
    T^s(x) = (3^s x + C)/2^A,  C = sum_j 3^{s-1-j} 2^{S_j}, S_j=a_0+...+a_{j-1}.
Coefficient descent at step s: 2^A > 3^s, i.e. A >= A0(s)=floor(s*log2 3)+1.
E_s = {odd x: A_s >= A0(s)}          (coefficient region, periodic)
D_s = {odd x>1: T^s(x) < x}          (exact-endpoint descent region)
G_s = {odd x: A_j >= A0(j) for some j<=s}   (coefficient first crossing <=s)
F_s = {odd x>1: T^j(x) < x for some j<=s}   (actual first descent <=s)
tau(x) = first j with T^j(x) < x (first-descent / stopping time, accelerated).

Sections:
 1. Exact densities of E_s, G_s (DP over iid geometric exponents) + bound X_s.
 2. Exhaustive exception check D_s vs E_s and F_s vs G_s for odd x <= 5.2e6,
    s <= 30 (covers the proved threshold bound X_s for all s<=30).
 3. Region map over odd x in [3, 2^22): tau, peak ratio, v2(x+1), log2 bin,
    x mod 9, x mod 16.
 4. Lift / scaling families (counterexamples to naive boundaries).
 5. Survival-set (never coefficient-descend) branching + dimension estimate.
All integer arithmetic exact (numpy int64, values checked to stay in range).
"""
import math
from fractions import Fraction
from collections import Counter, defaultdict

import numpy as np

ALPHA = math.log2(3.0)


def A0(s):
    return math.floor(s * ALPHA) + 1


def bound_X(s):
    """Proved threshold: odd x > X_s and A_s>=A0(s)  ==>  T^s(x)<x.
    Uses C/2^A <= (3/2)^s - 1 (see report)."""
    return ((1.5) ** s - 1.0) / (1.0 - 3.0 ** s / 2.0 ** A0(s))


def step(y):
    v = 3 * y + 1
    a = (v & -v).bit_length() - 1
    return v >> a, a


def trajectory(x, max_steps=10000):
    """Return list of (s, A_s, T^s(x)) until T^s(x)==1 or max_steps."""
    y, A, out = x, 0, []
    for s in range(1, max_steps + 1):
        y, a = step(y)
        A += a
        out.append((s, A, y))
        if y == 1:
            break
    return out


def tau_and_peak(x):
    y, peak = x, 1.0
    for s in range(1, 100000):
        y, a = step(y)
        peak = max(peak, y / x)
        if y < x:
            return s, peak
    raise RuntimeError(x)


# ---------------------------------------------------------------- section 1
print("=" * 78)
print("1. EXACT DENSITIES (among odd x) AND THRESHOLD BOUND X_s")
print("   E_s density = 1 - sum_{A=s}^{A0-1} C(A-1,s-1) 2^{-A}")
print("   G_s density = 1 - P(no coefficient crossing in first s steps), DP")
print(f"{'s':>3} {'A0':>3} {'modulus':>10} {'dens E_s':>10} {'dens G_s':>10} "
      f"{'surv G':>10} {'X_s bound':>12}")
surv_dist = {0: Fraction(1)}   # distribution of A_j over surviving paths
cum_cross = Fraction(0)
densities = {}
for s in range(1, 21):
    a0 = A0(s)
    # E_s exact density
    below = sum(Fraction(math.comb(A - 1, s - 1), 2 ** A)
                for A in range(s, a0))
    dens_E = 1 - below
    # G_s: one DP step from surviving distribution
    nd = defaultdict(Fraction)
    for A, p in surv_dist.items():
        # a = j survives iff A+j < a0 ; larger j crosses (absorbing)
        for j in range(1, a0 - A):
            nd[A + j] += p * Fraction(1, 2 ** j)
        # P(a >= a0-A) = 2^{-(a0-A-1)}
        cum_cross += p * Fraction(1, 2 ** (a0 - A - 1))
    surv_dist = dict(nd)
    dens_G = cum_cross
    densities[s] = (dens_E, dens_G)
    print(f"{s:>3} {a0:>3} {'2^'+str(a0):>10} {float(dens_E):>10.6f} "
          f"{float(dens_G):>10.6f} {float(1-dens_G):>10.6f} {bound_X(s):>12.1f}")
print("exact fractions: dens E_1 =", densities[1][0], " E_2 =", densities[2][0],
      " E_3 =", densities[3][0], " E_5 =", densities[5][0])
print("exact fractions: dens G_1 =", densities[1][1], " G_2 =", densities[2][1],
      " G_3 =", densities[3][1], " G_5 =", densities[5][1])
surv = [float(1 - densities[s][1]) for s in range(1, 21)]
print("survival ratios surv(s+1)/surv(s), s=10..19:",
      [round(surv[i + 1] / surv[i], 4) for i in range(9, 19)])
print("max X_s for s<=30:", max(bound_X(s) for s in range(1, 31)),
      "at s =", max(range(1, 31), key=bound_X))

# ---------------------------------------------------------------- section 2
print()
print("=" * 78)
print("2. EXCEPTIONS D_s vs E_s, F_s vs G_s: odd x in [3, 5_200_000], s<=30")
print("   (5.2e6 > max_{s<=30} X_s, so this + bound settles s<=30 exactly)")
N_EXC = 5_200_000
x0 = np.arange(3, N_EXC + 1, 2, dtype=np.int64)
y = x0.copy()
A = np.zeros_like(x0)
descended = np.zeros(len(x0), dtype=bool)     # actual first descent seen
crossed = np.zeros(len(x0), dtype=bool)       # coefficient crossing seen
tau_arr = np.zeros(len(x0), dtype=np.int64)
ctau_arr = np.zeros(len(x0), dtype=np.int64)
exc_D = {}
for s in range(1, 31):
    v = 3 * y + 1
    low = v & -v
    a = np.log2(low.astype(np.float64)).astype(np.int64)  # exact: powers of 2
    A = A + a
    y = v >> a
    assert y.max() < 2 ** 62
    a0 = A0(s)
    coeff = A >= a0
    actual = y < x0
    bad = coeff != actual
    if bad.any():
        xs = x0[bad]
        exc_D[s] = (int(bad.sum()), xs[:8].tolist(),
                    y[bad][:8].tolist(), A[bad][:8].tolist())
    new_desc = actual & ~descended
    tau_arr[new_desc] = s
    descended |= actual
    new_cross = coeff & ~crossed
    ctau_arr[new_cross] = s
    crossed |= coeff
for s in range(1, 31):
    if s in exc_D:
        cnt, xs, ys, As = exc_D[s]
        print(f"  s={s:>2} A0={A0(s):>2} X_s={bound_X(s):>10.1f}  "
              f"D_s != E_s exceptions: {cnt}, smallest x={xs}, "
              f"T^s(x)={ys}, A={As}")
    else:
        print(f"  s={s:>2} A0={A0(s):>2} X_s={bound_X(s):>10.1f}  "
              f"D_s = E_s on all odd x in [3,{N_EXC}]")
both = (tau_arr > 0) & (ctau_arr > 0)
print(f"first descent <=30: {int((tau_arr>0).sum())} of {len(x0)} odd x; "
      f"coefficient crossing <=30: {int((ctau_arr>0).sum())}")
print(f"tau != coefficient-crossing time among x with both <=30: "
      f"{int((both & (tau_arr != ctau_arr)).sum())}  (Terras CST check in range)")
print(f"x with crossing <=30 but no descent <=30: "
      f"{int((crossed & ~descended).sum())}; "
      f"descent <=30 but no crossing <=30: {int((descended & ~crossed).sum())}")

# the two exceptional s values in detail
for x in (165, 313):
    tr = trajectory(x)
    print(f"x={x}: " + ", ".join(f"s={s}:A={A},y={yy}" for s, A, yy in tr
                                  if yy >= x or s in (17, 29, 41)))

# further endpoint exceptions beyond s=30 (found by search, verified here):
for x, s in ((313, 41), (1071, 46)):
    tr = dict((ss, (A, yy)) for ss, A, yy in trajectory(x))
    A, yy = tr[s]
    print(f"endpoint exception x={x} s={s}: A={A} A0={A0(s)} T^s(x)={yy} >= x")
    assert A >= A0(s) and yy >= x

# ---------------------------------------------------------------- section 3
print()
print("=" * 78)
print("3. REGION MAP: odd x in [3, 2^22)")
N_MAP = 1 << 22
xs = np.arange(3, N_MAP, 2, dtype=np.int64)
y = xs.copy()
peak = np.ones(len(xs), dtype=np.float64)
tau = np.zeros(len(xs), dtype=np.int64)
active = np.ones(len(xs), dtype=bool)
for s in range(1, 1000):
    idx = np.where(active)[0]
    if len(idx) == 0:
        break
    v = 3 * y[idx] + 1
    a = np.log2((v & -v).astype(np.float64)).astype(np.int64)
    y[idx] = v >> a
    peak[idx] = np.maximum(peak[idx], y[idx] / xs[idx])
    done = y[idx] < xs[idx]
    tau[idx[done]] = s
    active[idx[done]] = False
assert (tau > 0).all(), "some x in range did not descend"
print(f"count odd x: {len(xs)}; all descended; max tau={tau.max()} "
      f"at x={xs[tau.argmax()]}; max peak ratio={peak.max():.2f} "
      f"at x={xs[peak.argmax()]}")
print("tau distribution (first 12):",
      {t: int((tau == t).sum()) for t in range(1, 13)})
print("P(tau=1)=%.6f  P(tau<=2)=%.6f  P(tau<=5)=%.6f  P(tau>=10)=%.6f  "
      "P(tau>=20)=%.6f" % ((tau == 1).mean(), (tau <= 2).mean(),
                           (tau <= 5).mean(), (tau >= 10).mean(),
                           (tau >= 20).mean()))
print("density predictions: G_1=%.6f G_2=%.6f G_5=%.6f surv9=%.6f surv19=%.6f"
      % (float(densities[1][1]), float(densities[2][1]),
         float(densities[5][1]), float(1 - densities[9][1]),
         float(1 - densities[19][1])))
for R in (1.5, 2, 5, 10, 50):
    print(f"P(peak ratio > {R}) = {(peak > R).mean():.6f}")

v2 = np.array([((int(x) + 1) & -(int(x) + 1)).bit_length() - 1 for x in xs],
              dtype=np.int64)
print("\nby v2(x+1)  [run length t=v2-1; tau=1 iff v2=1]:")
print(f"{'v2':>3} {'count':>9} {'frac':>8} {'mean tau':>9} {'P(tau>=10)':>11} "
      f"{'P(peak>10)':>11} {'mean peak':>10}")
for vv in range(1, 13):
    m = v2 == vv
    if m.sum() == 0:
        continue
    print(f"{vv:>3} {int(m.sum()):>9} {m.mean():>8.5f} {tau[m].mean():>9.3f} "
          f"{(tau[m] >= 10).mean():>11.5f} {(peak[m] > 10).mean():>11.5f} "
          f"{peak[m].mean():>10.3f}")

print("\nby log2 x bin [2^b, 2^(b+1)):")
print(f"{'b':>3} {'count':>9} {'P(tau=1)':>9} {'P(tau>=10)':>11} "
      f"{'P(peak>10)':>11} {'mean tau':>9}")
log2bin = np.floor(np.log2(xs.astype(np.float64))).astype(np.int64)
for b in range(2, 22, 3):
    m = log2bin == b
    print(f"{b:>3} {int(m.sum()):>9} {(tau[m] == 1).mean():>9.5f} "
          f"{(tau[m] >= 10).mean():>11.5f} {(peak[m] > 10).mean():>11.5f} "
          f"{tau[m].mean():>9.3f}")

print("\nby x mod 9:")
for r in range(9):
    m = xs % 9 == r
    if m.sum():
        print(f"  r={r} count={int(m.sum()):>8} P(tau=1)={(tau[m]==1).mean():.5f} "
              f"P(tau>=10)={(tau[m]>=10).mean():.5f} "
              f"P(peak>10)={(peak[m]>10).mean():.5f} mean tau={tau[m].mean():.3f}")

print("\nby x mod 16 (E_2 classes are those with A_2>=4):")
for r in range(1, 16, 2):
    m = xs % 16 == r
    # min A_2 over lifts mod 256 (A_2>=4 for all lifts iff class in E_2)
    minA2 = min(sum(a for _, a in [step(x), step(step(x)[0])])
                for x in range(r, 256, 16) if x > 1)
    print(f"  r={r:>2} minA_2={minA2} P(tau<=2)={(tau[m]<=2).mean():.5f} "
          f"P(tau>=10)={(tau[m]>=10).mean():.5f} mean tau={tau[m].mean():.3f}")

# ---------------------------------------------------------------- section 4
print()
print("=" * 78)
print("4. LIFT / SCALING FAMILIES (naive-boundary counterexamples)")

# 4a. Lifts of 27: x_m = 27 + 2^60 m preserves first 37 exponents (A_37=59),
#     v2(x+1)=2, tau=37, peak ratio -> max_j 3^j/2^{A_j}.
tr27 = trajectory(27)
A_cum, Rmax = 0, 0.0
y27 = 27
for s in range(1, 38):
    y27, a = step(y27)
    A_cum += a
    Rmax = max(Rmax, 3.0 ** s / 2.0 ** A_cum)
print(f"27: tau={tau_and_peak(27)[0]}, peak ratio={tau_and_peak(27)[1]:.4f}, "
      f"max coefficient R_j (j<=37)={Rmax:.4f}, A_37={A_cum}")
for m in (1, 10, 1000):
    xm = 27 + (1 << 60) * m
    t, pk = tau_and_peak(xm)
    print(f"  lift m={m}: log2 x={math.log2(xm):.1f} v2(x+1)="
          f"{((xm+1)&-(xm+1)).bit_length()-1} tau={t} peak ratio={pk:.4f}")
# same lifts hitting every residue mod 9 (step 2^60 coprime to 9)
seen = {}
for m in range(1, 200):
    xm = 27 + (1 << 60) * m
    seen.setdefault(xm % 9, xm)
print("  lifts of 27 with tau=37 in each mod-9 class:",
      {r: tau_and_peak(v)[0] for r, v in sorted(seen.items())})

# 4b. Mersenne run: x=2^{t+1}-1, v2=t+1, peak=(2*3^t-1)/x after t steps.
for t in (5, 10, 20):
    x = (1 << (t + 1)) - 1
    tt, pk = tau_and_peak(x)
    print(f"  Mersenne t={t}: x={x} v2={t+1} tau={tt} peak ratio={pk:.3f} "
          f"(3/2)^t={(1.5)**t:.3f}")

# 4c. phi(x)=4x+1: T(phi(x))=T(x), always immediate descent.
for k in (1, 5, 20):
    xk = 27
    for _ in range(k):
        xk = 4 * xk + 1
    print(f"  phi^{k}(27): log2 x={math.log2(xk):.1f} T(x)={step(xk)[0]} "
          f"tau={tau_and_peak(xk)[0]}")

# 4d. Exception 165 at s=17 is isolated in its cylinder mod 2^28:
#     x_m=165+2^28 m, T^17(x_m)=167+3^17 m < x_m for all m>=1.
for m in (0, 1, 2):
    xm = 165 + (1 << 28) * m
    y17 = xm
    for _ in range(17):
        y17, _ = step(y17)
    print(f"  165-lift m={m}: x={xm} T^17(x)={y17} descends={y17 < xm}")

# 4e. Every class mod 16 contains small-tau and large-tau examples (search).
print("  mod-16 classes: decided (tau<=2 forced) vs undecided (tau>=15 occurs):")
for r in range(1, 16, 2):
    m = xs % 16 == r
    big = xs[m & (tau >= 15)]
    small = xs[m & (tau <= 2)]
    print(f"    r={r:>2}: tau<=2 e.g. x={int(small[0]) if len(small) else None}, "
          f"tau>=15 count={len(big)} e.g. x={int(big[0]) if len(big) else None}")

# ---------------------------------------------------------------- section 5
print()
print("=" * 78)
print("5. SURVIVAL SET S = {x in Z_2 odd: A_j <= j*log2(3) for all j}")
print("   Branching blocks (1,2)/(2,1) after an initial a=1 keep deficit")
print("   d_j=A_j-j*alpha <= -0.17 forever: check worst case over 2^12 block")
print("   choices (first 12 blocks):")
worst = -1e9
for bits in range(1 << 12):
    A_cum, s_cum = 1, 1          # initial a=1
    worst = max(worst, A_cum - s_cum * ALPHA)
    for i in range(12):
        block = (1, 2) if (bits >> i) & 1 else (2, 1)
        for a in block:
            A_cum += a
            s_cum += 1
            worst = max(worst, A_cum - s_cum * ALPHA)
print(f"   max deficit d_j over all block choices, j<=25: {worst:.4f} (<0)")
print("   => uncountable Cantor subset, Hausdorff dim >= log2/log(2^3)=1/3")
print("   (each block: 2 choices, cylinder diameter shrinks by 2^{-3}).")

# Pressure / dimension estimate: W_s(d)=sum_{surviving vectors, len s} 2^{-d(A+1)}
# root W_s(d)=1 estimates dim_H S.  DP over A with float counts (log-scaled).
def pressure_root(s_target):
    # dp[A] = count of surviving vectors of current length with sum A
    dp = {0: 1.0}
    for s in range(1, s_target + 1):
        cap = math.floor(s * ALPHA)
        nd = defaultdict(float)
        for A, c in dp.items():
            for a in range(1, cap - A + 1):
                nd[A + a] += c
        # rescale to avoid overflow
        mx = max(nd.values())
        dp = {A: c / mx for A, c in nd.items()}
        log_scale = math.log(mx) if s == 1 else log_scale + math.log(mx)
    # W(d) = exp(log_scale) * sum_A dp[A] 2^{-d(A+1)} ; solve W=1 by bisection
    def logW(d):
        return log_scale + math.log(sum(c * 2.0 ** (-d * (A + 1))
                                        for A, c in dp.items()))
    lo, hi = 0.0, 1.5
    for _ in range(80):
        mid = (lo + hi) / 2
        if logW(mid) > 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2

for s_t in (20, 40, 80, 160):
    print(f"   pressure root estimate at length s={s_t}: "
          f"dim ~ {pressure_root(s_t):.4f}  (numerical estimate only)")

print()
print("ALL CHECKS DONE")
