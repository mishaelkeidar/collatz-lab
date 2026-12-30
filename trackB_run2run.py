#!/usr/bin/env python3
"""
Track B, 2026-12-29 morning: run-to-run transition.

Phase decomposition of an odd start x (accelerated Collatz map):
  t  = L(x) = v2(x+1)-1          (number of initial a_i=1 steps)
  x+1 = 2^(t+1) * u, u odd
  s  = v2(3^(t+1)*u - 1) >= 1,   a_t = s+1 (terminating exponent)
  y  = (3^(t+1)*u - 1) / 2^s     (odd value after run + terminating step)
A "two-run block" applies this phase twice: x -> y -> y2, with parameters
(t,s) then (t2,s2), t2 = L(y).  Total accelerated steps m = t+t2+2,
total divisions A = t+t2+s+s2+2, and y2 = (3^m x + C)/2^A with C > 0.

Checks / statistics:
  1. Exact formulas for y+1 and L(y) verified for all odd x <= 10^6.
  2. Joint empirical distribution of (t, a_t, L_next) and one-/two-run
     descent rates for odd starts <= 10^7, vs 2-adic density predictions.
  3. Residue classes mod 2^k, k=2..20: how many odd classes have their
     two-run parameters exactly determined by k bits (iff A < k) and
     certify descent for large x in the class (2^A > 3^m); comparison
     with the journal's unlimited-steps residue-descent experiment
     (odd residues only).
"""
from collections import Counter, defaultdict
from math import log2

POW3 = [3 ** i for i in range(128)]


def v2(n):
    return (n & -n).bit_length() - 1


def phase(x):
    """Return (t, u, s, y): run length, odd part, s=a_t-1, next odd value."""
    t = v2(x + 1) - 1
    u = (x + 1) >> (t + 1)
    w = POW3[t + 1] * u - 1
    s = v2(w)
    return t, u, s, w >> s


def phase_C(t):
    """Affine constant of one phase: y = (3^(t+1) x + C(t)) / 2^(t+s+1)."""
    return POW3[t + 1] - (1 << (t + 1))


# ----------------------------------------------------------------------
# 1+2. Verification up to 10^6, statistics up to 10^7 (odd starts)
# ----------------------------------------------------------------------
N_VERIFY = 1_000_000
N_STATS = 10_000_000

one = Counter()          # below / equal / above after one phase
two = Counter()          # below / equal / above after two phases
t_hist = Counter()
a_hist = Counter()
lnext_hist = Counter()
joint = Counter()        # (t, a, L_next capped at 4)
two_below_by_t = defaultdict(lambda: [0, 0])   # t -> [below, total]
one_below_by_t = defaultdict(lambda: [0, 0])
examples_same_ta = {}    # (t,a) -> {L_next: example x}

for x in range(1, N_STATS + 1, 2):
    t, u, s, y = phase(x)
    a = s + 1
    t2, u2, s2, y2 = phase(y)
    lnext = t2

    if x <= N_VERIFY:
        # y+1 = (3^(t+1) u + 2^s - 1) / 2^s, hence
        # L(y) = v2(3^(t+1) u + 2^s - 1) - s - 1.
        num = POW3[t + 1] * u + (1 << s) - 1
        assert num == (y + 1) << s
        assert v2(num) - s - 1 == lnext, (x, t, s, lnext)
        # L_next >= r  <=>  3^(t+1) u == 1 - 2^s (mod 2^(s+r+1)), r>=1
        for r in range(1, 7):
            lhs = (lnext >= r)
            rhs = (POW3[t + 1] * u - (1 - (1 << s))) % (1 << (s + r + 1)) == 0
            assert lhs == rhs, (x, r)
        # Affine form of the two-run block, C > 0.
        m = t + t2 + 2
        A = t + t2 + s + s2 + 2
        C = POW3[t2 + 1] * phase_C(t) + (1 << (t + s + 1)) * phase_C(t2)
        assert C > 0
        assert (POW3[m] * x + C) == (y2 << A), x
        # Descent dichotomy: 2^A <= 3^m => y2 > x always;
        # 2^A > 3^m => y2 < x iff x > C / (2^A - 3^m).
        if (1 << A) <= POW3[m]:
            assert y2 > x, x
        else:
            assert (y2 < x) == (x * ((1 << A) - POW3[m]) > C), x

    one['below' if y < x else 'equal' if y == x else 'above'] += 1
    two['below' if y2 < x else 'equal' if y2 == x else 'above'] += 1
    t_hist[t] += 1
    a_hist[a] += 1
    lnext_hist[lnext] += 1
    joint[(t, a, min(lnext, 4))] += 1
    one_below_by_t[t][1] += 1
    two_below_by_t[t][1] += 1
    if y < x:
        one_below_by_t[t][0] += 1
    if y2 < x:
        two_below_by_t[t][0] += 1
    if (t, a) in ((1, 2), (0, 2)) and lnext <= 3:
        examples_same_ta.setdefault((t, a), {}).setdefault(lnext, x)

total = N_STATS // 2
print(f"odd starts <= {N_STATS:,}: {total:,} "
      f"(exact formulas asserted for odd x <= {N_VERIFY:,})")
for name, c in (("one run + terminating step", one),
                ("two runs + terminating steps", two)):
    print(f"{name}: below={c['below']:,} ({c['below']/total:.6f}) "
          f"equal={c['equal']} above={c['above']:,} "
          f"({c['above']/total:.6f})")
print("excluding x=1 (the only equality case expected): "
      f"one-run below rate {(one['below'])/(total-1):.6f}, "
      f"two-run below rate {(two['below'])/(total-1):.6f}")

print("\nt histogram (t: count, frac, predicted 2^-(t+1)):")
for t in sorted(t_hist)[:10]:
    print(f"  t={t:2d} {t_hist[t]:9,} {t_hist[t]/total:.6f} "
          f"pred {2.0**-(t+1):.6f}")
print("a_t histogram (a: count, frac, predicted 2^-(a-1)):")
for a in sorted(a_hist)[:8]:
    print(f"  a={a:2d} {a_hist[a]:9,} {a_hist[a]/total:.6f} "
          f"pred {2.0**-(a-1):.6f}")
print("L_next histogram (r: count, frac, predicted 2^-(r+1)):")
for r in sorted(lnext_hist)[:10]:
    print(f"  r={r:2d} {lnext_hist[r]:9,} {lnext_hist[r]/total:.6f} "
          f"pred {2.0**-(r+1):.6f}")
print(f"max t={max(t_hist)}, max a_t={max(a_hist)}, "
      f"max L_next={max(lnext_hist)}")

print("\nconditional L_next distribution given (t,a), "
      "P(L_next=r) for r=0,1,2,3,>=4; predicted .5,.25,.125,.0625,.0625:")
for t in range(0, 5):
    for a in range(2, 6):
        n = sum(joint[(t, a, r)] for r in range(5))
        if n >= 2000:
            fr = [joint[(t, a, r)] / n for r in range(5)]
            print(f"  t={t} a={a} n={n:8,} " +
                  " ".join(f"{f:.4f}" for f in fr))

print("\ndescent rate by initial run length t (one run / two runs):")
for t in sorted(two_below_by_t):
    b1, n1 = one_below_by_t[t]
    b2, n2 = two_below_by_t[t]
    if n2 >= 100:
        print(f"  t={t:2d} n={n2:9,} one={b1/n1:.4f} two={b2/n2:.4f}")

print("\nsame (t,a), different L_next (examples x):")
for key in sorted(examples_same_ta):
    print(f"  (t,a)={key}: {dict(sorted(examples_same_ta[key].items()))}")

# ----------------------------------------------------------------------
# 2-adic density predictions.
# P(t)=2^-(t+1), P(s)=2^-s (s>=1), and (t,s,t2,s2) are independent in
# 2-adic density; descent for large x in a parameter class iff 2^A>3^m.
# ----------------------------------------------------------------------
def phase_dist(tmax=40, smax=40):
    """{(m,A): prob} for one phase, m=t+1, A=t+s+1."""
    d = {}
    for t in range(tmax + 1):
        for s in range(1, smax + 1):
            d[(t + 1, t + s + 1)] = d.get((t + 1, t + s + 1), 0.0) \
                + 2.0 ** (-(t + 1)) * 2.0 ** (-s)
    return d


pd = phase_dist()
pred_one = sum(p for (m, A), p in pd.items() if (1 << A) > 3 ** m)
pred_two = 0.0
for (m1, A1), p1 in pd.items():
    for (m2, A2), p2 in pd.items():
        if (1 << (A1 + A2)) > 3 ** (m1 + m2):
            pred_two += p1 * p2
print(f"\npredicted 2-adic density of exponent-descent 2^A>3^m: "
      f"one run {pred_one:.6f}, two runs {pred_two:.6f}")
print(f"predicted non-descent density (plateau): one {1-pred_one:.6f}, "
      f"two {1-pred_two:.6f}")

# ----------------------------------------------------------------------
# 3. Residue classes mod 2^k (odd residues), k=2..20.
# Two-run parameters are exactly determined by the residue iff A < k
# (tuple <-> one class mod 2^(A+1)).  Covered = determined + 2^A > 3^m.
# Old experiment (odd residues): unlimited steps, covered iff at some
# unaccelerated point with d<=k divisions, 3^(odd steps) < 2^d.
# ----------------------------------------------------------------------
def old_covered_odd(r, k):
    """Journal's residue-descent criterion, odd representative r mod 2^k."""
    x, m, A = r, 0, 0
    while True:
        t, u, s, y = phase(x)
        # run steps multiply 3^m/2^A by 3/2 each: cannot newly cover;
        # but they consume divisions.
        m += t
        A += t
        if A >= k:
            return False
        m += 1  # terminating odd step, then s+1 divisions
        for _ in range(s + 1):
            A += 1
            if A > k:
                return False
            if POW3[m] < (1 << A):
                return True
            if A == k:
                return False
        x = y


print("\nresidue classes mod 2^k, odd residues only:")
print(" k   odd_classes  covered2  determ_nondesc  undetermined(A>=k)  "
      "uncovered2   old_uncovered")
for k in range(2, 21):
    covered = det_nondesc = undet = old_unc = 0
    n_odd = 1 << (k - 1)
    for r in range(1, 1 << k, 2):
        t, u, s, y = phase(r)
        t2, u2, s2, y2 = phase(y)
        m = t + t2 + 2
        A = t + t2 + s + s2 + 2
        if A >= k:
            undet += 1
        elif (1 << A) > POW3[m]:
            covered += 1
        else:
            det_nondesc += 1
        if not old_covered_odd(r, k):
            old_unc += 1
    unc = det_nondesc + undet
    print(f"{k:2d} {n_odd:12,} {covered/n_odd:9.4%} "
          f"{det_nondesc/n_odd:14.4%} {undet/n_odd:17.4%} "
          f"{unc/n_odd:11.4%} {old_unc/n_odd:13.4%}"
          f"   (counts covered={covered:,} det_nondesc={det_nondesc:,} "
          f"undet={undet:,}, old_unc={old_unc:,})")

# Sanity: old criterion vs brute unaccelerated simulation, small k.
def old_covered_brute(r, k):
    a = d = b = 0
    for _ in range(500):
        if d >= k:
            break
        is_odd = ((POW3[a] * r + b) >> d) % 2
        if is_odd:
            b = 3 * b + (1 << d)
            a += 1
        else:
            d += 1
        if d > 0 and POW3[a] < (1 << d):
            return True
    return False


for k in range(2, 11):
    for r in range(1, 1 << k, 2):
        assert old_covered_odd(r, k) == old_covered_brute(r, k), (r, k)
print("\nold-criterion phase implementation matches brute force for k<=10")
print(f"log2(3)={log2(3):.6f}")

# ----------------------------------------------------------------------
# 4. Model prediction only: exponent-descent density for a block of
# n phases, from the independent phase-parameter distribution
# (FFT convolution over (m,A); t,s truncated at 40, tail < 2^-39).
# ----------------------------------------------------------------------
import numpy as np

P = np.zeros((64, 128))
for t in range(41):
    for s in range(1, 41):
        P[t + 1, t + s + 1] += 2.0 ** (-(t + 1) - s)
dist = np.zeros((64, 128))
dist[0, 0] = 1.0
print("\npredicted exponent-descent density by number of phases n:")
for n in range(1, 11):
    size = (512, 1024)
    dist = np.fft.irfft2(np.fft.rfft2(dist, size) * np.fft.rfft2(P, size),
                         size)
    dist = np.maximum(dist, 0.0)
    pred = sum(dist[m, int(np.floor(m * log2(3))) + 1:].sum()
               for m in range(512))
    print(f"  n={n:2d} descent density {pred:.6f}  "
          f"non-descent {1 - pred:.6f}")
