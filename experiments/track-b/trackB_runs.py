"""Track B: runs of a_i=1 in accelerated Collatz map. Verification + stats."""
from math import log2

def v2(n):
    return (n & -n).bit_length() - 1

def T(x):
    y = 3 * x + 1
    a = v2(y)
    return y >> a, a

N = 1_000_000
max_run = -1; argmax_run = []
max_peak = -1; argmax_peak = []
max_ratio = 0.0; argmax_ratio = None
run_hist = {}
drop_counts = {}   # t -> [drop_below, equal, above] after maximal run + ending step
a_end_hist = {}    # t -> {a: count}
checked = 0
for x in range(1, N + 1, 2):
    checked += 1
    # simulate initial run of a=1
    y, t = x, 0
    while True:
        y2, a = T(y)
        if a == 1:
            y, t = y2, t + 1
        else:
            a_end, y_next = a, y2
            break
    # claims
    assert t == v2(x + 1) - 1, (x, t)
    assert y + 1 == 3**t * (x + 1) // 2**t and 3**t * (x + 1) % 2**t == 0, x
    u = (x + 1) >> (t + 1)
    assert u % 2 == 1 and x == 2**(t + 1) * u - 1
    assert y == 2 * 3**t * u - 1, x
    assert a_end == 1 + v2(3**(t + 1) * u - 1) >= 2, x
    assert y_next == (3**(t + 1) * u - 1) >> (a_end - 1), x
    # exact drop criterion: (2^(t+a)-3^(t+1))*u  vs  2^(a-1)-1
    lhs = (2**(t + a_end) - 3**(t + 1)) * u
    rhs = 2**(a_end - 1) - 1
    assert (y_next < x) == (lhs > rhs), x
    assert (y_next == x) == (lhs == rhs), x
    # exponent condition => y_next <= x
    if 2**(t + a_end) > 3**(t + 1):
        assert y_next <= x, x
    else:
        assert y_next > x, x
    # peak bound x_t < (2/3)(x+1)^log2(3)
    assert y < (2/3) * (x + 1) ** log2(3) + 1e-6, x

    run_hist[t] = run_hist.get(t, 0) + 1
    d = drop_counts.setdefault(t, [0, 0, 0])
    d[0 if y_next < x else 1 if y_next == x else 2] += 1
    ah = a_end_hist.setdefault(t, {})
    ah[a_end] = ah.get(a_end, 0) + 1
    if t > max_run:
        max_run, argmax_run = t, [x]
    elif t == max_run:
        argmax_run.append(x)
    if y > max_peak:
        max_peak, argmax_peak = y, [x]
    elif y == max_peak:
        argmax_peak.append(x)
    r = y / x
    if r > max_ratio:
        max_ratio, argmax_ratio = r, (x, t, y)

print(f"odd starts checked: {checked} (1..{N})")
print("run-length histogram (t: count, count/odd_total):")
for t in sorted(run_hist):
    print(f"  t={t:2d}  {run_hist[t]:7d}  {run_hist[t]/checked:.6f}   predicted density among odds 2^-(t+1)={2.0**-(t+1):.6f}")
print(f"max initial run: {max_run} at x={argmax_run}")
print(f"max initial-run peak: {max_peak} at x={argmax_peak}")
print(f"max initial-run peak/start ratio: {max_ratio:.4f} at (x,t,peak)={argmax_ratio}")
print("after maximal run + one ending step: t -> [below, equal, above], frac below")
for t in sorted(drop_counts):
    if sum(drop_counts[t]) >= 30:
        b, e, ab = drop_counts[t]
        print(f"  t={t:2d}  n={b+e+ab:7d}  below={b} equal={e} above={ab}  frac_below={b/(b+e+ab):.4f}")
print("ending a distribution for small t (a:count):")
for t in range(0, 7):
    print(f"  t={t}: {dict(sorted(a_end_hist[t].items())[:8])}")

# Examples table
print("\nexamples: x, v2(x+1), t, run values, a_end, next")
for x in [1, 3, 5, 7, 11, 15, 19, 23, 27, 31, 63, 127]:
    y, vals = x, [x]
    while True:
        y2, a = T(y)
        if a == 1:
            y = y2; vals.append(y)
        else:
            break
    print(f"  x={x:4d} v2(x+1)={v2(x+1)} t={len(vals)-1} vals={vals} a_end={a} next={y2}")

# Mersenne starts x=2^(t+1)-1 (u=1): ending a
print("\nMersenne u=1: t, x, peak, a_end, next, below_start?")
for t in range(0, 13):
    x = 2**(t + 1) - 1
    peak = 2 * 3**t - 1
    a_end = 1 + v2(3**(t + 1) - 1)
    nxt = (3**(t + 1) - 1) >> (a_end - 1)
    print(f"  t={t:2d} x={x:6d} peak={peak:9d} a_end={a_end} next={nxt:9d} below={nxt < x}")

# Abstract equality-case scan: D=2^(t+a)-3^(t+1) in (0, 2^(a-1)-1] ?
# (necessary for y_next==x with u>=1 when exponent condition holds)
hits = []
for t in range(0, 20001):
    # a minimal with 2^(t+a) > 3^(t+1), and a>=2; larger a only increases D faster
    # check a in a small window above minimum (D grows ~2^(t+a), rhs 2^(a-1))
    import math
    a_min = max(2, math.floor((t + 1) * math.log2(3) - t) + 1)
    for a in range(a_min, a_min + 3):
        D = 2**(t + a) - 3**(t + 1)
        if 0 < D <= 2**(a - 1) - 1:
            hits.append((t, a, D, 2**(a - 1) - 1))
print("\nequality-necessary-condition hits t<=20000 (a near min):", hits)

# Full-orbit contrast: starts <= 100000, max peak and longest a=1 run anywhere
M = 100_000
best_peak = (0, None); best_ratio = (0.0, None); best_run_any = (-1, None)
for x in range(1, M + 1, 2):
    y, peak, run, best_run = x, x, 0, 0
    while y != 1:
        y, a = T(y)
        peak = max(peak, y)
        run = run + 1 if a == 1 else 0
        best_run = max(best_run, run)
    if peak > best_peak[0]:
        best_peak = (peak, x)
    if peak / x > best_ratio[0]:
        best_ratio = (peak / x, x)
    if best_run > best_run_any[0]:
        best_run_any = (best_run, x)
print(f"\nfull orbits, odd starts <= {M}: max peak {best_peak}, "
      f"max peak/start {best_ratio[0]:.2f} at x={best_ratio[1]}, "
      f"longest a=1 run anywhere {best_run_any}")
print(f"27: peak bound for single initial run (2/3)*28^log2(3) = {(2/3)*28**log2(3):.1f}")
