#!/usr/bin/env python3
"""
Track A, 30 Dec 2026: infinite continuation conditions for a hypothetical
escaping Collatz orbit (question of Mishal).

Exact arithmetic only for all comparisons involving alpha = log2(3):
    D_m >= 0   <=>   3^m >= 2^{A_m}
    A_m/m <= alpha  <=>  2^{A_m} <= 3^m   (m >= 1)
Floats are used only for printing approximate ratios/sizes.

Accelerated map, sign s = +1 (3x+1) or s = -1 (3x-1), x odd (any sign):
    T_s(x) = (3x + s) / 2^{v2(3x+s)}
"""
from fractions import Fraction
from math import isqrt, log2

# ---------------------------------------------------------------- basics

def step(x, s=+1):
    y = 3 * x + s
    assert y != 0 and y % 2 == 0
    a = (y & -y).bit_length() - 1 if y > 0 else ((-y) & y).bit_length() - 1
    # v2 for possibly negative y: use lowbit of abs
    ay = abs(y)
    a = (ay & -ay).bit_length() - 1
    return y >> a if y > 0 else -((-y) >> a), a

def orbit_until(x, s=+1, max_steps=100000):
    """Return (values, exponents) stopping when a value repeats or hits 1
    for s=+1 positive (1 is the trivial cycle). values[0]=x."""
    vals = [x]
    exps = []
    seen = {x: 0}
    for _ in range(max_steps):
        y, a = step(vals[-1], s)
        exps.append(a)
        vals.append(y)
        if y in seen:
            return vals, exps, seen[y]
        seen[y] = len(vals) - 1
    raise RuntimeError("no repeat within max_steps")

def metrics_to_one(x):
    """s=+1, x>0 odd, assumed to reach 1. Exact metrics."""
    vals = [x]
    exps = []
    while vals[-1] != 1:
        y, a = step(vals[-1], +1)
        exps.append(a)
        vals.append(y)
        assert len(vals) < 100000
    A = 0
    last_subcritical = None      # last m>=1 with 2^{A_m} < 3^m
    survival_prefix = 0          # longest initial run with 3^j >= 2^{A_j} all j<=m
    surv_alive = True
    for m, a in enumerate(exps, start=1):
        A += a
        if 2**A < 3**m:
            last_subcritical = m
        if surv_alive and 3**m >= 2**A:
            survival_prefix = m
        else:
            surv_alive = False
    records = 0
    cur_max = x
    for v in vals[1:]:
        if v > cur_max:
            cur_max = v
            records += 1
    never_below = 0              # initial m>=1 with vals[m] >= x
    for v in vals[1:]:
        if v >= x:
            never_below += 1
        else:
            break
    strict_above = 0             # initial m>=1 with vals[m] > x
    for v in vals[1:]:
        if v > x:
            strict_above += 1
        else:
            break
    return dict(x=x, steps=len(exps), max=max(vals), records=records,
                last_subcritical=last_subcritical,
                survival_prefix=survival_prefix,
                never_below=never_below, strict_above=strict_above,
                A_final=A)

# ---------------------------------------------------------------- cycles

print("=== 1. Cycles: exponent words, A/m vs alpha (exact 2^A vs 3^m) ===")
for s, starts in [(+1, [-1, -5, -17, 1]), (-1, [1, 5, 17])]:
    for x0 in starts:
        vals, exps, cyc_start = orbit_until(x0, s)
        cyc_vals = vals[cyc_start:-1]
        cyc_exps = exps[cyc_start:]
        m, A = len(cyc_exps), sum(cyc_exps)
        # D_j >= 0 for all prefixes of the periodic word?
        # check one period of prefixes and per-period increment sign
        Aj, pref_ok = 0, True
        for j, a in enumerate(cyc_exps, start=1):
            Aj += a
            if 3**j < 2**Aj:
                pref_ok = False
        print(f"s={s:+d} cycle through {x0}: values={cyc_vals} word={cyc_exps} "
              f"m={m} A={A} A/m={A/m:.6f} 2^A<3^m: {2**A < 3**m} "
              f"prefixes D_j>=0 in period: {pref_ok}, "
              f"per-period D increment sign (3^m>2^A): {3**m > 2**A}")
        # verify cycle equation x*(2^A-3^m) = s*C with C>0 computed from word
        C = 0
        Apre = 0
        for i, a in enumerate(cyc_exps):
            C += 3**(m - 1 - i) * 2**Apre
            Apre += a
        xstar = Fraction(s * C, 2**A - 3**m)
        print(f"        C={C}, Delta=2^A-3^m={2**A-3**m}, "
              f"fixed point s*C/Delta={xstar} (start of cycle word: {cyc_vals[0]})")
        assert xstar == cyc_vals[0]

print()
print("=== 2. Periodic word (1,1,2): fixed point in both signs ===")
word = [1, 1, 2]
m, A = 3, 4
C = sum(3**(m-1-i) * 2**sum(word[:i]) for i in range(m))
for s in (+1, -1):
    xstar = Fraction(s * C, 2**A - 3**m)
    # verify rational orbit has word (1,1,2) cyclically
    x = xstar
    got = []
    for _ in range(3):
        y = 3 * x + s
        # v2 of rational with odd denominator = v2 of numerator
        num = abs(y.numerator)
        a = (num & -num).bit_length() - 1
        got.append(a)
        x = y / 2**a
    print(f"s={s:+d}: C={C}, x*={xstar}, exponents over one period={got}, back to start: {x == xstar}")
    assert got == word and x == xstar

# ---------------------------------------------------------------- terminating orbits

print()
print("=== 3. Terminating orbits (s=+1): finite truncations of the conditions ===")
for x in [27, 703, 871, 6171, 77031, 837799, 8400511]:
    d = metrics_to_one(x)
    print(f"x={d['x']}: accel steps to 1={d['steps']}, max={d['max']}, "
          f"records after start={d['records']}, never-below initial run={d['never_below']}, "
          f"strict-above initial run={d['strict_above']}, "
          f"survival prefix (D_j>=0)={d['survival_prefix']}, "
          f"last subcritical prefix m (2^A<3^m)={d['last_subcritical']}, "
          f"A_final/m={d['A_final']/d['steps']:.4f}")

print()
print("=== 4. The 165 -> 167 segment: endpoint above start but D_m < 0 ===")
vals = [165]
exps = []
for _ in range(17):
    y, a = step(vals[-1], +1)
    exps.append(a)
    vals.append(y)
print(f"165 after 17 steps = {vals[-1]}, word={exps}, A={sum(exps)}, "
      f"2^A={2**sum(exps)}, 3^17={3**17}, D_17>=0: {3**17 >= 2**sum(exps)}, "
      f"min intermediate={min(vals[1:])}")

print()
print("=== 5. Search over odd x <= 300000 (all reach 1 in range): maxima of finite truncations ===")
best = dict(records=(0, None), never_below=(0, None),
            survival_prefix=(0, None), last_subcritical=(0, None), steps=(0, None))
mismatch = 0
for x in range(3, 300001, 2):
    d = metrics_to_one(x)
    if d['never_below'] != d['survival_prefix']:
        mismatch += 1
    for k in best:
        v = d[k] if d[k] is not None else 0
        if v > best[k][0]:
            best[k] = (v, x)
for k, (v, x) in best.items():
    print(f"max {k} = {v} at x={x}")
print(f"odd x<=300000 with never_below != survival_prefix: {mismatch} "
      f"(computed observation in range, not claimed as theorem)")

print()
print("=== 6. Mersenne starts x=2^n-1: all-ones prefix, records (fate for large n not asserted) ===")
for n in [10, 20, 30, 40]:
    x = 2**n - 1
    vals = [x]
    exps = []
    for _ in range(n - 1):
        y, a = step(vals[-1], +1)
        exps.append(a)
        vals.append(y)
    records = sum(1 for i in range(1, len(vals)) if vals[i] > max(vals[:i]))
    print(f"n={n}: x=2^{n}-1, first {n-1} exponents all 1: {all(a == 1 for a in exps)}, "
          f"strictly increasing over prefix: {all(vals[i+1] > vals[i] for i in range(len(vals)-1))}, "
          f"records in prefix={records}, x_{{n-1}}/x_0 approx {vals[-1]/x:.3f} "
          f"(exact endpoint 3^{n-1}*2-1: {vals[-1] == 3**(n-1)*2 - 1})")

# ---------------------------------------------------------------- cylinders

def realise_word(word, s=+1):
    """Smallest positive representative of the cylinder of `word`:
    unique residue class mod 2^{A+1}; return its least positive element,
    found by Hensel lifting one exponent at a time. Asserts uniqueness
    of the lift at each step."""
    r, mod = 1, 2          # x odd
    A = 0
    for i, a in enumerate(word):
        lifts = []
        for t in range(2**a):
            cand = r + t * mod
            # iterate cand through first i steps (they are forced by class)
            v = cand
            ok = True
            for b in word[:i]:
                v, bb = step(v, s)
                if bb != b:
                    ok = False
                    break
            if not ok:
                continue
            _, aa = step(v, s)
            if aa == a:
                lifts.append(cand)
        assert len(lifts) == 1, (i, a, lifts)
        r = lifts[0]
        mod *= 2**a
        A += a
    assert mod == 2**(A + 1)
    return r, mod

def check_word(x, word, s=+1):
    v = x
    for b in word:
        v, bb = step(v, s)
        assert bb == b
    return v

print()
print("=== 7. Cylinders: finite words always realised by positive integers; price = size ===")
for name, word in [("(1,1,2)^10", [1, 1, 2] * 10),
                   ("(1,1,2)^30", [1, 1, 2] * 30),
                   ("1^50", [1] * 50)]:
    r, mod = realise_word(word, +1)
    end = check_word(r, word, +1)
    m, A = len(word), sum(word)
    print(f"{name}: m={m} A={A} A/m={A/m:.4f}, least positive rep has "
          f"{r.bit_length()} bits (modulus 2^{A+1}), "
          f"log2(rep)/m={log2(r)/m:.4f}, endpoint/start ratio approx {end/r:.4g}, "
          f"subcritical 2^A<3^m: {2**A < 3**m}")

print()
print("=== 8. Sturmian near-critical words A_m = floor(beta*m), m=200 ===")
# beta = alpha: A_m = floor(log2(3^m)) = bit_length(3^m)-1, exact.
# beta = sqrt(2): A_m = isqrt(2 m^2), exact. beta = sqrt(3): A_m = isqrt(3 m^2), exact.
def sturmian_word(beta_name, m):
    As = [0]
    for j in range(1, m + 1):
        if beta_name == "alpha":
            As.append((3**j).bit_length() - 1)
        elif beta_name == "sqrt2":
            As.append(isqrt(2 * j * j))
        elif beta_name == "sqrt3":
            As.append(isqrt(3 * j * j))
    return [As[j] - As[j-1] for j in range(1, m + 1)], As[m]

for beta in ["alpha", "sqrt2", "sqrt3"]:
    word, A = sturmian_word(beta, 200)
    assert set(word) <= {1, 2}
    r, mod = realise_word(word, +1)
    end = check_word(r, word, +1)
    # D_j >= 0 for all prefixes? exact check
    Aj, surv = 0, True
    for j, a in enumerate(word, start=1):
        Aj += a
        if 3**j < 2**Aj:
            surv = False
            break
    print(f"beta={beta}: m=200 A={A} A/m={A/200:.6f}, all prefixes D_j>=0: {surv}, "
          f"least positive rep {r.bit_length()} bits, log2(rep)/m={log2(r)/200:.4f}, "
          f"endpoint/start ratio approx {end/r:.4g}")

print()
print("=== 9. Same Sturmian (beta=alpha) word in sign s=-1: sign-blind cylinder ===")
word, A = sturmian_word("alpha", 60)
for s in (+1, -1):
    r, mod = realise_word(word, s)
    end = check_word(r, word, s)
    print(f"s={s:+d}: m=60 A={A}, least positive rep {r.bit_length()} bits, "
          f"endpoint/start ratio approx {end/r:.4g}")

print()
print("=== 10. 3n-1 control: orbit of 27 (s=-1) reaches a cycle ===")
vals, exps, cyc_start = orbit_until(27, -1)
print(f"27 under 3n-1: reaches cycle {vals[cyc_start:-1]} after {cyc_start} steps; "
      f"values visited max={max(vals)}")

print()
print("ALL CHECKS PASSED")
