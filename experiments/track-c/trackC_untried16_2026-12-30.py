#!/usr/bin/env python3
"""
Track C, 30 Dec 2026: directions 43 (second-order logic), 44 (model theory),
46 (logic programming).  Computation here serves direction 46, plus the
affine cycle equation used as a control in 43/44.

Pre-registered criteria
-----------------------
46 SUPPORT (added value): ASP/Horn-style encoding finds a cycle the SMT
   encoding missed, or proves absence for some m where SMT was unknown,
   or yields a checkable certificate SMT lacked.
46 BREAK (reformulation): stable models are exactly the exponent patterns
   satisfying the same Diophantine cycle equation x*(2^A-3^m)=s*C that the
   SMT encoding encodes; absence is proved only after importing a finite
   bound (here A-range from factor bounds; in SMT, amax / B(m)), and the
   ground search space is the composition count, with no certificate.
   Controls must fire: 3n-1 positive cycles and 3n+1 negative cycles found;
   3n+1 positive: only trivial m=1 (matching journal SMT unsat, m<=25,
   on the overlap m<=14 computed here).
44 control: for a STANDARD period m and exponent pattern, x is forced to
   the rational s*C/(2^A-3^m); sign of denominator decides which sign of x
   is possible.  Hence a nonstandard cycle in a PA model needs nonstandard
   period (proved in the .md; here the formula is verified on controls).

Encoding (ASP-style, no clingo/swipl available on this machine):
  pos(0..m-1).  val(1..amax).
  { exp(I,A) : val(A) } = 1 :- pos(I).          % choice rule (not Horn)
  :- #sum{A,I : exp(I,A)} != A_tot.             % aggregate constraint
  :- not divides(2^A_tot-3^m, s*C(exp)).        % arithmetic constraint
  :- not realised(exp).                          % v2 check by simulation
Pure Horn has no choice rule / negation-as-failure: without the finite
domain bound this is generate-and-test over an infinite Herbrand universe
(semi-decides existence, never proves absence).  The Python solver below
is the grounder+search for exactly this program: backtracking over
compositions of A_tot into m positive parts, leaf constraint check.
"""
from fractions import Fraction
from math import comb, log2, floor, ceil
import time

def v2(n):
    n = abs(n); c = 0
    while n % 2 == 0:
        n //= 2; c += 1
    return c

def cycle_C(pattern):
    """C = sum_i 3^(m-1-i) * 2^(a_0+...+a_{i-1});  x*(2^A-3^m) = s*C."""
    m = len(pattern); C = 0; pref = 0
    for i, a in enumerate(pattern):
        C += 3**(m - 1 - i) * 2**pref
        pref += a
    return C

def realised(x, pattern, s):
    """Simulate accelerated map; check exact v2 at every step and closure."""
    cur = x
    for a in pattern:
        y = 3 * cur + s
        if y == 0 or v2(y) != a:
            return False
        cur = y // 2**a
        if cur % 2 == 0:
            return False
    return cur == x

def compositions(total, parts):
    """Yield compositions of total into `parts` positive integers."""
    if parts == 1:
        yield (total,); return
    for first in range(1, total - parts + 2):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest

def search(m, s, xsign, A_values):
    """All cycles (canonical: min |x| rotation representative kept by
    collecting the full orbit set) with accelerated period exactly m.
    Returns (set of orbits as frozensets, leaves_checked)."""
    orbits = set(); leaves = 0
    for A in A_values:
        D = 2**A - 3**m
        if D == 0:
            continue
        for pat in compositions(A, m):
            leaves += 1
            C = cycle_C(pat)
            num = s * C
            if num % D != 0:
                continue
            x = num // D
            if x == 0 or x % 2 == 0 or (x > 0) != (xsign > 0):
                continue
            if not realised(x, pat, s):
                continue
            # build orbit, require exact period m (distinct elements)
            orb = []; cur = x
            for a in pat:
                orb.append(cur); cur = (3 * cur + s) // 2**a
            if len(set(orb)) == m:
                orbits.add(frozenset(orb))
    return orbits, leaves

def A_range(m, s, xsign):
    """Finite bound imported from factor bounds (the non-Horn ingredient).
    2^A/3^m = prod |3 + s/x_i| over the cycle.
    s=+1,x>0 nontrivial: x_i>=3 odd !=1  -> log2(3) < A/m <= log2(10/3)
    s=-1,x>0:            x_i>=1          -> 1 <= A/m < log2(3)
    s=+1,x<0:            x_i<=-1         -> 1 <= A/m < log2(3)  (|3+1/x| in [2,3))
    """
    if s == 1 and xsign > 0:
        lo, hi = floor(m * log2(3)) + 1, floor(m * log2(10 / 3))
    else:
        lo, hi = m, ceil(m * log2(3)) - 1
    return list(range(lo, hi + 1))

def main():
    t0 = time.time()
    print("== 46: ASP-style generate-and-test, m=2..14 (m=1 by hand below) ==")
    cases = [
        ("3n+1, x>0 (target)", +1, +1),
        ("3n-1, x>0 (control)", -1, +1),
        ("3n+1, x<0 (control)", +1, -1),
    ]
    total_leaves = 0
    for name, s, xsign in cases:
        print(f"\n{name}:")
        for m in range(2, 15):
            orbits, leaves = search(m, s, xsign, A_range(m, s, xsign))
            total_leaves += leaves
            desc = sorted(sorted(o) for o in orbits)
            print(f"  m={m:2d}  A in {A_range(m,s,xsign)}  leaves={leaves:8d}"
                  f"  cycles={desc if desc else 'none'}")
    print(f"\ntotal leaves checked: {total_leaves}   time {time.time()-t0:.1f}s")

    print("\n== m=1 by the same equation x*(2^a-3)=s ==")
    for s, xsign, name in [(1, 1, "3n+1 x>0"), (-1, 1, "3n-1 x>0"),
                           (1, -1, "3n+1 x<0")]:
        sols = []
        for a in range(1, 8):
            x = Fraction(s, 2**a - 3)
            if x.denominator == 1 and int(x) % 2 == 1 and (x > 0) == (xsign > 0) \
               and realised(int(x), (a,), s):
                sols.append((a, int(x)))
        print(f"  {name}: (a,x) = {sols}")

    print("\n== grounding size vs SMT encoding (journal: BV unsat m<=21,23,24,25;")
    print("   m=22 seed-dependent; INT unsat m<=11-12; no checked certificate) ==")
    for m in (14, 20, 25):
        As = A_range(m, +1, +1)
        leaves = sum(comb(A - 1, m - 1) for A in As)
        amax = max(As) - m + 1
        print(f"  m={m}: ASP ground choice atoms m*amax={m*amax}, "
              f"stable-model candidates (compositions)={leaves:,}; "
              f"SMT BV vars ~{2*m} integers of width ~log2 B(m)")

    print("\n== 44 control: standard period forces standard rational x ==")
    # pattern of the -17 cycle (accelerated), read off by simulation
    x, pat = -17, []
    cur = x
    for _ in range(7):
        a = v2(3 * cur + 1); pat.append(a); cur = (3 * cur + 1) // 2**a
    A, m, C = sum(pat), len(pat), cycle_C(pat)
    print(f"  -17 cycle: pattern={pat} A={A} m={m} C={C} "
          f"x=C/(2^A-3^m)={Fraction(C, 2**A - 3**m)} (denominator<0 => x<0)")
    x, pat = 17, []
    cur = x
    for _ in range(20):
        a = v2(3 * cur - 1); pat.append(a); cur = (3 * cur - 1) // 2**a
        if cur == x:
            break
    A, m, C = sum(pat), len(pat), cycle_C(pat)
    print(f"  3n-1 cycle through 17: pattern={pat} A={A} m={m} "
          f"x=-C/(2^A-3^m)={Fraction(-C, 2**A - 3**m)} (denominator<0, s=-1 => x>0)")

if __name__ == "__main__":
    main()
