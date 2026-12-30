#!/usr/bin/env python3
"""
Track B, 29 Dec 2026 (extra session 10): negative integers.

1. Exact verification (Python integers / Fractions) of the three known
   negative cycles, their accelerated odd-to-odd data (m, A), and the
   cycle equation 2^A = prod(3 + 1/x_i) with the REVERSED inequality
   2^A < 3^m.
2. Basin check: every start in [-N, -1] (default N = 10^8) reaches one
   of the three cycles.  Done by an embedded C program (exact int64
   arithmetic with overflow guards, memoised classification +
   distance-to-cycle), cross-checked against a pure-Python brute force
   at N = 100000.

Distance = number of Collatz steps to first reach a cycle element
(cycle elements have distance 0).
"""
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

CYCLES = [
    [-1, -2],
    [-5, -14, -7, -20, -10],
    [-17, -50, -25, -74, -37, -110, -55, -164, -82, -41, -122, -61,
     -182, -91, -272, -136, -68, -34],
]


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def accel(x: int):
    """Odd x -> (a, y) with 2^a * y = 3x+1, y odd."""
    assert x % 2 == 1
    v = 3 * x + 1
    a = 0
    while v % 2 == 0:
        v //= 2
        a += 1
    return a, v


def check_cycles_exactly():
    print("== Exact cycle verification (Python integers/Fractions) ==")
    for cyc in CYCLES:
        assert len(set(cyc)) == len(cyc), "duplicate in cycle"
        for i, x in enumerate(cyc):
            assert step(x) == cyc[(i + 1) % len(cyc)], (x, step(x))
        odds = [x for x in cyc if x % 2 == 1]
        exps = []
        for i, x in enumerate(odds):
            a, y = accel(x)
            assert y == odds[(i + 1) % len(odds)]
            exps.append(a)
        m, A = len(odds), sum(exps)
        prod = Fraction(1)
        for x in odds:
            prod *= Fraction(3) + Fraction(1, x)
        assert prod == 2 ** A, (prod, A)
        assert 2 ** A < 3 ** m  # reversed vs positive cycles
        # factor bounds: 2 <= 3+1/x < 3; if x <= -3 then 8/3 <= 3+1/x < 3
        for x in odds:
            f = Fraction(3) + Fraction(1, x)
            assert 2 <= f < 3
            if x <= -3:
                assert Fraction(8, 3) <= f
        ymin = min(abs(x) for x in odds)
        # analogue bound derived in report: ymin <= m * 3^(m-1)
        assert ymin <= m * 3 ** (m - 1)
        print(f"cycle start {cyc[0]}: period {len(cyc)}, odd terms {odds}, "
              f"exponents {exps}, m={m}, A={A}, A/m={A/m:.6f}, "
              f"2^A={2**A} < 3^m={3**m}, prod(3+1/x_i)=2^A exact, "
              f"min|x_i|={ymin} <= m*3^(m-1)={m * 3**(m-1)}")
    print("log2(3) = 1.584963 (approx, display only); all A/m below it; "
          "log2(8/3) = 1.415037 (approx) is the m>=2 lower bound for A/m")
    print()
    # Exact coarse-inequality table: for m >= 2 (all x_i <= -3),
    # (8/3)^m <= 2^A < 3^m, i.e. 8^m <= 2^A * 3^m and 2^A < 3^m.
    print("== (m, A) allowed by (8/3)^m <= 2^A < 3^m, exact integers ==")
    excluded = []
    for m in range(2, 21):
        allowed = [A for A in range(0, 60)
                   if 8 ** m <= 2 ** A * 3 ** m and 2 ** A < 3 ** m]
        if not allowed:
            excluded.append(m)
        print(f"m={m}: A in {allowed}")
    assert excluded == [3, 5], excluded
    print("m=3 and m=5 are excluded by the coarse inequalities alone; "
          "every m>=6 admits some A (interval length m*log2(9/8) > 1)")
    # Bound consequence: a hypothetical fourth cycle has all elements
    # < -10^8 (basin check below), so min|x_i| > 10^8, and
    # min|x_i| <= m*3^(m-1) forces m >= 16.
    assert 15 * 3 ** 14 <= 10 ** 8 < 16 * 3 ** 15
    print("15*3^14 =", 15 * 3 ** 14, "<= 10^8 <", 16 * 3 ** 15,
          "= 16*3^15, so a fourth cycle would need m >= 16")
    print()


C_SOURCE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int64_t N;
static int8_t *basin;    /* index k=1..N for start -k; 0 unknown, 1..3 */
static int32_t *dist;    /* steps to first reach a cycle element */
static const int64_t cyc[3][18] = {
  {-1,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0},
  {-5,-14,-7,-20,-10,0,0,0,0,0,0,0,0,0,0,0,0,0},
  {-17,-50,-25,-74,-37,-110,-55,-164,-82,-41,-122,-61,-182,-91,-272,-136,-68,-34}
};
static const int cyclen[3] = {2,5,18};

int main(int argc, char **argv) {
  N = atoll(argv[1]);
  basin = calloc(N+1, 1);
  dist = malloc((N+1)*sizeof(int32_t));
  if (!basin || !dist) { fprintf(stderr,"alloc fail\n"); return 1; }
  for (int64_t i=0;i<=N;i++) dist[i] = -1;
  for (int b=0;b<3;b++)
    for (int i=0;i<cyclen[b];i++) {
      int64_t k = -cyc[b][i];
      if (k<=N) { basin[k]=(int8_t)(b+1); dist[k]=0; }
    }
  int64_t cap = 1<<16, sp = 0;
  int64_t *stack = malloc(cap*sizeof(int64_t));
  int64_t total_walk_steps = 0;
  int64_t global_min = 0, global_min_start = 0; /* most negative excursion */
  for (int64_t s = -1; s >= -N; s--) {
    if (basin[-s]) continue;
    sp = 0;
    int64_t x = s;
    int b; int32_t dterm;
    for (;;) {
      if (x >= -N && basin[-x]) { b = basin[-x]; dterm = dist[-x]; break; }
      if (sp == cap) { cap *= 2; stack = realloc(stack, cap*sizeof(int64_t)); }
      stack[sp++] = x;
      if (x < global_min) { global_min = x; global_min_start = s; }
      if (x < -(int64_t)4000000000000000000LL) {
        fprintf(stderr,"overflow guard at %lld\n",(long long)x); return 2;
      }
      x = (x % 2 == 0) ? x/2 : 3*x + 1;
      total_walk_steps++;
      if (sp > 10000000) { fprintf(stderr,"walk too long from %lld\n",(long long)s); return 3; }
    }
    int32_t d = dterm;
    for (int64_t i = sp-1; i >= 0; i--) {
      d++;
      int64_t v = stack[i];
      if (v >= -N) { basin[-v] = (int8_t)b; dist[-v] = d; }
    }
  }
  int64_t counts[4] = {0,0,0,0};
  int64_t sumdist = 0;
  int32_t maxdist = -1; int64_t maxdist_start = 0;
  int64_t histcap = 100000;
  int64_t *hist = calloc(histcap, sizeof(int64_t));
  for (int64_t k=1;k<=N;k++) {
    if (!basin[k]) { fprintf(stderr,"unclassified %lld\n",(long long)-k); return 4; }
    counts[basin[k]]++;
    sumdist += dist[k];
    if (dist[k] > maxdist) { maxdist = dist[k]; maxdist_start = -k; }
    if (dist[k] < histcap) hist[dist[k]]++;
  }
  printf("N=%lld\n",(long long)N);
  printf("count1=%lld\ncount2=%lld\ncount3=%lld\n",
         (long long)counts[1],(long long)counts[2],(long long)counts[3]);
  printf("sumdist=%lld\nmaxdist=%d\nmaxdist_start=%lld\n",
         (long long)sumdist, maxdist, (long long)maxdist_start);
  printf("global_min=%lld\nglobal_min_start=%lld\n",
         (long long)global_min,(long long)global_min_start);
  printf("total_walk_steps=%lld\n",(long long)total_walk_steps);
  for (int32_t d=0; d<=maxdist; d++)
    if (hist[d]) printf("hist %d %lld\n", d, (long long)hist[d]);
  return 0;
}
"""


def run_c(n: int, exe: Path) -> dict:
    out = subprocess.run([str(exe), str(n)], capture_output=True,
                         text=True, check=True).stdout
    res = {"hist": {}}
    for line in out.splitlines():
        if line.startswith("hist "):
            _, d, c = line.split()
            res["hist"][int(d)] = int(c)
        else:
            k, v = line.split("=")
            res[k] = int(v)
    return res


def brute_python(n: int):
    """Independent pure-Python classification for cross-check."""
    cyc_of = {}
    for b, cyc in enumerate(CYCLES, start=1):
        for x in cyc:
            cyc_of[x] = b
    memo = {}
    counts = {1: 0, 2: 0, 3: 0}
    maxdist, maxstart, sumdist = -1, None, 0
    for s in range(-1, -n - 1, -1):
        path, x = [], s
        while x not in cyc_of and x not in memo:
            path.append(x)
            x = step(x)
        if x in cyc_of:
            b, d = cyc_of[x], 0
        else:
            b, d = memo[x]
        for v in reversed(path):
            d += 1
            if -n <= v < 0:
                memo[v] = (b, d)
        b_s, d_s = (cyc_of[s], 0) if s in cyc_of else memo[s]
        counts[b_s] += 1
        sumdist += d_s
        if d_s > maxdist:
            maxdist, maxstart = d_s, s
    return counts, sumdist, maxdist, maxstart


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000_000
    check_cycles_exactly()

    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / "neg.c"
        exe = Path(td) / "neg"
        src.write_text(C_SOURCE)
        subprocess.run(["cc", "-O3", "-o", str(exe), str(src)],
                       check=True)

        # Cross-check C vs pure Python at small N.
        small = 100_000
        c_small = run_c(small, exe)
        counts, sumdist, maxdist, maxstart = brute_python(small)
        assert c_small["count1"] == counts[1]
        assert c_small["count2"] == counts[2]
        assert c_small["count3"] == counts[3]
        assert c_small["sumdist"] == sumdist
        assert c_small["maxdist"] == maxdist
        print(f"cross-check at N={small}: C == pure Python "
              f"(counts {counts}, sumdist {sumdist}, "
              f"maxdist {maxdist} at {maxstart})")
        print()

        print(f"== Basin check, all starts in [{-n}, -1] (C, exact int64) ==")
        r = run_c(n, exe)

    total = r["count1"] + r["count2"] + r["count3"]
    assert total == n, (total, n)
    assert sum(r["hist"].values()) == n
    assert sum(d * c for d, c in r["hist"].items()) == r["sumdist"]
    names = ["-1 cycle (period 2)", "-5 cycle (period 5)",
             "-17 cycle (period 18)"]
    for i, name in enumerate(names, start=1):
        c = r[f"count{i}"]
        print(f"basin {name}: {c} starts = {100.0*c/n:.4f}%")
    print(f"total classified: {total} / {n} (all reach a known cycle)")
    print(f"mean distance to cycle: {r['sumdist']/n:.4f} steps")
    print(f"longest transient: {r['maxdist']} steps, start "
          f"{r['maxdist_start']}")
    print(f"most negative excursion during walks: {r['global_min']} "
          f"(first seen walking from {r['global_min_start']})")
    print(f"total walk steps in memoised sweep: {r['total_walk_steps']}")
    for t in (50, 100, 150, 200, 300, 400, 500):
        c = sum(cnt for d, cnt in r["hist"].items() if d >= t)
        if c:
            print(f"starts with distance >= {t}: {c}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
