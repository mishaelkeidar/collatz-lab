#!/usr/bin/env python3
"""
Track B exploratory session, 29 Dec 2026: reverse-tree residue hitting.

Computes, by exact BFS of the reverse Collatz tree to depth 60:
  * level sizes / cumulative counts (checked against the journal),
  * first depth at which the cumulative tree C_D = union_{d<=D} L_d
    hits every residue class mod M, and first depth at which a single
    level L_d does, for a list of moduli,
  * residues hit mod 10^5 and 10^6 by depth 60 (hitting vs covering),
  * smallest representative value per residue class for selected moduli,
  * distribution of odd births by exponent e = v2(3x+1) and mod 8 / 16.
Separately computes sigma(n) exactly for all n <= 10^6 by vectorised
forward iteration, giving interval coverage [1,N] vs depth, the
smallest uncovered integer vs depth, and depths for 50/90/99/100%
coverage.  Cross-checks BFS coverage against sigma.

Definitions: L_d = {n : sigma(n) = d}, L_0 = {1}.  Predecessors of n
are 2n and, when n = 4 (mod 6), (n-1)/3; the odd predecessor of 4 is
1, already in L_0, and is excluded.  Otherwise predecessors of
distinct nodes are distinct (forward map is deterministic), so no
deduplication is needed; this is asserted against journal counts.

This is computation, not proof.  Reverse-tree coverage is a known
formulation of the conjecture; nothing here claims novelty or a proof.
"""

import math
import numpy as np

MAX_DEPTH = 60
N_SIGMA = 1_000_000

MODULI = (
    [2**k for k in range(1, 11)]                 # 2 .. 1024
    + [3**j for j in range(1, 7)]                # 3 .. 729
    + [5, 7, 11, 13]                             # small primes != 2,3
    + [10, 100, 1000]                            # decimal moduli
    + [2**k * 3**j for k in range(1, 5) for j in range(1, 4)]  # mixed
)
MODULI = sorted(set(MODULI))
BIG_MODULI = [100_000, 1_000_000]
MINREP_MODULI = [64, 729, 1000, 1024]


def bfs(max_depth):
    """Yield (depth, np.uint64 array of level nodes)."""
    level = [1]
    for d in range(max_depth + 1):
        yield d, np.array(level, dtype=np.uint64)
        nxt = []
        ap = nxt.append
        for n in level:
            ap(2 * n)
            if n % 6 == 4 and n != 4:  # odd predecessor; n=4 gives 1, seen
                ap((n - 1) // 3)
        level = nxt


def sigma_array(n_max):
    """Exact total stopping times sigma(n) for n = 1..n_max, vectorised."""
    x = np.arange(1, n_max + 1, dtype=np.uint64)
    steps = np.zeros(n_max, dtype=np.int64)
    active = x > 1
    while active.any():
        xa = x[active]
        even = (xa & 1) == 0
        xa = np.where(even, xa // 2, 3 * xa + 1)
        x[active] = xa
        steps[active] += 1
        active = x > 1
    return steps


def main():
    seen = {m: np.zeros(m, dtype=bool) for m in MODULI + BIG_MODULI}
    remaining = {m: m for m in MODULI + BIG_MODULI}
    first_cum = {}
    first_level = {}
    level_sizes = []
    odd_counts = []
    all_levels = []
    odd_births_40_60 = []   # odd nodes in levels 40..60
    odd_births_all = []

    for d, lev in bfs(MAX_DEPTH):
        level_sizes.append(len(lev))
        all_levels.append(lev)
        odd = lev[(lev & 1) == 1]
        odd_counts.append(len(odd))
        odd_births_all.append(odd)
        if d >= 40:
            odd_births_40_60.append(odd)
        for m in MODULI + BIG_MODULI:
            if m in first_cum and m in first_level:
                continue
            residues = np.unique(lev % np.uint64(m))
            if m not in first_level and len(residues) == m:
                first_level[m] = d
            if m not in first_cum:
                new = residues[~seen[m][residues]]
                if len(new):
                    seen[m][new] = True
                    remaining[m] -= len(new)
                    if remaining[m] == 0:
                        first_cum[m] = d

    cum = np.cumsum(level_sizes)
    print("== BFS sanity (journal: |L_60|=823238, cumulative<=60: 3944814) ==")
    print(f"|L_60| = {level_sizes[60]}, cumulative<=60 = {cum[60]}, "
          f"|L_40| = {level_sizes[40]}, cumulative<=40 = {cum[40]}")
    assert level_sizes[60] == 823238 and cum[60] == 3944814
    print("level sizes d=0..20:", level_sizes[:21])
    print("odd counts  d=0..20:", odd_counts[:21])
    print(f"odd proportion in L_60: {odd_counts[60]/level_sizes[60]:.4f}, "
          f"L_40: {odd_counts[40]/level_sizes[40]:.4f}")
    print(f"growth ratio |L_60|/|L_59| = {level_sizes[60]/level_sizes[59]:.5f} "
          f"(heuristic lambda = {(1+math.sqrt(7/3))/2:.5f})")

    print("\n== First hitting depths: cumulative C_D vs single level L_d ==")
    print(f"{'M':>6} {'cum':>4} {'level':>6} {'cum/log2M':>10}")
    for m in MODULI:
        fc = first_cum.get(m, None)
        fl = first_level.get(m, None)
        print(f"{m:>6} {fc if fc is not None else '>60':>4} "
              f"{fl if fl is not None else '>60':>6} "
              f"{(fc/math.log2(m) if fc is not None and m > 1 else float('nan')):>10.2f}")

    print("\n== Big moduli: residues hit cumulatively by depth 60 ==")
    for m in BIG_MODULI:
        hit = m - remaining[m]
        print(f"M={m}: hit {hit}/{m} = {hit/m:.4%}, "
              f"first full depth: {first_cum.get(m, '>60')}")

    # Smallest representative value per residue class (cumulative <=60).
    all_nodes = np.concatenate(all_levels)
    order = np.argsort(all_nodes)
    sorted_nodes = all_nodes[order]
    print("\n== Smallest representative per residue class (tree depth<=60) ==")
    for m in MINREP_MODULI:
        residues_sorted = (sorted_nodes % np.uint64(m)).astype(np.int64)
        uniq, first_idx = np.unique(residues_sorted, return_index=True)
        minreps = sorted_nodes[first_idx]
        print(f"M={m}: classes hit {len(uniq)}/{m}, "
              f"max over classes of smallest representative = {minreps.max()}, "
              f"median smallest representative = {int(np.median(minreps))}, "
              f"classes whose smallest rep exceeds M: {(minreps > m).sum()}")

    # Odd-birth exponent / residue distribution, levels 40..60.
    odd = np.concatenate(odd_births_40_60)
    y = 3 * odd + 1
    lowbit = y & (~y + np.uint64(1))
    e = (np.frexp(lowbit.astype(np.float64))[1] - 1).astype(np.int64)
    lam = (1 + math.sqrt(7 / 3)) / 2
    print(f"\n== Odd births in levels 40..60: {len(odd)} nodes ==")
    print("exponent e = v2(3x+1) distribution vs geometric heuristic "
          "P(e) = (1-1/lambda) lambda^-(e-1):")
    for ev in range(1, 9):
        p = (e == ev).mean()
        h = (1 - 1 / lam) * lam ** (-(ev - 1))
        print(f"  e={ev}: {p:.4%}  (heuristic {h:.4%})")
    print(f"  e>=9: {(e >= 9).mean():.4%}  (heuristic {lam**-8:.4%})")
    for k in (3, 4, 5):
        mod = 2**k
        r_star = (-pow(3, -1, mod)) % mod
        frac_star = (odd % mod == r_star).mean()
        print(f"mod {mod}: proportion of odd births = {r_star} (=-3^-1): "
              f"{frac_star:.4%}  (uniform over odd residues would be "
              f"{2/mod:.4%}; heuristic atom P(e>={k}) = {lam**(-(k-1)):.4%})")
    counts8 = {r: int((odd % 8 == r).sum()) for r in (1, 3, 5, 7)}
    print("mod 8 counts:", counts8,
          {r: f"{c/len(odd):.2%}" for r, c in counts8.items()})
    # Lemma checks: e>=k forces residue -3^-1 mod 2^k; otherwise
    # e = v2(3r+1) for r = x mod 2^k.
    for k in (3, 4, 5, 8):
        mod = 2**k
        r_star = (-pow(3, -1, mod)) % mod
        mask = e >= k
        assert (odd[mask] % mod == r_star).all(), k
    print("lemma check passed: every odd birth with e>=k is -3^-1 mod 2^k "
          "(k=3,4,5,8, levels 40..60)")

    # Children-of-5 family bijection mod 3^j (constructive family).
    print("\n== Children of 5: x_t=(10*4^t-1)/3, residues mod 3^j ==")
    for j in range(1, 7):
        mod = 3**j
        residues = {((10 * pow(4, t, 3 * mod) - 1) // 3) % mod
                    for t in range(mod)}
        # NB: (10*4^t-1)//3 mod 3^j needs 10*4^t mod 3^(j+1); redo exactly:
        residues = set()
        val = 10
        for t in range(mod):
            residues.add(((val - 1) // 3) % mod)
            val *= 4
        print(f"j={j}: {len(residues)}/{mod} residues from t=0..{mod-1}")
        assert len(residues) == mod

    # Exact sigma up to 10^6: interval coverage vs depth.
    print(f"\n== Exact sigma(n), n<= {N_SIGMA} (forward, vectorised) ==")
    sig = sigma_array(N_SIGMA)
    print(f"max sigma = {sig.max()} at n = {int(sig.argmax()) + 1} "
          f"(journal: 837799 with 524 steps)")
    assert sig.max() == 524 and int(sig.argmax()) + 1 == 837799
    for n_cap in (10**3, 10**4, 10**5, 10**6):
        s = sig[:n_cap]
        row = []
        for d in (10, 20, 30, 40, 50, 60, 80, 100):
            row.append(f"D={d}: {(s <= d).mean():.2%}")
        print(f"[1,{n_cap}]: " + ", ".join(row))
        for frac in (0.5, 0.9, 0.99, 1.0):
            d_needed = int(np.quantile(s, frac, method="higher")) \
                if frac < 1 else int(s.max())
            print(f"   depth for {frac:.0%} coverage of [1,{n_cap}]: "
                  f"{d_needed}   (20*ln N = {20*math.log(n_cap):.0f})")
    print("smallest uncovered integer in [1,10^6] vs depth D "
          "(= min n with sigma(n) > D):")
    for d in (0, 5, 10, 15, 20, 25, 30, 40, 50, 60, 80, 100, 110):
        uncovered = np.nonzero(sig > d)[0]
        print(f"  D={d}: smallest uncovered = {int(uncovered[0]) + 1}, "
              f"coverage = {(sig <= d).mean():.2%}")
    # Cross-check BFS coverage of [1,10^6] at depth 60 vs sigma.
    bfs_covered = np.unique(all_nodes[all_nodes <= N_SIGMA]).size
    sigma_covered = int((sig <= MAX_DEPTH).sum())
    print(f"\nBFS coverage of [1,10^6] by depth 60: {bfs_covered}; "
          f"sigma count: {sigma_covered}")
    assert bfs_covered == sigma_covered
    # Hitting depth vs covering the interval of the same size.
    for m in (512, 729, 1000, 1024):
        fc = first_cum.get(m)
        missing = np.nonzero(~seen[m])[0]
        print(f"M={m}: first cumulative hitting depth = "
              f"{fc if fc is not None else '>60'}"
              + (f", missing residues at depth 60: {missing.tolist()}"
                 if len(missing) else "")
              + f"; max sigma on [1,{m}] = {int(sig[:m].max())}"
              + (f"; coverage of [1,{m}] at hitting depth = "
                 f"{(sig[:m] <= fc).mean():.2%}" if fc is not None else
                 f"; coverage of [1,{m}] at depth 60 = "
                 f"{(sig[:m] <= 60).mean():.2%}"))
    # The two residues mod 1024 missing at depth 60 are -2, -1.
    # Continue BFS two levels (lists of Python ints; level 62 ~1.3M
    # nodes) to pin down the exact cumulative hitting depth mod 1024.
    level = all_levels[MAX_DEPTH].tolist()
    for d in (61, 62):
        nxt = []
        ap = nxt.append
        for n in level:
            ap(2 * n)
            if n % 6 == 4:
                ap((n - 1) // 3)
        level = nxt
        residues = {n % 1024 for n in level}
        print(f"level {d}: size {len(level)}, residues mod 1024 present: "
              f"{len(residues)}/1024, 1022 present: {1022 in residues}, "
              f"1023 present: {1023 in residues}")
    # sigma(1023) directly: the missing class -1 mod 1024 is first hit
    # by 1023 itself if level 61 lacks it (checked above).
    def sigma_small(n):
        s = 0
        while n > 1:
            n = n // 2 if n % 2 == 0 else 3 * n + 1
            s += 1
        return s
    print(f"sigma(1023) = {sigma_small(1023)}, "
          f"sigma(1022) = {sigma_small(1022)}, "
          f"sigma(511) = {sigma_small(511)}")
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
