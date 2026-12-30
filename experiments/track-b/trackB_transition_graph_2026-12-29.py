#!/usr/bin/env python3
"""
Track B (global transition structure), 29 Dec 2026.

Transition graph of the accelerated Collatz map
    T(x) = (3x+1) / 2^{v2(3x+1)}        (x odd)
on odd residues mod 2^k.

IMPORTANT DEFINITION.  T is NOT well defined on residues mod 2^k:
lifts of the same residue can have different T-images mod 2^k.
The graph studied here is the existential / support graph G_k:
    r -> s  iff  exists odd x = r (mod 2^k) with T(x) = s (mod 2^k).
This is exactly the support of the transfer operator P_k from the
journal.  A second, deliberately adversarial object is the
deterministic "representative graph" r -> T(r) mod 2^k for
r in {1,3,...,2^k-1}; its cycles are artefacts of the choice of
representatives (see k=10,12 below).

All core checks are exact integer arithmetic.  Eigen/singular values
are floating point and labelled as such; the spectrum is proved in
the accompanying report, not by the numerics.

Run:  python3 experiments/track-b/trackB_transition_graph_2026-12-29.py
"""
import collections
import itertools
import random
from fractions import Fraction


# ---------------------------------------------------------------- basics
def v2(n):
    assert n != 0
    a = 0
    while n % 2 == 0:
        n //= 2
        a += 1
    return a


def T(x):
    """Accelerated map on odd x (any sign, x != 0)."""
    y = 3 * x + 1
    return y >> v2(y) if y > 0 else -((-y) >> v2(-y))


def odds(k):
    return list(range(1, 1 << k, 2))


def r_star(k):
    """Unique odd residue with 3r = -1 (mod 2^k)."""
    mod = 1 << k
    return (-pow(3, -1, mod)) % mod


def exponent_of_residue(k, r):
    """a = v2(3r+1) if r != r* (then a < k); returns k for r = r*
    as a bookkeeping convention (true lifts have v2 >= k)."""
    if r == r_star(k):
        return k
    a = v2(3 * r + 1)
    assert a < k
    return a


def succ_formula(k, r):
    """Successor set in G_k, by the proved coset formula."""
    mod = 1 << k
    if r == r_star(k):
        return odds(k)
    a = v2(3 * r + 1)
    assert a < k
    y0 = ((3 * r + 1) >> a) % mod
    step = 1 << (k - a)
    return sorted({(y0 + step * t) % mod for t in range(1 << a)})


def succ_bruteforce(k, r):
    mod = 1 << k
    return sorted({T(r + mod * t) % mod for t in range(1 << (k + 2))})


def build(k):
    return {r: succ_formula(k, r) for r in odds(k)}


def predecessors_formula(k, s):
    """Claim: exactly one predecessor of each exponent a=1..k-1,
    namely r_a = (2^a s - 1)/3 mod 2^k, plus r*."""
    mod = 1 << k
    inv3 = pow(3, -1, mod)
    preds = [((pow(2, a, mod) * s - 1) * inv3) % mod for a in range(1, k)]
    preds.append(r_star(k))
    return preds


# ---------------------------------------------------------------- graph utils
def tarjan_scc(adj):
    index_counter = [0]
    stack, low, index, on_stack = [], {}, {}, {}
    result = []

    import sys
    sys.setrecursionlimit(100000)

    def strongconnect(v):
        index[v] = index_counter[0]
        low[v] = index_counter[0]
        index_counter[0] += 1
        stack.append(v)
        on_stack[v] = True
        for w in adj[v]:
            if w not in index:
                strongconnect(w)
                low[v] = min(low[v], low[w])
            elif on_stack.get(w):
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack[w] = False
                comp.append(w)
                if w == v:
                    break
            result.append(comp)

    for v in adj:
        if v not in index:
            strongconnect(v)
    return result


def bfs_distances(adj, src):
    dist = {src: 0}
    frontier = [src]
    while frontier:
        nxt = []
        for v in frontier:
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    nxt.append(w)
        frontier = nxt
    return dist


def walk_counts(adj, src, steps):
    """Exact number of walks of length `steps` from src to each vertex."""
    cur = {src: 1}
    for _ in range(steps):
        nxt = collections.Counter()
        for v, c in cur.items():
            for w in adj[v]:
                nxt[w] += c
        cur = dict(nxt)
    return cur


def rank_mod_prime(matrix, p=998244353):
    """Rank over F_p (<= rank over Q)."""
    M = [[x % p for x in row] for row in matrix]
    nrows, ncols = len(M), len(M[0])
    rank = 0
    for col in range(ncols):
        piv = next((i for i in range(rank, nrows) if M[i][col] % p), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][col], -1, p)
        M[rank] = [(x * inv) % p for x in M[rank]]
        for i in range(nrows):
            if i != rank and M[i][col]:
                factor = M[i][col]
                M[i] = [(x - factor * y) % p for x, y in zip(M[i], M[rank])]
        rank += 1
        if rank == nrows:
            break
    return rank


def adjacency_matrix(k, adj):
    vs = odds(k)
    idx = {r: i for i, r in enumerate(vs)}
    A = [[0] * len(vs) for _ in vs]
    for r in vs:
        for s in adj[r]:
            A[idx[r]][idx[s]] = 1
    return A


def mat_mult(A, B):
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai, Ci = A[i], C[i]
        for t in range(n):
            if Ai[t]:
                a = Ai[t]
                Bt = B[t]
                for j in range(n):
                    Ci[j] += a * Bt[j]
    return C


# ---------------------------------------------------------------- main checks
def main():
    print("=" * 72)
    print("1. Formula vs brute-force lifts; degree structure (exact)")
    for k in range(2, 13):
        vs = odds(k)
        N = len(vs)
        adj = build(k)
        if k <= 8:
            for r in vs:
                assert succ_formula(k, r) == succ_bruteforce(k, r), (k, r)
        edges = sum(len(adj[r]) for r in vs)
        assert edges == k * N
        # out-degree distribution: 2^a with multiplicity 2^{k-a-1} (a<k),
        # plus the special r* with out-degree N (a=k-1 vertex also has N)
        out_dist = collections.Counter(len(adj[r]) for r in vs)
        expected = {}
        for a in range(1, k):
            expected[1 << a] = expected.get(1 << a, 0) + (1 << (k - a - 1))
        expected[N] = expected.get(N, 0) + 1  # r*
        assert dict(out_dist) == expected, (k, out_dist, expected)
        # in-degree: exactly k everywhere, one predecessor per exponent
        indeg = collections.Counter()
        for r in vs:
            for s in adj[r]:
                indeg[s] += 1
        assert all(indeg[s] == k for s in vs)
        for s in vs:
            preds = predecessors_formula(k, s)
            assert len(set(preds)) == k
            assert sorted(preds) == sorted(r for r in vs if s in adj[r])
            for a, r in enumerate(preds[:-1], start=1):
                assert exponent_of_residue(k, r) == a
        # universal vertices: exactly r* and the a=k-1 vertex
        universal = [r for r in vs if len(adj[r]) == N]
        assert len(universal) == 2 and r_star(k) in universal
        # self-loops: exactly k
        selfloops = [r for r in vs if r in adj[r]]
        assert len(selfloops) == k
        # distinct rows N-1 (two universal rows coincide), distinct
        # predecessor sets N/2 (column of s = column of s + 2^{k-1})
        distinct_rows = len({tuple(adj[r]) for r in vs})
        pred_sets = {s: tuple(sorted(r for r in vs if s in adj[r])) for s in vs}
        distinct_cols = len(set(pred_sets.values()))
        assert distinct_rows == N - 1
        assert distinct_cols == N // 2
        print(f"k={k:2d} N={N:5d} edges={edges:6d} indeg=k={k} for all, "
              f"out-dist={dict(sorted(out_dist.items()))}, "
              f"universal={universal}, selfloops={k} {selfloops if k <= 7 else ''}, "
              f"distinct rows={distinct_rows}, distinct cols={distinct_cols}")

    print()
    print("=" * 72)
    print("2. SCC / condensation / diameter (exact)")
    for k in range(2, 13):
        adj = build(k)
        sccs = tarjan_scc(adj)
        assert len(sccs) == 1, (k, len(sccs))
        msg = f"k={k:2d}: 1 SCC (condensation = single node), period 1 (universal self-loop)"
        if k <= 10:
            diam = 0
            argmax = None
            for r in odds(k):
                d = bfs_distances(adj, r)
                assert len(d) == len(odds(k))
                far = max(d, key=d.get)
                if d[far] > diam:
                    diam, argmax = d[far], (r, far)
            assert diam == k - 1, (k, diam)
            # the extremal pair (-1 residue -> 1) attains it
            d = bfs_distances(adj, (1 << k) - 1)
            assert d[1] == k - 1
            msg += f", diameter={diam}=k-1 (e.g. {argmax}, and {(1<<k)-1}->{1})"
        print(msg)

    print()
    print("=" * 72)
    print("3. Walks: A^(k-1) has constant rows; trace(A^m)=k^m (exact)")
    for k in range(2, 9):
        adj = build(k)
        vs = odds(k)
        # A^{k-1} row-constant and positive
        row_consts = []
        for r in vs:
            counts = walk_counts(adj, r, k - 1)
            vals = {counts.get(s, 0) for s in vs}
            assert len(vals) == 1 and vals.pop() > 0
            row_consts.append(counts[vs[0]])
        # trace(A^m) = k^m for m=1..k+1, by DP from every start
        traces = []
        for m in range(1, k + 2):
            tr = sum(walk_counts(adj, r, m).get(r, 0) for r in vs)
            assert tr == k ** m, (k, m, tr)
            traces.append(tr)
        # A^k = k A^{k-1} entrywise (via walk counts from each start)
        for r in vs:
            ck = walk_counts(adj, r, k)
            ckm1 = walk_counts(adj, r, k - 1)
            assert all(ck.get(s, 0) == k * ckm1.get(s, 0) for s in vs)
        print(f"k={k}: trace(A^m)={traces} (=k^m), A^(k-1) row-consts "
              f"min={min(row_consts)} (at r=2^k-1: {row_consts[-1]}) "
              f"max={max(row_consts)} (=k^(k-2)={k**(k-2) if k>=2 else '-'})")
        assert row_consts[-1] == 1
        assert max(row_consts) == k ** (k - 2) if k >= 3 else True

    print()
    print("=" * 72)
    print("4. Ranks of A^m (exact mod prime; formula 2^(k-1-m), m<=k-1)")
    for k in range(2, 9):
        adj = build(k)
        A = adjacency_matrix(k, adj)
        P = [row[:] for row in A]
        ranks = []
        for m in range(1, k):
            if m > 1:
                P = mat_mult(P, A)
            rk = rank_mod_prime(P)
            assert rk == 1 << (k - 1 - m), (k, m, rk)
            ranks.append(rk)
        print(f"k={k}: rank(A^m) m=1..{k-1}: {ranks}; "
              f"nullities {[len(odds(k))-r for r in ranks]}")

    print()
    print("=" * 72)
    print("5. Closed walks <-> exponent sequences in {1..k}^m (exact, small)")
    for k in range(2, 6):
        adj = build(k)
        mod = 1 << k
        for m in range(1, 5):
            # enumerate closed walks by DFS
            walks = set()

            def dfs(start, cur, path):
                if len(path) == m:
                    if start in adj[cur]:
                        walks.add(tuple(path))
                    return
                for w in adj[cur]:
                    dfs(start, w, path + [w])

            for r in odds(k):
                dfs(r, r, [r])
            assert len(walks) == k ** m
            # construct walk from each exponent sequence via 2-adic formula
            constructed = set()
            for aseq in itertools.product(range(1, k + 1), repeat=m):
                Aexp = sum(aseq)
                # C for x_m = (3^m x_0 + C)/2^A, and rotations for x_i
                rs = []
                for i in range(m):
                    rot = aseq[i:] + aseq[:i]
                    C = 0
                    prefix = 0
                    for j in range(m):
                        C += (3 ** (m - 1 - j)) * (1 << prefix)
                        prefix += rot[j]
                    denom = (1 << Aexp) - 3 ** m  # odd
                    xi = (C * pow(denom % mod, -1, mod)) % mod
                    rs.append(xi)
                # verify it is a closed walk with the prescribed exponents
                for i in range(m):
                    assert rs[(i + 1) % m] in adj[rs[i]]
                    assert exponent_of_residue(k, rs[i]) == aseq[i]
                constructed.add(tuple(rs))
            assert constructed == walks
        print(f"k={k}: closed walks of length m=1..4 biject with "
              f"exponent sequences in {{1..{k}}}^m (counts k^m)")

    print()
    print("=" * 72)
    print("6. Finite paths are realisable by an integer orbit segment (exact)")
    rng = random.Random(20261229)
    for trial in range(30):
        k, m = 6, 12
        adj = build(k)
        path = [rng.choice(odds(k))]
        for _ in range(m):
            path.append(rng.choice(adj[path[-1]]))
        aseq = [exponent_of_residue(k, path[i]) for i in range(m)]
        # Choose Y_m = path[m] mod 2^k, lifted mod 3^m so that all
        # backward divisions Y_i = (2^{a_i} Y_{i+1} - 1)/3 are integral.
        # Hensel-style digit search in base 3.
        mod = 1 << k
        t = 0
        for e in range(1, m + 1):
            found = False
            for d in range(3):
                cand_t = t + d * (3 ** (e - 1))
                Y = path[m] + mod * cand_t
                ok = True
                for i in range(m - 1, m - 1 - e, -1):
                    num = (1 << aseq[i]) * Y - 1
                    if num % 3 != 0:
                        ok = False
                        break
                    Y = num // 3
                if ok:
                    t = cand_t
                    found = True
                    break
            assert found
        Ym = path[m] + mod * t
        Ys = [None] * (m + 1)
        Ys[m] = Ym
        for i in range(m - 1, -1, -1):
            num = (1 << aseq[i]) * Ys[i + 1] - 1
            assert num % 3 == 0
            Ys[i] = num // 3
        assert all(Ys[i] % mod == path[i] for i in range(m + 1))
        assert all(T(Ys[i]) == Ys[i + 1] for i in range(m))
        assert all(Ys[i] > 0 and Ys[i] % 2 == 1 for i in range(m + 1))
    print("30 random paths (k=6, length 12): each realised exactly by a "
          "positive integer orbit segment with the prescribed residues "
          "and exponents.  (Starting values are large lifts, not the "
          "residue representatives.)")

    print()
    print("=" * 72)
    print("7. Adversarial: residue cycles are NOT integer cycles")
    # self-loop at 7 mod 8 is the 2-adic / negative cycle x=-1 (a=1)
    adj3 = build(3)
    assert 7 in adj3[7]
    for t in range(1, 11):
        x = (1 << (t + 3)) - 1
        seq = []
        y = x
        for _ in range(t + 2):
            seq.append(y % 8)
            y = T(y)
        # stays at residue 7 for t steps, then exits: no positive
        # integer stays at 7 mod 8 forever
        assert seq[:t + 1] == [7] * (t + 1) and seq[t + 1] == 3, (t, seq)
    print("7 mod 8 self-loop: x=2^(t+3)-1 follows it t times then exits "
          "to 3 mod 8.  The eternal follower is x=-1, not a positive integer.")
    # self-loops classified: a=1 -> x=-1; a=2 -> x=1; a>=3 -> x=1/(2^a-3)
    for a in range(1, 9):
        x = Fraction(1, (1 << a) - 3)
        assert (3 * x + 1) / (1 << a) == x
    print("Self-loop exponent a gives rational fixed point x=1/(2^a-3): "
          "a=1: -1, a=2: 1 (only positive integer), a>=3: 1/5, 1/13, ...")
    # -5 <-> -7 accelerated cycle projects to a residue 2-cycle mod 8
    assert T(-5) == -7 and T(-7) == -5
    assert (-7) % 8 in adj3[(-5) % 8] and (-5) % 8 in adj3[(-7) % 8]
    print("-5<->-7 projects to residue cycle 3->1->3 mod 8.")

    print()
    print("=" * 72)
    print("8. Adversarial: deterministic representative graph r -> T(r) mod 2^k")
    for k in range(2, 19):
        mod = 1 << k
        vs = odds(k)
        nxt = {r: T(r) % mod for r in vs}
        # T is not well defined on residues: lifts r and r+2^k differ
        lift_diff = sum(1 for r in vs if T(r) % mod != T(r + mod) % mod)
        # cycles of the functional graph + basins
        state = {}
        cycles = []
        cyc_of = {}
        for r in vs:
            path, seen, x = [], {}, r
            while x not in seen and x not in cyc_of:
                seen[x] = len(path)
                path.append(x)
                x = nxt[x]
            if x in seen:
                cyc = tuple(path[seen[x]:])
                cycles.append(cyc)
                for y in cyc:
                    cyc_of[y] = cyc
            c = cyc_of.get(x)
            for y in path:
                cyc_of[y] = c
        basin = collections.Counter(cyc_of[r] for r in vs)
        desc = [(len(c), basin[c]) for c in cycles]
        print(f"k={k:2d} N={len(vs):6d} lift-dependence: {lift_diff}/{len(vs)} "
              f"residues have T(r)!=T(r+2^k) mod 2^k; cycles (len,basin)={desc}")
        if k in (10, 12):
            for c in cycles:
                if len(c) > 1:
                    print(f"   spurious cycle k={k}: {c}")
                    print(f"   actual T(r) along it: {[T(r) for r in c]}")
                    print(f"   (folding mod {mod} occurs where T(r)>={mod}; "
                          f"the integer orbit of {c[0]} does not cycle)")

    print()
    print("=" * 72)
    print("9. Floating-point spectrum / singular values (NOT proof)")
    try:
        import numpy as np
        for k in range(2, 9):
            adj = build(k)
            A = np.array(adjacency_matrix(k, adj), dtype=float)
            ev = sorted(np.linalg.eigvals(A), key=lambda z: -abs(z))
            sv = np.linalg.svd(A, compute_uv=False)
            sv2 = sorted((float(x) ** 2 for x in sv), reverse=True)
            # predicted singular-value squares: 3N-2 (once), then
            # (2^t-2) with multiplicity 2^(k-1-t) for t=2..k-1
            # (t=k-1 gives N-2 once), then 0s
            N = len(odds(k))
            pred = [3 * N - 2] if k >= 3 else [4]
            for t in range(2, k):
                pred += [2 ** t - 2] * (1 << (k - 1 - t))
            pred = sorted(pred, reverse=True)
            pred += [0] * (N - len(pred))
            maxdiff = max(abs(a - b) for a, b in zip(sv2, pred))
            print(f"k={k}: largest |eig|={abs(ev[0]):.6f} (pred {k}), "
                  f"2nd largest |eig|={abs(ev[1]):.2e} (pred 0, Jordan "
                  f"ill-conditioning), singular^2 max diff vs predicted "
                  f"multiset = {maxdiff:.2e}")
    except ImportError:
        print("numpy unavailable; skipped")

    print()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
