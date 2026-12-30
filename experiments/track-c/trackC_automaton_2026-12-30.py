#!/usr/bin/env python3
"""
Track C (30 Dec 2026): ONE exact abstract automaton for the accelerated
Collatz map, with the 3n-1 map as control.

State (odd x >= 1):
    alpha(x) = (v, r, b)
    v = min(v2(x+1), C)          [Collatz  T(x) = (3x+1)/2^a, a = v2(3x+1)]
        min(v2(x-1), C)          [control  S(x) = (3x-1)/2^a, a = v2(3x-1);
                                  v2(0) = +inf, so x=1 maps to v=C]
    r = x mod M                  (M odd, not divisible by 3)
    b = min(bitlen(x), B)        (b = B is the top bucket x >= 2^(B-1))

The edge set computed here is EXACTLY the existential abstraction
    E = { (alpha(x), alpha(F(x))) : odd x >= 1 },   F in {T, S},
not a sample and not a further over-approximation.  Every edge carries a
concrete witness x, verified at the end.  Completeness (no edge missed)
is by the case split proved in reports/track-c/trackC_automaton_2026-12-30.md:
  Amax = B+4, L = 2^(Amax+C+1) * M.
  (i)   a <= Amax, b < B:            x < 2^(B-1), enumerated directly.
  (ii)  a <= Amax, b = B, b' < B:    F(x) < 2^(B-1) bounds x, enumerated.
  (iii) a <= Amax, b = b' = B:       (v,r,a,v',r') determined by x mod L;
                                     residues enumerated, lift = witness.
  (iv)  a > Amax: then v = 1 and b = B (size bound, Amax choice).
        b' < B: y = F(x) enumerated; r determined by a mod P,
                P = lcm(2, ord_M(2)); representatives a in (Amax, Amax+P].
        b' = B: r' determined by (r, a mod ord_M(2)); v' arbitrary capped
                value, realised by a CRT witness (moduli 2^(C+1), M, 3
                pairwise coprime since M odd, 3 ∤ M).

Descent label: a = 1  <=> v >= 2 (non-descent, F(x) > x, except S(1)=1);
               a >= 2 <=> v = 1  (descent F(x) < x for x > 1; T(1) = 1).
So the label is a function of the source state.
"""

from math import gcd

INF = float("inf")


def v2(n):
    """2-adic valuation of nonzero int; v2(0) = +inf."""
    if n == 0:
        return INF
    return (n & -n).bit_length() - 1


def make_map(sign):
    """sign=+1: T(x)=(3x+1)/2^a ; sign=-1: S(x)=(3x-1)/2^a. Returns (F, a_of)."""
    def a_of(x):
        return v2(3 * x + sign)
    def F(x):
        return (3 * x + sign) >> a_of(x)
    return F, a_of


def alpha(x, sign, C, M, B):
    v = min(v2(x + sign), C) if sign == 1 else min(v2(x - 1), C)
    return (v, x % M, min(x.bit_length(), B))


def crt(residues_moduli):
    """CRT for pairwise coprime moduli; returns (residue, modulus)."""
    r, m = 0, 1
    for ri, mi in residues_moduli:
        # solve r + m*t = ri (mod mi)
        inv = pow(m, -1, mi)
        t = ((ri - r) * inv) % mi
        r, m = r + m * t, m * mi
    return r, m


def ord_mod(base, mod):
    assert gcd(base, mod) == 1
    o, cur = 1, base % mod
    while cur != 1:
        cur = cur * base % mod
        o += 1
    return o


def build(sign, C, M, B):
    """Exact existential abstract graph. Returns (edges, witnesses, params).
    edges: set of (q, q'); witnesses: dict (q,q') -> concrete odd x."""
    assert M % 2 == 1 and M % 3 != 0 and C >= 2 and B >= 3
    F, a_of = make_map(sign)
    Amax = B + 4
    L = (1 << (Amax + C + 1)) * M
    edges, wit = set(), {}

    def record(x):
        q, qp = alpha(x, sign, C, M, B), alpha(F(x), sign, C, M, B)
        if (q, qp) not in edges:
            edges.add((q, qp))
            wit[(q, qp)] = x
        return q, qp

    def record_edge(q, qp, x):
        # record with an explicit witness, verified by caller-side checks
        assert alpha(x, sign, C, M, B) == q and alpha(F(x), sign, C, M, B) == qp, \
            (sign, C, M, B, q, qp, x, alpha(x, sign, C, M, B), alpha(F(x), sign, C, M, B))
        if (q, qp) not in edges:
            edges.add((q, qp))
            wit[(q, qp)] = x

    # --- cases (i),(ii): direct enumeration of bounded x -------------------
    # b<B: x < 2^(B-1).  b=B,b'<B,a<=Amax: y=F(x)<=2^(B-1)-1 and
    # x = (2^a y - sign)/3 <= (2^Amax (2^(B-1)-1) + 1)/3.
    x_bound = max(1 << (B - 1), ((1 << Amax) * ((1 << (B - 1)) - 1) + 1) // 3 + 1)
    for x in range(1, x_bound + 1, 2):
        record(x)

    # --- case (iii): top-top, a <= Amax, via residues mod L ----------------
    top = 1 << (B - 1)
    for x0 in range(1, L, 2):
        a = v2(3 * x0 + sign)
        if a > Amax:
            continue  # tail, case (iv)
        y0 = (3 * x0 + sign) >> a
        v = min(v2(x0 + sign), C) if sign == 1 else min(v2(x0 - 1), C)
        vp = min(v2(y0 + sign), C) if sign == 1 else min(v2(y0 - 1), C)
        q, qp = (v, x0 % M, B), (vp, y0 % M, B)
        if (q, qp) in edges:
            continue
        # lift witness: x = x0 + L*t large; (v,r,a,v',r') preserved because
        # L is a multiple of 2^(Amax+C+1) and of M, and a <= Amax.
        t = (1 << (Amax + B)) // L + 2
        x = x0 + L * t
        assert x >= top and F(x) >= top and a_of(x) == a
        record_edge(q, qp, x)

    # --- case (iv): tail a > Amax ------------------------------------------
    # Then v=1 (v>=2 would force a=1) and x >= (2^(Amax+1)-1)/3 >= 2^(B-1),
    # so b = B.  (Checked numerically:)
    assert (1 << (Amax + 1)) - 1 >= 3 * top
    P = lcm = 2 * ord_mod(2, M) // gcd(2, ord_mod(2, M))

    # (iv-a) b' < B: enumerate y = F(x), a representatives mod P.
    for y in range(1, top, 2):
        for a in range(Amax + 1, Amax + P + 1):
            num = (1 << a) * y - sign
            if num % 3 != 0:
                continue
            x = num // 3
            if x < 1 or x % 2 == 0 or a_of(x) != a or F(x) != y:
                continue
            record(x)  # alpha(x) must be (1, r, B); verified in checks

    # (iv-b) b' = B: r' from (r, a mod ord_M(2)); v' any capped value via CRT.
    ordM = ord_mod(2, M)
    for a in range(Amax + 1, Amax + ordM + 1):
        inv2a = pow(pow(2, a, M), -1, M)
        for r in range(M):
            rp = ((3 * r + sign) * inv2a) % M
            for vp in range(1, C + 1):
                q, qp = (1, r, B), (vp, rp, B)
                if (q, qp) in edges:
                    continue
                # CRT witness y: y = rp (mod M); v-feature of y = vp;
                # integrality: 2^a y = sign (mod 3), i.e. y = sign*2^(-a) (mod 3)
                if sign == 1:   # v2(y+1): vp<C -> y = -1+2^vp (mod 2^(vp+1));
                                # vp=C -> y = -1 (mod 2^C)
                    yres, ymod = (-1 + (1 << vp), 1 << (vp + 1)) if vp < C else (-1, 1 << C)
                else:           # v2(y-1): vp<C -> y = 1+2^vp (mod 2^(vp+1));
                                # vp=C -> y = 1 (mod 2^C)
                    yres, ymod = (1 + (1 << vp), 1 << (vp + 1)) if vp < C else (1, 1 << C)
                y_mod3 = (sign * pow(pow(2, a, 3), -1, 3)) % 3
                y0, yL = crt([(rp, M), (yres % ymod, ymod), (y_mod3, 3)])
                # lift y large (odd automatically? y mod 2: yres odd, ymod even)
                y = y0 + yL * ((1 << (B + 2)) // yL + 2)
                if y % 2 == 0:
                    y += yL  # yL even, so this cannot fix parity; assert instead
                assert y % 2 == 1 and y >= top
                num = (1 << a) * y - sign
                assert num % 3 == 0
                x = num // 3
                assert a_of(x) == a and F(x) == y
                record_edge(q, qp, x)

    return edges, wit, dict(Amax=Amax, L=L, x_bound=x_bound, P=P)


def sccs(nodes, adj):
    """Tarjan SCCs (iterative)."""
    index, low, onstack, stack, result = {}, {}, set(), [], []
    counter = [0]
    for root in nodes:
        if root in index:
            continue
        work = [(root, iter(adj.get(root, ())))]
        index[root] = low[root] = counter[0]; counter[0] += 1
        stack.append(root); onstack.add(root)
        while work:
            node, it = work[-1]
            advanced = False
            for nxt in it:
                if nxt not in index:
                    index[nxt] = low[nxt] = counter[0]; counter[0] += 1
                    stack.append(nxt); onstack.add(nxt)
                    work.append((nxt, iter(adj.get(nxt, ()))))
                    advanced = True
                    break
                elif nxt in onstack:
                    low[node] = min(low[node], index[nxt])
            if advanced:
                continue
            work.pop()
            if work:
                parent = work[-1][0]
                low[parent] = min(low[parent], low[node])
            if low[node] == index[node]:
                comp = []
                while True:
                    w = stack.pop(); onstack.discard(w); comp.append(w)
                    if w == node:
                        break
                result.append(comp)
    return result


def analyze(sign, C, M, B, verbose=True):
    F, a_of = make_map(sign)
    edges, wit, params = build(sign, C, M, B)
    states = sorted({q for q, _ in edges} | {qp for _, qp in edges})
    total_states = C * M * B
    adj, adj_nd = {}, {}
    for q, qp in edges:
        adj.setdefault(q, set()).add(qp)
        if q[0] >= 2:  # a = 1, non-descent
            adj_nd.setdefault(q, set()).add(qp)

    # --- verification: every witness realises its edge; labels correct ----
    for (q, qp), x in wit.items():
        assert x % 2 == 1 and alpha(x, sign, C, M, B) == q
        assert alpha(F(x), sign, C, M, B) == qp
        a = a_of(x)
        assert (a == 1) == (q[0] >= 2), (x, q, a)
        if a == 1 and x > 1:
            assert F(x) > x
        if a >= 2 and x > 1:
            assert F(x) < x
    # soundness spot-check on concrete x (edges must contain all concrete)
    for x in range(1, 200002, 2):
        assert (alpha(x, sign, C, M, B), alpha(F(x), sign, C, M, B)) in edges

    comps = sccs(states, adj)
    comp_id = {q: i for i, comp in enumerate(comps) for q in comp}
    bottom = [comp for comp in comps
              if all(comp_id[qp] == comp_id[comp[0]]
                     for q in comp for qp in adj.get(q, ()))]
    comps_nd = sccs(states, adj_nd)
    comp_nd_id = {q: i for i, comp in enumerate(comps_nd) for q in comp}
    bottom_nd = [comp for comp in comps_nd
                 if all(comp_nd_id[qp] == comp_nd_id[comp[0]]
                        for q in comp for qp in adj_nd.get(q, ()))]
    cyclic_nd = [comp for comp in comps_nd
                 if len(comp) > 1 or comp[0] in adj_nd.get(comp[0], ())]
    # closed classes excluding descent: bottom SCC of FULL graph with no
    # descent edge (all sources v>=2) -- equivalently bottom_nd with v>=2
    # and no full-graph exit; full exits from v>=2 states are non-descent.
    closed_no_descent = [comp for comp in bottom if all(q[0] >= 2 for q in comp)]

    summary = dict(
        sign=sign, C=C, M=M, B=B, params=params,
        states=len(states), total_states=total_states,
        empty=total_states - len(states),
        edges=len(edges),
        nd_edges=sum(1 for q, _ in edges if q[0] >= 2),
        scc_sizes=sorted((len(c) for c in comps), reverse=True),
        scc_gt1=[sorted(c) for c in comps if len(c) > 1],
        bottom=[sorted(c) for c in bottom],
        cyclic_nd=[sorted(c) for c in cyclic_nd],
        bottom_nd_count=len(bottom_nd),
        bottom_nd_all_descent=all(any(q[0] == 1 for q in c) for c in bottom_nd),
        closed_no_descent=[sorted(c) for c in closed_no_descent],
    )
    if verbose:
        name = "3n+1" if sign == 1 else "3n-1"
        print(f"== {name}  C={C} M={M} B={B}  Amax={params['Amax']} L={params['L']}")
        print(f"   states {summary['states']}/{total_states} realizable "
              f"({summary['empty']} empty), edges {summary['edges']} "
              f"({summary['nd_edges']} non-descent)")
        print(f"   full-graph SCC sizes {summary['scc_sizes']}")
        print(f"   SCCs of size>1: {summary['scc_gt1']}")
        print(f"   bottom SCCs (full): {summary['bottom']}")
        print(f"   closed classes excluding descent: {summary['closed_no_descent']}")
        print(f"   cyclic SCCs of non-descent subgraph: {summary['cyclic_nd']}")
        print(f"   bottom SCCs of non-descent subgraph: {summary['bottom_nd_count']}, "
              f"all contain a descent state (v=1): {summary['bottom_nd_all_descent']}")
    return summary, edges, wit


def mersenne_run(t):
    """x = 2^(t+1)-1: exactly t consecutive a=1 (non-descent) steps."""
    F, a_of = make_map(1)
    x, run = (1 << (t + 1)) - 1, 0
    while a_of(x) == 1:
        x = F(x); run += 1
    return run


def reset_example(m):
    """Descent step resetting v2(x+1) from 1 to 2m+1 (unbounded reset).
    y = 2^(2m+1)-1 (so y = 1 mod 3), x = (4y-1)/3, a=2, T(x)=y."""
    F, a_of = make_map(1)
    y = (1 << (2 * m + 1)) - 1
    assert (4 * y - 1) % 3 == 0
    x = (4 * y - 1) // 3
    assert a_of(x) == 2 and F(x) == y and v2(x + 1) == 1 and v2(y + 1) == 2 * m + 1
    return x, y


if __name__ == "__main__":
    print("MAIN automaton (C=4, M=7, B=7), both signs:")
    main_plus, _, _ = analyze(1, 4, 7, 7)
    main_minus, _, _ = analyze(-1, 4, 7, 7)

    print("\nParameter sweep (robustness / breaking test: refine cap, modulus, bucket):")
    for (C, M, B) in [(3, 5, 6), (4, 7, 7), (5, 7, 8), (4, 11, 7), (6, 5, 6)]:
        for sign in (1, -1):
            s, _, _ = analyze(sign, C, M, B, verbose=False)
            print(f"  {'3n+1' if sign==1 else '3n-1'} C={C} M={M} B={B}: "
                  f"states={s['states']} edges={s['edges']} "
                  f"SCCsizes={s['scc_sizes']} bottom={s['bottom']} "
                  f"closed_no_descent={s['closed_no_descent']} "
                  f"cyclic_nd_sizes={sorted(len(c) for c in s['cyclic_nd'])} "
                  f"bottom_nd_all_descent={s['bottom_nd_all_descent']}")

    print("\nBreaking test: cap small vs bucket large (C=2, M=5, B=10).")
    print("  'Cycles only in top bucket' is a parameter artifact, not structural:")
    for sign in (1, -1):
        s, _, _ = analyze(sign, 2, 5, 10, verbose=False)
        print(f"  {'3n+1' if sign==1 else '3n-1'}: states={s['states']} edges={s['edges']} "
              f"bottom={s['bottom']} closed_no_descent={s['closed_no_descent']}")
        print(f"    cyclic non-descent SCCs: {s['cyclic_nd']}")

    print("\nMersenne runs (arbitrarily long non-descent runs):")
    for t in (1, 2, 5, 10, 50, 300):
        r = mersenne_run(t)
        assert r == t
        print(f"  x=2^{t+1}-1: {r} consecutive a=1 steps")
    print(f"  main automaton has {main_plus['states']} states; a run of "
          f"{main_plus['states']+1} non-descent steps forces a repeated state "
          f"=> non-descent cycle in ANY finite sound abstraction")

    print("\nUnbounded reset of v2(x+1) on a descent step:")
    for m in (1, 2, 5, 10, 20):
        x, y = reset_example(m)
        print(f"  m={m}: x={x} (v=1) --a=2--> y={y} (v={2*m+1})")

    print("\nALL CHECKS PASSED")
