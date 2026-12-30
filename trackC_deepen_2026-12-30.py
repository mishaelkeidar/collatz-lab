#!/usr/bin/env python3
"""
Track C (2026-12-30): profinite extension including mod 3 / 3-adic structure.

T_s(x) = (3x+s)/2^{v2(3x+s)}, s=+1 (Collatz) and s=-1 (control 3n-1),
extended to Y = (Z_2 \\ {-s/3}) x Z_3 by
    T_s^ext(x2,x3) = ((3x2+s)/2^a, (3x3+s)/2^a),  a = v2(3x2+s).

Falsifiable criteria (stated in the report before the synthesis; a failure
of any of C1-C5, or a success of C6, would show that the 3-adic factor
adds information beyond the 2-adic shift):
  C1 fiber contraction: same x2 => 3-adic distance divided by exactly 3.
  C2 slaving: y mod 3 = s*(-1)^a (never 0); x_m mod 3^j for m>=j is a
     function of the exponent word alone; for m<j only of x0 mod 3^{j-m}.
  C3 finite transfer P_{k,j} on odd residues mod 2^k 3^j satisfies
     P_{k,j}^{k+j-1} = 1 pi^T exactly (rank one, spectrum {1,0,...,0}),
     pi = uniform(odd mod 2^k) x nu_j, supp nu_j = units mod 3^j.
  C4 sign conjugacy at finite level: P^- = Pi P^+ Pi^{-1}, Pi: r -> -r.
  C5 periodic lifts: every exponent word has exactly one lift of its
     2-adic cycle point to the 3-adic fiber, the diagonal rational point.
  C6 breakthrough test: a word realizable 2-adically but not in Y, a
     second closed SCC among unit residues, or an extra eigenvalue
     would refute "no new information".  Predicted: none occurs.

All arithmetic below is exact (Fraction) except the eigenvalue check,
which is numeric and labelled as such.  Run: python3 this file.
"""
from fractions import Fraction
from itertools import product
import numpy as np


def v2(n):
    n = abs(n)
    assert n != 0
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def v3(n):
    n = abs(n)
    if n == 0:
        return 10**9
    c = 0
    while n % 3 == 0:
        n //= 3
        c += 1
    return c


def crt(a, m, b, n):
    """x = a (mod m), x = b (mod n), gcd(m,n)=1."""
    return (a + m * (((b - a) * pow(m, -1, n)) % n)) % (m * n)


def ord2_mod3j(j):
    return 2 * 3 ** (j - 1)  # order of 2 modulo 3^j, j>=1


# ---------------------------------------------------------------- P_{k,j}
def build_P(k, j, s):
    """Exact transfer kernel on odd residues mod 2^k*3^j.

    P[r, r'] = Prob(T(X) = r' mod 2^k 3^j | X = r mod 2^k 3^j),
    X Haar on Z_2(odd) x Z_3 (product measure; the reference measure,
    not the invariant lift).  Rows are dicts {state_index: Fraction}.
    """
    M = 2**k * 3**j
    states = [r for r in range(M) if r % 2 == 1]
    idx = {r: i for i, r in enumerate(states)}
    rows = []
    for r in states:
        r2, r3 = r % 2**k, r % 3**j
        a0 = v2(3 * r2 + s)
        row = {}
        if a0 < k:  # exponent determined by r mod 2^k
            base = ((3 * r2 + s) // 2**a0) % 2 ** (k - a0)
            r3p = ((3 * r3 + s) * pow(pow(2, a0, 3**j), -1, 3**j)) % 3**j
            for t in range(2**a0):
                rp = crt(base + t * 2 ** (k - a0), 2**k, r3p, 3**j)
                row[idx[rp]] = row.get(idx[rp], Fraction(0)) + Fraction(1, 2**a0)
        else:  # singular class r = -s/3 mod 2^k: a = k+t, P(t)=2^{-(t+1)}
            o = ord2_mod3j(j)
            for u in range(o):
                pu = Fraction(1, 2 ** (u + 1)) / (1 - Fraction(1, 2**o))
                r3p = ((3 * r3 + s) * pow(pow(2, k + u, 3**j), -1, 3**j)) % 3**j
                for r2p in range(1, 2**k, 2):
                    rp = crt(r2p, 2**k, r3p, 3**j)
                    row[idx[rp]] = row.get(idx[rp], Fraction(0)) + pu * Fraction(
                        1, 2 ** (k - 1)
                    )
        assert sum(row.values()) == 1
        rows.append(row)
    return states, rows


def apply_rows(rows, dist):
    out = {}
    for i, p in dist.items():
        for jj, q in rows[i].items():
            out[jj] = out.get(jj, Fraction(0)) + p * q
    return out


def max_row_diff(dists, n):
    return max(
        abs(dists[0].get(i, Fraction(0)) - d.get(i, Fraction(0)))
        for d in dists
        for i in range(n)
    )


# ------------------------------------------------------------- C2: integers
def check_integer_formula():
    cnt = 0
    for s in (1, -1):
        for x in range(-4001, 4002, 2):
            if 3 * x + s == 0:
                continue
            a = v2(3 * x + s)
            y = (3 * x + s) // 2**a
            assert y % 2 == 1
            assert y % 3 == (s * (-1) ** a) % 3, (s, x, a, y)  # never 0 mod 3
            cnt += 1
    print(f"[C2] integer formula y mod 3 = s*(-1)^a: {cnt} cases OK")


def word_C_A(word):
    """x_m = (3^m x0 + s*C)/2^A for exponent word (a_0,...,a_{m-1})."""
    C, S = 0, 0
    m = len(word)
    for i, a in enumerate(word):
        C += 3 ** (m - 1 - i) * 2**S
        S += a
    return C, S


def check_word_slaving():
    cnt = 0
    for s in (1, -1):
        for m in range(1, 7):
            for word in product(range(1, 5), repeat=m):
                C, A = word_C_A(word)
                for j in range(1, 5):
                    mod = 3**j
                    # iterate the fiber map from every x3_0 mod 3^j
                    outs = {}
                    for x0 in range(mod):
                        x = x0
                        for a in word:
                            x = ((3 * x + s) * pow(pow(2, a, mod), -1, mod)) % mod
                        outs[x0] = x
                    if m >= j:
                        expect = (s * C * pow(pow(2, A, mod), -1, mod)) % mod
                        assert set(outs.values()) == {expect}, (s, word, j)
                    else:
                        # depends only on x0 mod 3^{j-m}
                        seen = {}
                        for x0, y in outs.items():
                            key = x0 % 3 ** (j - m)
                            if key in seen:
                                assert seen[key] == y
                            seen[key] = y
                    cnt += 1
    print(f"[C2] word slaving mod 3^j (m>=j: word only): {cnt} cases OK")


def check_fiber_contraction():
    cnt = 0
    for s in (1, -1):
        for a in range(1, 8):
            for x in range(-200, 201):
                for y in range(-200, 201, 37):
                    if x == y:
                        continue
                    # |(3x+s)/2^a - (3y+s)/2^a|_3 = |x-y|_3 / 3 exactly:
                    assert v3(3 * (x - y)) == v3(x - y) + 1
                    cnt += 1
    print(f"[C1] fiber contraction v3 increases by exactly 1: {cnt} cases OK")


# ------------------------------------------------- C3: exact finite mixing
def check_exact_mixing():
    print("[C3] exact P_{k,j}^t row-equality (Fraction arithmetic):")
    pi_by = {}
    for s, kmax in ((1, 4), (-1, 3)):
        for k in range(1, kmax + 1):
            for j in range(1, 4):
                states, rows = build_P(k, j, s)
                n = len(states)
                dists = [{i: Fraction(1)} for i in range(n)]
                t_star = k + j - 1
                diffs = []
                for t in range(1, t_star + 1):
                    dists = [apply_rows(rows, d) for d in dists]
                    diffs.append(max_row_diff(dists, n))
                assert diffs[-1] == 0, (s, k, j, diffs)
                if t_star >= 2:
                    assert diffs[-2] > 0, (s, k, j, "not sharp at t-1")
                pi = {states[i]: p for i, p in dists[0].items()}
                pi_by[(s, k, j)] = pi
                # pi stationary and support = {r3 unit mod 3}
                back = apply_rows(rows, {states.index(r): p for r, p in pi.items()})
                assert all(back.get(i, Fraction(0)) == pi.get(states[i], Fraction(0))
                           for i in range(n))
                supp = {r for r, p in pi.items() if p > 0}
                assert supp == {r for r in states if (r % 3**j) % 3 != 0}
                print(f"  s={s:+d} k={k} j={j} N={n:4d} t*={t_star} "
                      f"maxdiff(t*-1)={float(diffs[-2]) if t_star>=2 else 0:.4g} "
                      f"maxdiff(t*)=0  |supp pi|={len(supp)}")
    return pi_by


def check_pi_product_and_nu(pi_by):
    # nu_j from k=1 (2-part trivial); pi_{k,j}(r) = nu_j(r mod 3^j)/2^{k-1}
    for s in (1, -1):
        for j in range(1, 4):
            pi1 = pi_by[(s, 1, j)]
            nu = {r % 3**j: p for r, p in pi1.items()}
            assert sum(nu.values()) == 1
            assert {x for x, p in nu.items() if p > 0} == {
                x for x in range(3**j) if x % 3 != 0
            }
            print(f"[C3] nu_{j} (s={s:+d}) = " +
                  ", ".join(f"{x}:{nu[x]}" for x in sorted(nu) if nu[x] > 0))
            for k in (2, 3):
                if (s, k, j) not in pi_by:
                    continue
                for r, p in pi_by[(s, k, j)].items():
                    assert p == nu.get(r % 3**j, Fraction(0)) / 2 ** (k - 1), (s, k, j, r)
    # negation: nu_j^-(x) = nu_j^+(-x)
    for j in range(1, 4):
        nup = {r % 3**j: p for r, p in pi_by[(1, 1, j)].items()}
        num = {r % 3**j: p for r, p in pi_by[(-1, 1, j)].items()}
        for x in range(3**j):
            assert num.get(x, Fraction(0)) == nup.get((-x) % 3**j, Fraction(0))
    print("[C3] pi = uniform x nu_j exact; nu^- = negation of nu^+ OK")


def check_Q_kernel():
    """3-adic kernel alone, a iid geometric: Q_j^j rank one, Q_j^{j-1} not."""
    for s in (1, -1):
        for j in range(1, 4):
            mod, o = 3**j, ord2_mod3j(j)
            rows = []
            for x in range(mod):
                row = {}
                for u in range(o):
                    a = 1 + u
                    p = Fraction(1, 2**a) / (1 - Fraction(1, 2**o))
                    y = ((3 * x + s) * pow(pow(2, a, mod), -1, mod)) % mod
                    row[y] = row.get(y, Fraction(0)) + p
                assert sum(row.values()) == 1
                rows.append(row)
            dists = [{i: Fraction(1)} for i in range(mod)]
            diffs = []
            for t in range(1, j + 1):
                dists = [apply_rows(rows, d) for d in dists]
                diffs.append(max_row_diff(dists, mod))
            assert diffs[-1] == 0
            if j >= 2:
                assert diffs[-2] > 0
            prev = f"{float(diffs[-2]):.4g}" if j >= 2 else "n/a"
            print(f"[C3] Q_{j} (s={s:+d}): exact rank one at t=j={j}, "
                  f"maxdiff(j-1)={prev}")


def check_spectrum_numeric():
    for s in (1, -1):
        for k, j in ((4, 2), (3, 3)):
            states, rows = build_P(k, j, s)
            n = len(states)
            P = np.zeros((n, n))
            for i, row in enumerate(rows):
                for jj, q in row.items():
                    P[i, jj] = float(q)
            ev = sorted(abs(np.linalg.eigvals(P)), reverse=True)
            # Exact spectrum is {1,0,...,0} by the rank-one power above;
            # floating-point eigenvalues of this highly non-normal matrix
            # (Jordan blocks) only show |lambda_2| ~ eps^{1/block} ~ 1e-4.
            print(f"[C3 numeric] s={s:+d} k={k} j={j} N={n} "
                  f"|lambda_1|={ev[0]:.12f} |lambda_2|={ev[1]:.3e} "
                  f"(Jordan-block rounding, not a true eigenvalue)")
            assert abs(ev[0] - 1) < 1e-9 and ev[1] < 1e-3


# ------------------------------------------------------- C4: sign conjugacy
def check_sign_conjugacy():
    for k in range(1, 5):
        for j in range(1, 4):
            states_p, rows_p = build_P(k, j, 1)
            states_m, rows_m = build_P(k, j, -1)
            assert states_p == states_m
            M = 2**k * 3**j
            idx = {r: i for i, r in enumerate(states_p)}
            for r in states_p:
                i_p, i_m = idx[r], idx[(-r) % M]
                lhs = {states_m[jj]: q for jj, q in rows_m[i_m].items()}
                rhs = {(-states_p[jj]) % M: q for jj, q in rows_p[i_p].items()}
                assert lhs == rhs, (k, j, r)
    print("[C4] P^- = Pi P^+ Pi^{-1} exact for k<=4, j<=3 OK")


# ------------------------------------------------------------- SCC / support
def sccs(adj):
    """Kosaraju, iterative. adj: list of lists."""
    n = len(adj)
    radj = [[] for _ in range(n)]
    for i, outs in enumerate(adj):
        for jj in outs:
            radj[jj].append(i)
    seen, order = [False] * n, []
    for start in range(n):
        if seen[start]:
            continue
        stack = [(start, 0)]
        seen[start] = True
        while stack:
            node, ci = stack[-1]
            if ci < len(adj[node]):
                nxt = adj[node][ci]
                stack[-1] = (node, ci + 1)
                if not seen[nxt]:
                    seen[nxt] = True
                    stack.append((nxt, 0))
            else:
                order.append(node)
                stack.pop()
    comp = [-1] * n
    comps = []
    for start in reversed(order):
        if comp[start] != -1:
            continue
        cid = len(comps)
        members, stack = [], [start]
        comp[start] = cid
        while stack:
            node = stack.pop()
            members.append(node)
            for nxt in radj[node]:
                if comp[nxt] == -1:
                    comp[nxt] = cid
                    stack.append(nxt)
        comps.append(members)
    return comps


def check_support_scc():
    for s in (1, -1):
        k, j = 6, 3
        states, rows = build_P(k, j, s)
        adj = [sorted(row) for row in rows]
        comps = sccs(adj)
        sizes = sorted((len(c) for c in comps), reverse=True)
        big = max(comps, key=len)
        big_states = {states[i] for i in big}
        expect_big = {r for r in states if (r % 3**j) % 3 != 0}
        assert big_states == expect_big
        # every other SCC is a singleton with r3 = 0 mod 3, no in-edges at all
        indeg = [0] * len(states)
        for outs in adj:
            for jj in outs:
                indeg[jj] += 1
        for i, r in enumerate(states):
            if (r % 3**j) % 3 == 0:
                assert indeg[i] == 0
            else:
                assert indeg[i] > 0
        # out-degree formula + a self-loop inside the big SCC (aperiodic)
        self_loops = [states[i] for i in range(len(states)) if i in rows[i]]
        assert self_loops
        for i, r in enumerate(states):
            a0 = v2(3 * (r % 2**k) + s)
            expect = 2**a0 if a0 < k else 2 ** (k - 1) * ord2_mod3j(j)
            assert len(adj[i]) == expect, (s, r, len(adj[i]), expect)
        print(f"[C6] s={s:+d} k={k} j={j} N={len(states)} SCC sizes: "
              f"big={sizes[0]}, singletons={len(sizes)-1} (all r3=0 mod 3, "
              f"indeg 0); self-loops={len(self_loops)} e.g. r={self_loops[0]}")


# ---------------------------------------------------- C5: periodic lifts
def check_periodic_lifts():
    cnt = 0
    for s in (1, -1):
        for m in range(1, 7):
            for word in product(range(1, 5), repeat=m):
                C, A = word_C_A(word)
                Delta = 2**A - 3**m
                # x* = s*C/Delta in Z_2 (Delta odd) and in Z_3 (Delta unit mod 3)
                assert Delta % 2 == 1 and Delta % 3 != 0
                for j in range(1, 4):
                    mod = 3**j
                    sols = [x for x in range(mod)
                            if (Delta * x - s * C) % mod == 0]
                    assert len(sols) == 1  # unique fiber lift
                    assert sols[0] == (s * C * pow(Delta % mod, -1, mod)) % mod
                # word realized by an integer representative mod 2^{A+1}
                mod2 = 2 ** (A + 1)
                x = (s * C * pow(Delta % mod2, -1, mod2)) % mod2
                assert x % 2 == 1
                y, got = x, []
                for _ in range(m):
                    a = v2(3 * y + s)
                    got.append(a)
                    y = (3 * y + s) // 2**a
                assert tuple(got) == word, (s, word, x, got)
                cnt += 1
    print(f"[C5/C6] periodic words m<=6, a_i<=4: {cnt} words, unique diagonal "
          f"3-adic lift, integer representative realizes word OK")
    # boundary illustration (outside Z_2 x Z_3): word (3,) gives x*=s/5,
    # no lift to Z_5 since (8-3)x = s (mod 5) has no solution.
    assert all((5 * x - 1) % 5 != 0 for x in range(5))
    print("[boundary] word (3,): x*=s/5 has no Z_5 lift ((8-3)x=s mod 5 "
          "unsolvable) -- full profinite differs, Z_2 x Z_3 does not")


if __name__ == "__main__":
    check_integer_formula()
    check_word_slaving()
    check_fiber_contraction()
    pi_by = check_exact_mixing()
    check_pi_product_and_nu(pi_by)
    check_Q_kernel()
    check_spectrum_numeric()
    check_sign_conjugacy()
    check_support_scc()
    check_periodic_lifts()
    print("ALL CHECKS PASSED")
