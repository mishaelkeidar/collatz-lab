#!/usr/bin/env python3
"""
Track A exploratory session, 29 Dec 2026 (afternoon).

Search for a potential  phi(n) = log n + f(features(n))  that decreases
along accelerated Collatz steps  T(n) = (3n+1)/2^a, a = v2(3n+1), n odd,
via linear programming over feature weights.

Features: one-hot of min(v2(n+1), K)  (= trailing-ones count + 1, capped),
one-hot of n mod 2^k, one-hot of n mod 3^j.  f is therefore bounded and
"local".  LP: minimise s  s.t.  Delta phi(n) <= s for odd 3 <= n <= N,
|w_i| <= B.  Margin epsilon = -s; strict decrease needs s < 0.

Secondary (lexicographic) LP for the main spec: fix s <= s* + 1e-4 and
minimise the mean hinge mean(max(Delta phi, 0)), to get a non-degenerate
candidate (the pure minimax optimum is highly degenerate).

Sanity check: same search for the 3n-1 accelerated map, which has cycles
1, {5,7}, {17,25,37,55,41,61,91}; plus cycle-restricted margin LP.

This is a known family (potential / Lyapunov functions); no novelty and
no proof is claimed.  The point is a concrete falsifiable test.
"""
import math
from math import gcd

import numpy as np
from scipy import sparse
from scipy.optimize import linprog


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def T(n: int, sign: int = +1):
    m = 3 * n + sign
    a = v2(m)
    return m >> a, a


def lcm(a, b):
    return a // gcd(a, b) * b


class Spec:
    """One-hot feature spec: capped v2(n+1), then n mod M for each M."""

    def __init__(self, vcap, mods):
        self.vcap = vcap
        self.mods = list(mods)
        self.groups = [("v2cap%d" % vcap, 0, vcap)]
        off = vcap
        for M in self.mods:
            self.groups.append(("mod%d" % M, off, M))
            off += M
        self.p = off

    def idx(self, n):
        out = [min(v2(n + 1), self.vcap) - 1]
        off = self.vcap
        for M in self.mods:
            out.append(off + (n % M))
            off += M
        return out

    def f(self, w, n):
        return sum(w[i] for i in self.idx(n))

    def delta(self, w, n, sign=+1):
        m, a = T(n, sign)
        return math.log(m / n) + self.f(w, m) - self.f(w, n), m, a

    def adversarial_n(self):
        """n = L-1, L = lcm(2^(K+1), mods): features(n) == features(T(n))
        and a = 1, so Delta phi = log((3n+1)/(2n)) > log(3/2) for ANY w."""
        L = 2 ** (self.vcap + 1)
        for M in self.mods:
            L = lcm(L, M)
        return L - 1


def build_constraints(spec, ns, sign=+1):
    """Rows: (feat(Tn)-feat(n)).w - s <= -log(Tn/n).  Vars: w (p), s."""
    p = spec.p
    rows, cols, data, rhs = [], [], [], []
    for r, n in enumerate(ns):
        m, _ = T(n, sign)
        d = {}
        for i in spec.idx(m):
            d[i] = d.get(i, 0) + 1
        for i in spec.idx(n):
            d[i] = d.get(i, 0) - 1
        for i, c in d.items():
            if c:
                rows.append(r); cols.append(i); data.append(float(c))
        rows.append(r); cols.append(p); data.append(-1.0)
        rhs.append(-math.log(m / n))
    A = sparse.csr_matrix((data, (rows, cols)), shape=(len(ns), p + 1))
    return A, np.array(rhs)


def minimax_lp(spec, N, B=1.0, sign=+1):
    ns = list(range(3, N + 1, 2))
    A, rhs = build_constraints(spec, ns, sign)
    c = np.zeros(spec.p + 1); c[-1] = 1.0
    res = linprog(c, A_ub=A, b_ub=rhs,
                  bounds=[(-B, B)] * spec.p + [(None, None)], method="highs")
    assert res.success, res.message
    return res.x[:-1], res.x[-1]


def hinge_lp(spec, N, s_cap, B=1.0, sign=+1):
    """Minimise mean max(Delta,0) subject to Delta <= s_cap, |w|<=B.
    Vars: w (p), s, xi (R).  Rows: Delta - s <= 0 form, and Delta - xi <= 0."""
    ns = list(range(3, N + 1, 2))
    R, p = len(ns), spec.p
    rows, cols, data, rhs = [], [], [], []
    for r, n in enumerate(ns):
        m, _ = T(n, sign)
        d = {}
        for i in spec.idx(m):
            d[i] = d.get(i, 0) + 1
        for i in spec.idx(n):
            d[i] = d.get(i, 0) - 1
        for i, c in d.items():
            if c:
                rows += [r, R + r]; cols += [i, i]; data += [float(c)] * 2
        rows.append(r); cols.append(p); data.append(-1.0)
        rows.append(R + r); cols.append(p + 1 + r); data.append(-1.0)
        rhs.append(-math.log(m / n))
    rhs = rhs + rhs[:]  # same RHS for both row blocks
    A = sparse.csr_matrix((data, (rows, cols)), shape=(2 * R, p + 1 + R))
    c = np.zeros(p + 1 + R); c[p + 1:] = 1.0 / R
    bounds = [(-B, B)] * p + [(None, s_cap)] + [(0, None)] * R
    res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method="highs")
    assert res.success, res.message
    return res.x[:p], res.fun


def evaluate(spec, w, lo, hi, sign=+1, thresh=None):
    """Stats of Delta phi over odd n in [lo, hi]."""
    worst = (-1e9, None, None, None)
    smallest_pos = None
    first_over = None
    pos = 0
    hinge = 0.0
    cnt = 0
    max_by_a = {}
    for n in range(lo if lo % 2 else lo + 1, hi + 1, 2):
        dlt, m, a = spec.delta(w, n, sign)
        cnt += 1
        hinge += max(dlt, 0.0)
        if dlt > worst[0]:
            worst = (dlt, n, m, a)
        if dlt > 0:
            pos += 1
            if smallest_pos is None:
                smallest_pos = (n, m, dlt, a)
        if thresh is not None and first_over is None and dlt > thresh:
            first_over = (n, m, dlt, a)
        key = min(a, 3)
        max_by_a[key] = max(max_by_a.get(key, -1e9), dlt)
    return dict(worst=worst, smallest_pos=smallest_pos, first_over=first_over,
                frac_pos=pos / cnt, mean_hinge=hinge / cnt, max_by_a=max_by_a)


def centered(spec, w):
    """Centre each one-hot group (Delta phi unchanged)."""
    w = w.copy()
    for _, off, size in spec.groups:
        w[off:off + size] -= w[off:off + size].mean()
    return w


def main():
    print("log(3/2) =", math.log(1.5))
    specs = {
        "S1 v2cap8": Spec(8, []),
        "S2 v2cap8+mod16+mod9": Spec(8, [16, 9]),
        "S3 v2cap12+mod32+mod27": Spec(12, [32, 27]),
    }

    print("\n== Minimax LP: minimise s = max Delta phi, odd 3<=n<=N, |w|<=B ==")
    results = {}
    for name, spec in specs.items():
        w, s = minimax_lp(spec, 100_000, B=1.0)
        adv = spec.adversarial_n()
        d_adv, m_adv, a_adv = spec.delta(w, adv)
        assert spec.idx(adv) == spec.idx(m_adv) and a_adv == 1
        ev = evaluate(spec, w, 3, 100_000)
        results[name] = (w, s)
        print(f"{name}: p={spec.p} N=100000 B=1  s*={s:.6f}  margin={-s:.6f}")
        print(f"   worst in range: Delta={ev['worst'][0]:.6f} at n={ev['worst'][1]}"
              f" -> {ev['worst'][2]} (a={ev['worst'][3]}); frac Delta>0: {ev['frac_pos']:.4f}")
        print(f"   adversarial n=L-1={adv} (features identical, a=1):"
              f" Delta={d_adv:.6f} for any w; in-range={adv <= 100_000}")

    # Sensitivity: larger weight box does not help S2 (structural floor).
    w, s = minimax_lp(specs["S2 v2cap8+mod16+mod9"], 100_000, B=10.0)
    print(f"S2 with B=10: s*={s:.6f} (unchanged)")

    # Scaling: S3 at N=10^6 includes its adversarial n=221183.
    spec3 = specs["S3 v2cap12+mod32+mod27"]
    w, s = minimax_lp(spec3, 1_000_000, B=1.0)
    print(f"S3 N=1000000 B=1: s*={s:.6f}  (adversarial n=221183 now in range)")

    # Baseline f = 0 for comparison.
    ev0 = evaluate(spec3, np.zeros(spec3.p), 3, 100_000)
    print(f"\nBaseline f=0 (N=100000): worst Delta={ev0['worst'][0]:.6f} at n={ev0['worst'][1]},"
          f" frac>0={ev0['frac_pos']:.4f}, mean hinge={ev0['mean_hinge']:.6f}")

    print("\n== Main candidate: S3, lexicographic hinge LP (N=100000) ==")
    _, s3 = results["S3 v2cap12+mod32+mod27"]
    w, mean_hinge = hinge_lp(spec3, 100_000, s_cap=s3 + 1e-4, B=1.0)
    w = centered(spec3, w)
    ev = evaluate(spec3, w, 3, 100_000)
    print(f"s_cap={s3 + 1e-4:.6f}  mean hinge={mean_hinge:.6f} (recomputed {ev['mean_hinge']:.6f})")
    print(f"worst in range: Delta={ev['worst'][0]:.6f} at n={ev['worst'][1]} -> {ev['worst'][2]} (a={ev['worst'][3]})")
    print(f"smallest n with Delta>0: n={ev['smallest_pos'][0]} -> {ev['smallest_pos'][1]},"
          f" Delta={ev['smallest_pos'][2]:.6f}, a={ev['smallest_pos'][3]}")
    print(f"frac Delta>0 in range: {ev['frac_pos']:.4f}")
    print("max Delta by a (1, 2, >=3):",
          {k: round(v, 6) for k, v in sorted(ev['max_by_a'].items())})
    for gname, off, size in spec3.groups:
        print(f"weights[{gname}] (centred) =",
              [round(float(x), 4) for x in w[off:off + size]])
    # Out of sample.
    ev_out = evaluate(spec3, w, 100_001, 2_000_000, thresh=ev['worst'][0] + 0.01)
    print(f"out-of-sample odd n in (100000, 2000000]: worst Delta={ev_out['worst'][0]:.6f}"
          f" at n={ev_out['worst'][1]} -> {ev_out['worst'][2]} (a={ev_out['worst'][3]});"
          f" frac>0={ev_out['frac_pos']:.4f}")
    print(f"first out-of-sample n with Delta > train worst + 0.01: {ev_out['first_over']}")
    adv = spec3.adversarial_n()
    print(f"adversarial n={adv}: Delta={spec3.delta(w, adv)[0]:.6f} (features identical)")

    print("\n== Structural families (exact checks) ==")
    # Run family x = 2^(t+1)-1: t steps with a=1, x_t = 2*3^t - 1.
    for t in range(1, 21):
        x = 2 ** (t + 1) - 1
        y = x
        for _ in range(t):
            y, a = T(y)
            assert a == 1
        assert y == 2 * 3 ** t - 1
    print("run family x=2^(t+1)-1 verified for t<=20: x_t=2*3^t-1,"
          " log(x_t/x) >= t*log(3/2)")
    # Mersenne preimages m_k (k odd): T(m_k)=2^k-1 with a=2, v2(m_k+1)=1.
    for k in range(3, 32, 2):
        m = (2 ** (k + 2) - 5) // 3
        assert 3 * m == 2 ** (k + 2) - 5
        tm, a = T(m)
        assert tm == 2 ** k - 1 and a == 2 and v2(m + 1) == 1 and v2(tm + 1) == k
    print("Mersenne preimages m_k=(2^(k+2)-5)/3 (odd k<=31): T(m_k)=2^k-1,"
          " a=2, v2(m_k+1)=1, v2(T(m_k)+1)=k")

    print("\n== Sanity: 3n-1 accelerated map ==")
    spec2 = specs["S2 v2cap8+mod16+mod9"]
    w, s = minimax_lp(spec2, 100_000, B=1.0, sign=-1)
    print(f"S2 minimax for 3n-1 (N=100000): s*={s:.6f}")
    for start in (1, 5, 17):
        cyc = [start]
        m, _ = T(start, -1)
        while m != start:
            cyc.append(m)
            m, _ = T(m, -1)
        tot = sum(math.log(T(x, -1)[0] / x) for x in cyc)
        print(f"cycle from {start}: {cyc}  sum log(T(x)/x) = {tot:.2e}")
        # Cycle-restricted margin LP: maximise eps s.t. Delta <= -eps on cycle.
        p = spec2.p
        rows, cols, data, rhs = [], [], [], []
        for r, n in enumerate(cyc):
            mm, _ = T(n, -1)
            d = {}
            for i in spec2.idx(mm):
                d[i] = d.get(i, 0) + 1
            for i in spec2.idx(n):
                d[i] = d.get(i, 0) - 1
            for i, c in d.items():
                if c:
                    rows.append(r); cols.append(i); data.append(float(c))
            rows.append(r); cols.append(p); data.append(1.0)
            rhs.append(-math.log(mm / n))
        A = sparse.csr_matrix((data, (rows, cols)), shape=(len(cyc), p + 1))
        c = np.zeros(p + 1); c[-1] = -1.0
        res = linprog(c, A_ub=A, b_ub=np.array(rhs),
                      bounds=[(-1, 1)] * p + [(None, None)], method="highs")
        res2 = linprog(np.zeros(p + 1), A_ub=A, b_ub=np.array(rhs),
                       bounds=[(-1, 1)] * p + [(0.01, 0.01)], method="highs")
        print(f"   cycle-only LP: max margin eps*={res.x[-1]:.6f};"
              f" eps=0.01 feasible: {res2.success}")
    print("\nNote: sum of Delta phi around ANY cycle is 0 for any phi, so"
          " eps>0 is impossible there; LP confirms eps*=0 on 3n-1 cycles.")
    print("For 3n+1 the trivial cycle {1} is excluded (T(1)=1, Delta=0);"
          " a nontrivial cycle would give the same obstruction.")


if __name__ == "__main__":
    main()
