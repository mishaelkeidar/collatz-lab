#!/usr/bin/env python3
"""
Track C (29 Dec 2026, exploratory): transfer operator of the accelerated
Collatz map on odd residue classes modulo 2^k.

Operator built (exactly, no truncation parameter):
  State space: odd residue classes r mod 2^k, N = 2^(k-1) states.
  P_k[r, s] = Prob( T(X) = s (mod 2^k) | X = r (mod 2^k) ),
  where X is Haar-uniform on the odd 2-adic integers and
  T(x) = (3x+1) / 2^{v2(3x+1)}.

Closed form used for construction:
  Let a0 = v2(3r+1) computed on the representative 0 <= r < 2^k.
  * If a0 < k: T(X) is uniform on the 2^{a0} classes
        ((3r+1)/2^{a0}) + j * 2^{k-a0},   j = 0 .. 2^{a0}-1   (mod 2^k),
    each with probability 2^{-a0}.  (The exponent a = a0 is forced by
    r; the higher bits of X randomise exactly those classes.)
  * If a0 >= k: this happens for exactly one class r* with
    3r* = -1 (mod 2^k).  Then T(X) is uniform on ALL odd classes
    mod 2^k, each with probability 1/N.  (Odd part of a Haar-uniform
    2-adic integer is uniform on odd classes mod 2^k.)

This is the exact evolution of class distributions whose density w.r.t.
Haar measure depends only on x mod 2^k ("Haar within each fibre"):
the transfer operator maps such densities to densities depending only
on x mod 2^{k-1} (one bit is lost per step), so P_k^{k-1} has all rows
equal to the uniform distribution.  Hence the spectrum is exactly
{1, 0, ..., 0}: invariant density = uniform (= projection of Haar
measure on odd Z_2, which T preserves), second eigenvalue modulus = 0.

It is NOT the dynamics of a point mass: applying P_k to delta_r
randomises the higher bits of a representative.  Singular invariant
measures of T on Z_2 (e.g. delta_{-1}, uniform on {-5,-7}) are
therefore invisible to / destroyed by P_k.  The script quantifies
that gap as well.

Known family: invariant measures / transfer operators / 2-adic
equidistribution (Terras, Everett; related measure-theoretic ideas in
Tao's almost-all result).  Nothing here is claimed novel, and numerics
are not a proof of Collatz.
"""

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import LinearOperator, svds

rng = np.random.default_rng(20261229)


def build_P(k):
    """Sparse row-stochastic P_k on odd classes mod 2^k, index (r-1)//2."""
    N = 1 << (k - 1)
    mod = 1 << k
    rows, cols, data = [], [], []
    # Groups with a0 = a, 1 <= a <= k-1: r = r_a (mod 2^{a+1}), unique class.
    for a in range(1, k):
        inv3 = pow(3, -1, 1 << (a + 1))
        r_a = ((1 << a) - 1) * inv3 % (1 << (a + 1))
        cnt = 1 << (k - a - 1)                      # number of such rows
        r = r_a + np.arange(cnt) * (1 << (a + 1))
        base = ((3 * r + 1) // (1 << a)) % mod
        sup = 1 << a                                # support size per row
        rr = np.repeat((r - 1) // 2, sup)
        s = (np.repeat(base, sup)
             + np.tile(np.arange(sup) * (1 << (k - a)), cnt)) % mod
        rows.append(rr)
        cols.append((s - 1) // 2)
        data.append(np.full(N, 2.0 ** -a))          # cnt * sup = N entries
    # Special row r*: 3r* = -1 (mod 2^k), uniform over all odd classes.
    r_star = (-pow(3, -1, mod)) % mod
    rows.append(np.full(N, (r_star - 1) // 2))
    cols.append(np.arange(N))
    data.append(np.full(N, 1.0 / N))
    P = sparse.csr_matrix(
        (np.concatenate(data), (np.concatenate(rows), np.concatenate(cols))),
        shape=(N, N))
    P.sum_duplicates()
    return P, r_star


def tv_to_uniform(pi):
    return 0.5 * np.abs(pi - 1.0 / len(pi)).sum()


print("=" * 78)
print("1. Construction checks, invariant density, exact power P_k^{k-1}")
print("=" * 78)
print(f"{'k':>3} {'N':>8} {'nnz':>9} {'nnz/(kN)':>8} {'row err':>10} "
      f"{'col err':>10} {'trace':>7} {'max|P^(k-1)-U|':>16}")
for k in range(2, 19):
    P, r_star = build_P(k)
    N = P.shape[0]
    row_err = np.max(np.abs(np.asarray(P.sum(1)).ravel() - 1))
    col_err = np.max(np.abs(np.asarray(P.sum(0)).ravel() - 1))
    # Column sums = 1  <=>  uniform row vector is invariant.
    if k <= 11:
        D = np.eye(N)
        for _ in range(k - 1):
            D = np.asarray(D @ P)          # all rows of P^{k-1}
        dev = np.max(np.abs(D - 1.0 / N))
    else:
        # Apply P^{k-1} to random mean-zero vectors (row-vector action).
        dev = 0.0
        for _ in range(30):
            v = rng.standard_normal(N)
            v -= v.mean()
            for _ in range(k - 1):
                v = P.T @ v
            dev = max(dev, np.max(np.abs(v)))
    print(f"{k:>3} {N:>8} {P.nnz:>9} {P.nnz/(k*N):>8.3f} {row_err:>10.2e} "
          f"{col_err:>10.2e} {P.diagonal().sum():>7.4f} {dev:>16.2e}")
    assert row_err < 1e-12 and col_err < 1e-12
    assert P.nnz == k * N
print("Uniform density is invariant to machine precision for every k;")
print("P_k^{k-1} = uniform-rows matrix (exact for k<=11, random-vector")
print("check for larger k).  Trace = 1, consistent with spectrum {1,0,...,0}.")

print()
print("=" * 78)
print("2. Dense eigenvalues (small k) -- note defectiveness artefacts")
print("=" * 78)
for k in range(2, 11):
    P, _ = build_P(k)
    ev = np.linalg.eigvals(P.toarray())
    ev = ev[np.argsort(-np.abs(ev))]
    print(f"k={k:>2} N={P.shape[0]:>4}  largest |lambda|: "
          + " ".join(f"{abs(x):.4f}" for x in ev[:5])
          + f"   sum(lambda)={ev.sum().real:.6f}")
print("Exact spectrum is {1, 0, ..., 0} (proved in the report via")
print("P_k^{k-1} = (1/N) J).  The eigenvalue 0 has Jordan blocks of size")
print("up to k-1, so dense eigensolvers return spurious small eigenvalues")
print("of size ~ eps^{1/(k-1)}; they are numerical artefacts, not a gap")
print("estimate.  The power check in section 1 is the reliable numerics.")

print()
print("=" * 78)
print("3. One-step contraction despite spectral gap 1 (non-normality)")
print("=" * 78)
print("Second singular value of P_k - (1/N)J  (= L2 operator norm on")
print("mean-zero functions, uniform measure) and worst-row TV after t steps:")
for k in range(3, 12):
    P, _ = build_P(k)
    N = P.shape[0]
    sv = np.linalg.svd(P.toarray() - 1.0 / N, compute_uv=False)
    print(f"k={k:>2} N={N:>5}  sigma_2 = {sv[0]:.6f}   sigma_3 = {sv[1]:.6f}   "
          f"sqrt(1-2^-(k-2)) = {np.sqrt(1-2.0**-(k-2)):.6f}")
# Sparse svds for larger k (centred operator).
for k in (13, 15):
    P, _ = build_P(k)
    N = P.shape[0]
    A = LinearOperator((N, N),
                       matvec=lambda v, P=P: P @ v - v.mean(),
                       rmatvec=lambda v, P=P: P.T @ v - v.mean())
    s = np.sort(svds(A, k=2, which="LM", tol=1e-10,
                     return_singular_vectors=False))[::-1]
    print(f"k={k:>2} N={N:>5}  sigma_2 = {s[0]:.6f}   sigma_3 = {s[1]:.6f}"
          "   (sparse svds)")

print()
print("Worst-row total variation distance to uniform, by step t")
print("(all rows iterated; k <= 12):")
for k in (6, 8, 10, 12):
    P, _ = build_P(k)
    N = P.shape[0]
    D = np.eye(N)
    tvs = []
    for t in range(1, k):
        D = np.asarray(D @ P)
        tvs.append(np.max(0.5 * np.abs(D - 1.0 / N).sum(axis=1)))
    print(f"k={k:>2}: " + " ".join(f"t={t+1}:{v:.4f}" for t, v in enumerate(tvs)))
print("TV stays bounded away from 0 until t = k-1, where it is exactly 0:")
print("mixing time for fibre-Haar densities is exactly k-1 steps, which")
print("grows with resolution -- there is no uniform-in-k rate, and the")
print("infinite-dimensional transfer operator has no spectral gap")
print("(norm of P^t on mean-zero L2 is 1 for every t; see report).")

print()
print("=" * 78)
print("4. Mass near 1 under the invariant density: none")
print("=" * 78)
for k in (4, 8, 12, 16):
    N = 1 << (k - 1)
    print(f"k={k:>2}: pi(class 1 mod 2^{k}) = 1/{N} = {1/N:.3e};  "
          f"pi(x = 1 mod 8) = 1/4;  max_r pi_r = {1/N:.3e};  "
          f"entropy = log N = {np.log(N):.3f} (maximum possible)")
print("Invariant density is exactly uniform: mass spreads over all odd")
print("classes, with no concentration near 1 (or anywhere).")

print()
print("=" * 78)
print("5. The honest gap: singular invariant measures are destroyed by P_k")
print("=" * 78)
# True 2-adic cycles of T:  -1 -> -1 (a=1);  -5 -> -7 -> -5 (a=1,2);
# 1 -> 1 (a=2).  Their projections are point masses; P_k spreads them.
def accel(x):
    y = 3 * x + 1
    a = 0  # v2(3x+1), also for negative x
    while y % 2 == 0:
        y //= 2
        a += 1
    return y, a

for cyc in ([1], [-1], [-5, -7]):
    imgs = [accel(x)[0] for x in cyc]
    print(f"cycle {cyc}: T maps to {imgs}")
for k in (8, 12, 16):
    P, _ = build_P(k)
    N = P.shape[0]
    for x in (-1, -5, 1):
        r = x % (1 << k)
        pi = np.zeros(N); pi[(r - 1) // 2] = 1.0
        nxt = np.asarray(pi @ P).ravel()
        stay = nxt[(accel(x)[0] % (1 << k) - 1) // 2]
        print(f"k={k:>2}, point x={x:>3} (class {r}): true T(x)={accel(x)[0]:>3}; "
              f"P_k keeps only prob {stay:.4f} on the true next class, "
              f"support size {np.count_nonzero(nxt > 0)}, "
              f"TV(P_k delta, delta_{{T(x)}}) = {1-stay:.4f}")
print("So an invariant measure supported away from 1 (delta_{-1}, or")
print("uniform on {-5,-7}) exists for the 2-adic map and is NOT excluded")
print("by P_k: its projection is not P_k-invariant, because P_k replaces")
print("the point by Haar-random higher bits.  A positive-integer cycle or")
print("divergent orbit would likewise correspond to singular invariant")
print("data invisible to this approximation.  P_k also cannot see the")
print("mod-3 restriction T(x) not = 0 (mod 3) for integer x, nor size")
print("or positivity: 3 is a unit in Z_2 and Z_2 has no order.")

print()
print("=" * 78)
print("6. Deterministic point vs P_k row (same class, different lifts)")
print("=" * 78)
k = 6
P, _ = build_P(k)
r = 3
row = np.asarray(P[(r - 1) // 2].todense()).ravel()
supp = [2 * i + 1 for i in np.nonzero(row > 0)[0]]
print(f"k={k}, class r={r}: P_k row = uniform on classes {supp} "
      f"(prob {row[row>0][0]} each)")
for x in (3, 3 + 64, 3 + 128, 3 + 192):
    print(f"  integer lift x={x:>4}: T(x)={accel(x)[0]:>4}, "
          f"class mod 64 = {accel(x)[0] % 64}")
print("Each deterministic lift picks ONE of the classes; P_k averages")
print("over lifts with Haar weights.  That averaging is exactly the")
print("almost-all / density content of the method.")

print()
print("ALL CHECKS PASSED")
