#!/usr/bin/env python3
"""
Adversarial attack 3: memory / entropy claims.

Journal claims (status: PROVED in density/Haar sense, elementary;
computationally checked there on samples and pooled trajectories):
  - Exponent history is memoryless in density: a_i iid, P(a=j)=2^-j,
    mutual information between any finite past and future block is exactly 0.
    Finite version: odd starts uniform in [0,2^K) give P(block)=2^-A
    exactly when A<K.
  - Entropy per accelerated step H = E[a] = 2 bits; D(q||p)=E_q[a]-H(q).
  - Pooled-to-termination empirical lag-1 MI was 0.0302 bits (odd < 2e6),
    attributed to selection/weighting, not intrinsic memory.

Attack: EXACT enumeration (no sampling) of all odd starts x<2^20
(524,288 starts), first 40 exponents each, vectorized. Then adversarial
conditionings that a naive "trajectories have no memory / entropy >= ..."
reading would forbid:
  (a) finite-K truncation: MI(a_0,a_1) exact for K=6..20; MI(a_i,a_{i+1})
      as i grows past the bit budget;
  (b) conditioning on growth/survival (x_m >= x_0), on peak, on total
      stopping time, pooling to termination with buckets;
  (c) per-trajectory entropy: x=2^61-1 segment (60 ones, H=0).
All MI/H computed from exact counts of the enumerated population.
"""
import math
import numpy as np

K = 20
M = 40


def exponents_matrix(K, M):
    """A[i,t] = a_t for odd start x_i = 2i+1 < 2^K; also return starts, x_M."""
    x = np.arange(1, 1 << K, 2, dtype=np.int64)
    starts = x.copy()
    A = np.zeros((len(x), M), dtype=np.int64)
    peak = x.copy()
    for t in range(M):
        tt = 3 * x + 1
        low = tt & -tt
        a = np.rint(np.log2(low.astype(np.float64))).astype(np.int64)
        A[:, t] = a
        x = tt >> a
        peak = np.maximum(peak, x)
    return starts, A, x, peak


def mi_bits(u, v):
    """Exact empirical MI (bits) from counts; u,v integer arrays."""
    code = u * 128 + v
    _, counts = np.unique(code, return_counts=True)
    p = counts / counts.sum()
    # marginals
    def ent(w):
        _, c = np.unique(w, return_counts=True)
        q = c / c.sum()
        return -(q * np.log2(q)).sum()
    return ent(u) + ent(v) - (-(p * np.log2(p)).sum())


def ent_bits(u):
    _, c = np.unique(u, return_counts=True)
    q = c / c.sum()
    return -(q * np.log2(q)).sum()


def main():
    starts, A, xM, peak = exponents_matrix(K, M)
    n = len(starts)
    print(f"exact enumeration: {n} odd starts x<2^{K}, first {M} exponents each")

    # (a1) first-step distribution vs geometric; H vs E[a]
    a0 = A[:, 0]
    print(f"\na0: mean={a0.mean():.6f} H={ent_bits(a0):.6f} bits "
          f"(density theory both 2; finite-K truncation: max a0={a0.max()})")
    for j in range(1, 8):
        print(f"  P(a0={j}) exact={np.mean(a0==j):.6f} theory={2.0**-j:.6f}")
    print(f"  P(a0>=20) exact={np.mean(a0>=20):.2e} theory={2.0**-19:.2e} "
          f"(max at x={starts[np.argmax(a0)]}, 3x+1=2^20)")

    # (a2) MI(a_i,a_{i+1}) as bit budget exhausts
    print("\nMI(a_i,a_{i+1}) exact, i=0..39 (density theory: 0):")
    mis = [mi_bits(A[:, i], A[:, i+1]) for i in range(M - 1)]
    for i in range(0, M - 1, 5):
        print("  " + " ".join(f"i={j}:{mis[j]:.2e}" for j in range(i, min(i+5, M-1))))
    first_big = next((i for i, v in enumerate(mis) if v > 0.01), None)
    print(f"  first i with MI>0.01 bits: {first_big}; max MI={max(mis):.4f} at i={int(np.argmax(mis))}")
    print(f"  MI(a0,a5)={mi_bits(A[:,0],A[:,5]):.2e}  MI(a0,a10)={mi_bits(A[:,0],A[:,10]):.2e}")
    # absorption check: fraction already at 1 by step i (then a=2 forever),
    # and MI restricted to not-yet-absorbed starts
    print("\nabsorption decomposition (x_i=1 => a_i=a_{i+1}=2 deterministically):")
    x = starts.copy()
    for i in range(M - 1):
        if i % 5 == 0 or i == M - 2:
            alive = x > 1
            print(f"  i={i:2d}: absorbed frac={np.mean(~alive):.4f}, "
                  f"MI all={mis[i]:.4f}, MI alive-only={mi_bits(A[alive,i],A[alive,i+1]):.4f} "
                  f"({alive.sum()} alive)")
        x = (3 * x + 1) >> A[:, i]

    # (a3) MI(a0,a1) vs K exact (smaller enumerations)
    print("\nMI(a0,a1) exact vs K (finite-size memory):")
    for k in (6, 8, 10, 12, 14, 16, 18, 20):
        _, Ak, _, _ = exponents_matrix(k, 2)
        print(f"  K={k:2d}: MI={mi_bits(Ak[:,0],Ak[:,1]):.3e} bits over {1<<(k-1)} starts")

    # (b1) conditioning on growth over m steps
    print("\nconditioning on growth x_m>=x_0 (selection creates memory):")
    # recompute x_m for m=5,10,20 from A? need trajectories; redo cheaply
    for m in (5, 10, 20, 40):
        x = starts.copy()
        for t in range(m):
            x = (3 * x + 1) >> A[:, t]
        sel = x >= starts
        sub = A[sel]
        print(f"  m={m:2d}: survivors {sel.sum()}/{n} ({sel.mean():.4f}); "
              f"mean a0|surv={sub[:,0].mean():.6f} (uncond {a0.mean():.4f}); "
              f"H(a0|surv)={ent_bits(sub[:,0]):.4f}; "
              f"MI(a0,a1|surv)={mi_bits(sub[:,0],sub[:,1]):.4f} bits; "
              f"mean a over first {m} steps|surv={sub[:,:m].mean():.6f}")

    # (b2) conditioning on peak ratio
    sel = peak >= 100 * starts
    sub = A[sel]
    print(f"\npeak>=100*x0 within {M} steps: {sel.sum()} starts ({sel.mean():.5f}); "
          f"mean a0={sub[:,0].mean():.4f}, MI(a0,a1|peak)={mi_bits(sub[:,0],sub[:,1]):.4f} bits, "
          f"H(a0|peak)={ent_bits(sub[:,0]):.4f}")

    # (b3) pooled to termination, exact trajectories (vectorized, active mask)
    x = starts.copy()
    active = x > 1
    pairs_u, pairs_v, pair_rem, pair_size = [], [], [], []
    # first pass: stopping steps (accelerated) per start
    xx = starts.copy()
    steps = np.zeros(n, dtype=np.int64)
    alive = xx > 1
    while alive.any():
        idx = np.where(alive)[0]
        tt = 3 * xx[idx] + 1
        a = np.rint(np.log2((tt & -tt).astype(np.float64))).astype(np.int64)
        xx[idx] = tt >> a
        steps[idx] += 1
        alive = xx > 1
    print(f"\naccelerated stopping steps: max={steps.max()} at x={starts[np.argmax(steps)]}, "
          f"mean={steps.mean():.2f}")
    # second pass collecting lag-1 pairs with remaining-steps and size tags
    xx = starts.copy()
    prev_a = np.full(n, -1, dtype=np.int64)
    done_steps = np.zeros(n, dtype=np.int64)
    alive = xx > 1
    while alive.any():
        idx = np.where(alive)[0]
        tt = 3 * xx[idx] + 1
        a = np.rint(np.log2((tt & -tt).astype(np.float64))).astype(np.int64)
        has_prev = prev_a[idx] >= 0
        if has_prev.any():
            j = idx[has_prev]
            pairs_u.append(prev_a[j])
            pairs_v.append(a[has_prev])
            pair_rem.append(steps[j] - done_steps[j])   # steps remaining incl current
            pair_size.append(np.log2(xx[j].astype(np.float64)))
        prev_a[idx] = a
        xx[idx] = tt >> a
        done_steps[idx] += 1
        alive = xx > 1
    U = np.concatenate(pairs_u); V = np.concatenate(pairs_v)
    REM = np.concatenate(pair_rem); SIZE = np.concatenate(pair_size)
    print(f"pooled lag-1 pairs to termination: {len(U)} pairs, "
          f"MI={mi_bits(U,V):.4f} bits (journal: 0.0302 for odd<2e6), "
          f"mean a={U.mean():.4f}, H(a)={ent_bits(U):.4f}, D=mean-H={U.mean()-ent_bits(U):.4f}")
    for lo, hi, lab in [(2, 5, "rem 2-5"), (6, 20, "rem 6-20"), (21, 10**9, "rem 21+")]:
        s = (REM >= lo) & (REM <= hi)
        print(f"  {lab}: {s.sum()} pairs, MI={mi_bits(U[s],V[s]):.4f} bits")
    for lo, hi, lab in [(0, 10, "x_i<2^10"), (10, 20, "2^10<=x_i<2^20"), (20, 99, "x_i>=2^20")]:
        s = (SIZE >= lo) & (SIZE < hi)
        print(f"  {lab}: {s.sum()} pairs, MI={mi_bits(U[s],V[s]):.4f} bits")
    # conditioning on long total stopping time
    sel = steps >= 100
    print(f"  starts with >=100 accel steps: {sel.sum()}; "
          f"MI(a0,a1|long)={mi_bits(A[sel,0],A[sel,1]):.4f} bits, "
          f"mean a0|long={A[sel,0].mean():.4f}")

    # (c) per-trajectory entropy counterexample
    x = (1 << 61) - 1
    exps = []
    xx = x
    for _ in range(60):
        tt = 3 * xx + 1
        a = (tt & -tt).bit_length() - 1
        exps.append(a)
        xx = tt >> a
    print(f"\nper-trajectory: x=2^61-1 first 60 exponents all 1: {all(a==1 for a in exps)}, "
          f"empirical H=0, mean a=1 < log2(3)={math.log2(3):.4f}; "
          f"x_60/x = {xx/x:.3e}")
    # 27 segment (journal: mean 1.7073, H 1.6315 over full trajectory)
    xx, exps27 = 27, []
    while xx > 1:
        tt = 3 * xx + 1
        a = (tt & -tt).bit_length() - 1
        exps27.append(a)
        xx = tt >> a
    e = np.array(exps27)
    print(f"x=27: {len(e)} accel steps, mean a={e.mean():.4f}, H={ent_bits(e):.4f} "
          f"(journal 1.7073 / 1.6315)")


if __name__ == "__main__":
    main()
