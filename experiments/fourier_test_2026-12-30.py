#!/usr/bin/env python3
"""
Track C, 2026-12-30: Fourier/Weyl test on accelerated Collatz exponent sequences.
Finite computation only. No proof claim, no novelty claim.

HYPOTHESIS
  H_structure: the temporal Fourier spectrum of the exponent sequence
  a_0..a_{K-1} (a_j = v2(3 x_j +/- 1), x_{j+1} = (3 x_j +/- 1)/2^{a_j})
  of K-step non-descending ("survivor") orbits contains structure beyond
  iid geometric exponents (P(a=j)=2^-j) conditioned on the same survival
  event.  Harmonic analysis is the untried direction; this is its test.

ENSEMBLE / STATISTIC (fixed before running)
  K = 40 accelerated steps.  Survivor: x_j >= x_0 for all j=1..K.
  Starts: odd, uniform in the aligned block [2^{B-1}, 2^B).
  Arms: 3n+1 with B in {22 (full enumeration), 32, 48, 256 (sampled to
  M=4000 survivors)}; 3n-1 control with B in {22 (enumeration), 256}.
  Per orbit, centre a by its own mean, DFT over time, power
  P_h = mean_orbits |K^{-1/2} sum_j (a_j - a_bar) e^{-2 pi i h j/K}|^2.
  PRIMARY statistic: R = mean_{h=1..4} P_h / mean_{h=10..20} P_h
  (low/high spectral-shape ratio; flat spectrum => R ~ 1).
  SECONDARY (declared now, not cherry-picked later): spectral level
  L = mean_{h=1..20} P_h, mean exponent, lag-1 autocorrelation,
  survival rate, mean profile (first 5 vs last 5 steps).

CONTROLS (mandatory, adversarial)
  (1) Conditioned-iid null: exact DP sampler for iid geometric a_j
      conditioned on A_j = a_0+..+a_{j-1} < j*log2(3) for all j<=K
      (the survival event with the +/-1 epsilon removed; script checks
      the epsilon is provably too small to flip any inequality here).
      Pool of 120,000; bootstrap envelopes at each arm's M.
  (2) 3n-1 map, same ensemble: same exponent law, opposite epsilon sign,
      different dynamics (has other cycles).  A deviation shared with
      3n-1 is an ensemble/finite-size artifact, not 3n+1 structure.
  (3) Shuffled control: permute a_j within each actual orbit (200x).
      Destroys temporal order, keeps each orbit's multiset/sum.  Its R
      must be ~1; if actual R equals shuffled R there is no temporal
      (Fourier) structure whatever the level L does.
  (4) Bit-width scaling B = 22 -> 32 -> 48 -> 256.  Finite starts have
      only B-1 free bits; survivor exponent sums reach A_K <= 63, so
      small B must show finite-bit memory effects.  Genuine dynamical
      structure must NOT decay away as B grows.

PRE-REGISTERED VERDICT CRITERIA (fixed before running)
  SUPPORT H_structure: R(3n+1, B=256) lies outside the central 99%
    conditioned-iid bootstrap envelope AND |R - null median| > 5 sigma
    (sigma = bootstrap sd) AND R(3n-1, B=256) lies inside its envelope
    AND the deviation is not matched by the shuffled control.
  BREAK H_structure (no structure beyond iid+conditioning in this
    ensemble): R(3n+1, B=256) and R(3n-1, B=256) both inside their 99%
    envelopes, with any small-B deviation shrinking towards the null
    as B increases.
  UNDECIDED: B=256 deviation shared by 3n-1 (artifact), or envelope
    half-width > 0.05 (underpowered for |Delta R| = 0.05), or
    non-monotone B-scaling that fits neither story.
  Note (theory, stated in advance): for B-1 >= 65 the cylinder argument
  makes survivor exponent vectors EXACTLY conditioned-iid, so the
  B=256 arm is also a calibration of the whole pipeline: a SUPPORT
  outcome there would indict the code/ensemble, not Collatz, unless
  independently replicated.  The genuinely open empirical content is
  the size and B-scaling of the finite-B deviation and whether the
  spectrum shape (R) or only the level (L) carries it.

Reproducible: fixed seeds below; exact integer orbit arithmetic;
only the DFT/bootstrap use floating point.
"""
import math
import random
import numpy as np

K = 40
LOG2_3 = math.log2(3.0)
M_TARGET = 4000
POOL = 120_000
BOOT = 500
SHUFFLES = 200
SEED = 20261230


# ---------- exact orbit generation ----------
def survivors_enum(sign, B):
    lo = 1 << (B - 1)
    rows = []
    tried = 0
    for n0 in range(lo + 1, 1 << B, 2):
        tried += 1
        x = n0
        a = [0] * K
        ok = True
        for j in range(K):
            x = 3 * x + sign
            aj = (x & -x).bit_length() - 1
            x >>= aj
            if x < n0:
                ok = False
                break
            a[j] = aj
        if ok:
            rows.append(a)
    return np.array(rows, dtype=np.int64), tried


def survivors_sample(sign, B, seed):
    rng = random.Random(seed)
    lo = 1 << (B - 1)
    rows = []
    tried = 0
    while len(rows) < M_TARGET and tried < 4_000_000:
        n0 = lo + (rng.getrandbits(B - 1) | 1)
        tried += 1
        x = n0
        a = [0] * K
        ok = True
        for j in range(K):
            x = 3 * x + sign
            aj = (x & -x).bit_length() - 1
            x >>= aj
            if x < n0:
                ok = False
                break
            a[j] = aj
        if ok:
            rows.append(a)
    return np.array(rows, dtype=np.int64), tried


# ---------- conditioned-iid null via exact DP ----------
def conditioned_iid_pool(n_pool, seed):
    """Sample a_j iid geometric P(a=j)=2^-j conditioned on
    A_j < j*log2(3) for j=1..K, by backward DP over (j, A)."""
    maxA = int(K * LOG2_3) + 2
    # f[j][A] = P(survive steps j+1..K | current sum A after j steps)
    f = np.zeros((K + 1, maxA + 1))
    f[K, :] = 1.0
    for j in range(K - 1, -1, -1):
        bound = (j + 1) * LOG2_3  # need A + a < bound
        for A in range(maxA + 1):
            if A >= j * LOG2_3 and j > 0:
                continue
            s = 0.0
            a = 1
            while A + a < bound and A + a <= maxA:
                s += (0.5 ** a) * f[j + 1, A + a]
                a += 1
            f[j, A] = s
    p_surv = f[0, 0]
    # CDFs per (j, A)
    rng = np.random.default_rng(seed)
    A_cur = np.zeros(n_pool, dtype=np.int64)
    out = np.zeros((n_pool, K), dtype=np.int64)
    for j in range(K):
        bound = (j + 1) * LOG2_3
        A_old = A_cur.copy()  # snapshot: updated states must not be resampled
        for A in np.unique(A_old):
            idx = np.where(A_old == A)[0]
            a_vals = []
            probs = []
            a = 1
            while A + a < bound and A + a <= maxA:
                a_vals.append(a)
                probs.append((0.5 ** a) * f[j + 1, A + a])
                a += 1
            probs = np.array(probs)
            cdf = np.cumsum(probs / probs.sum())
            u = rng.random(len(idx))
            chosen = np.array(a_vals)[np.searchsorted(cdf, u)]
            out[idx, j] = chosen
            A_cur[idx] = A + chosen
    return out, p_surv


# ---------- spectrum statistics ----------
def band_powers(a):
    """Per-orbit low (h=1..4), high (h=10..20), level (h=1..20) powers,
    plus full mean spectrum P_h."""
    ac = a - a.mean(axis=1, keepdims=True)
    F = np.fft.rfft(ac, axis=1) / math.sqrt(K)
    pw = np.abs(F) ** 2  # [M, K/2+1]
    low = pw[:, 1:5].mean(axis=1)
    high = pw[:, 10:21].mean(axis=1)
    level = pw[:, 1:21].mean(axis=1)
    return low, high, level, pw.mean(axis=0)


def summarize(name, a, tried):
    low, high, level, P = band_powers(a)
    R = low.mean() / high.mean()
    grand = a.mean()
    var = a.var()
    lag1 = ((a[:, :-1] - grand) * (a[:, 1:] - grand)).mean() / var
    prof = a.mean(axis=0)
    print(f"{name}: M={len(a)} starts={tried} p_surv={len(a)/tried:.6f} "
          f"mean_a={grand:.4f} var_a={var:.4f} lag1={lag1:+.4f}")
    print(f"   R={R:.4f}  L={level.mean():.4f}  "
          f"profile first5={prof[:5].mean():.4f} last5={prof[-5:].mean():.4f}")
    print("   P_h h=1..20: " + " ".join(f"{v:.3f}" for v in P[1:21]))
    return dict(name=name, M=len(a), R=R, L=level.mean(), mean_a=grand,
                lag1=lag1, a=a)


def shuffled_R(a, seed):
    rng = np.random.default_rng(seed)
    Rs = []
    for _ in range(SHUFFLES):
        idx = np.argsort(rng.random(a.shape), axis=1)
        sh = np.take_along_axis(a, idx, axis=1)
        low, high, _, _ = band_powers(sh)
        Rs.append(low.mean() / high.mean())
    Rs = np.array(Rs)
    return Rs.mean(), Rs.std()


def main():
    print("=== epsilon / survival-equivalence check ===")
    gaps = [abs(j * LOG2_3 - round(j * LOG2_3)) for j in range(1, K + 1)]
    print(f"min_j<=K |j*log2(3) - round| = {min(gaps):.6f}")
    for B in (22, 32, 48, 256):
        eps = K / (3.0 * (1 << (B - 1)) * math.log(2.0))
        print(f"  B={B}: |log2 prod(1+/-1/(3x_i))| <= {eps:.3e} "
              f"(<< gap: {eps < min(gaps)})")
    print(f"max survivor sum A_K <= floor(K log2 3) = {int(K*LOG2_3)}; "
          f"cylinder-exact for B-1 >= {int(K*LOG2_3)+2}")

    print("\n=== conditioned-iid null pool (exact DP sampler) ===")
    pool, p_surv = conditioned_iid_pool(POOL, SEED)
    print(f"DP survival probability f(0,0) = {p_surv:.6f}")
    null = summarize("iid-cond pool", pool, POOL)
    p_low, p_high, p_level, _ = band_powers(pool)
    p_meana = pool.mean(axis=1)

    def envelope(M, seed):
        rng = np.random.default_rng(seed)
        idx = rng.integers(0, POOL, size=(BOOT, M))
        Rb = p_low[idx].mean(axis=1) / p_high[idx].mean(axis=1)
        Lb = p_level[idx].mean(axis=1)
        Mb = p_meana[idx].mean(axis=1)
        q = lambda v: (np.quantile(v, 0.005), np.median(v),
                       np.quantile(v, 0.995), v.std())
        return q(Rb), q(Lb), q(Mb)

    print("\n=== actual arms ===")
    arms = []
    a, t = survivors_enum(+1, 22);  arms.append(summarize("3n+1 B=22 enum", a, t))
    a, t = survivors_sample(+1, 32, SEED + 1);  arms.append(summarize("3n+1 B=32", a, t))
    a, t = survivors_sample(+1, 48, SEED + 2);  arms.append(summarize("3n+1 B=48", a, t))
    a, t = survivors_sample(+1, 256, SEED + 3); arms.append(summarize("3n+1 B=256", a, t))
    a, t = survivors_enum(-1, 22);  arms.append(summarize("3n-1 B=22 enum", a, t))
    a, t = survivors_sample(-1, 256, SEED + 4); arms.append(summarize("3n-1 B=256", a, t))

    print("\n=== comparison vs conditioned-iid envelope (central 99%) ===")
    results = {}
    for i, arm in enumerate(arms):
        (rlo, rmed, rhi, rsd), (llo, lmed, lhi, lsd), (mlo, mmed, mhi, msd) = \
            envelope(arm["M"], SEED + 100 + i)
        zR = (arm["R"] - rmed) / rsd
        inside = rlo <= arm["R"] <= rhi
        print(f"{arm['name']}: R={arm['R']:.4f} null99%=[{rlo:.4f},{rhi:.4f}] "
              f"median={rmed:.4f} sd={rsd:.4f} z={zR:+.2f} inside={inside}")
        print(f"   L={arm['L']:.4f} null99%=[{llo:.4f},{lhi:.4f}] "
              f"z={(arm['L']-lmed)/lsd:+.2f} | mean_a={arm['mean_a']:.4f} "
              f"null99%=[{mlo:.4f},{mhi:.4f}] z={(arm['mean_a']-mmed)/msd:+.2f}")
        results[arm["name"]] = dict(inside=inside, z=zR, halfwidth=(rhi - rlo) / 2)

    print("\n=== shuffled controls (temporal order destroyed) ===")
    for i, arm in enumerate(arms):
        m, s = shuffled_R(arm["a"], SEED + 200 + i)
        print(f"{arm['name']}: shuffled R = {m:.4f} +- {s:.4f} "
              f"(actual R = {arm['R']:.4f})")

    print("\n=== pre-registered verdict ===")
    r256 = results["3n+1 B=256"]
    r256m = results["3n-1 B=256"]
    if r256["halfwidth"] > 0.05:
        print("UNDECIDED: envelope half-width > 0.05 (underpowered).")
    elif (not r256["inside"]) and abs(r256["z"]) > 5 and r256m["inside"]:
        print("SUPPORT H_structure by pre-registered criteria "
              "(but see header: B=256 is cylinder-exact, so first "
              "suspect code/ensemble and replicate independently).")
    elif r256["inside"] and r256m["inside"]:
        print("BREAK H_structure in this ensemble: B=256 spectra of both "
              "maps agree with conditioned iid; any small-B deviation is "
              "finite-bit memory, judged by the B-scaling above.")
    else:
        print("UNDECIDED: pattern fits neither pre-registered story "
              "(e.g. deviation shared with 3n-1).")


if __name__ == "__main__":
    main()
