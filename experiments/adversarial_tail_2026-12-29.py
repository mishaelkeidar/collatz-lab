#!/usr/bin/env python3
"""
Adversarial attack 1: tail model for tau (block stopping time).

Journal claim (status: formal asymptotic derivation + numeric fit,
NOT a rigorous error bound; Spitzer/Bahadur-Rao quoted):
  Pr(tau>n) ~ C_tau * rho^n * n^(-3/2) * (1 + c1/n + Pi_n^tau + c2/n^2 + ...)
  rho ~= 0.86374, C_tau ~= 2.436706978, c1 ~= -10.601402 (+-0.000030 Abel),
  c2 ~= 181 +- 6 (scale-dependent effective coefficient, not a clean constant).

Attack: independent exact DP for the density model, no use of journal code.
Block step: U=t+1>=1 with P(U=u)=2^-u, s>=1 with P(s)=2^-s, independent.
Excess xi = s - beta*U, beta=log2(3/2). tau>n iff all partial sums <= 0
(density model; the +C affine term contributes density zero, per journal).
State F[Utot,Stot]; transition is separable geometric convolution,
done exactly (positive arithmetic) with IIR lfilter along each axis:
  G[U] = sum_{u>=1} F[U-u] 2^-u  satisfies G[U] = (F[U-1]+G[U-1])/2.
Mask Stot > beta*Utot after each step (killing).
Truncation Utot <= 8n+100: surviving paths have U/n ~ 2.6; mass beyond
8n is far below the surviving mass rho^n (checked by doubling at n=100).
"""
import math
import numpy as np
from scipy.signal import lfilter
from scipy.optimize import minimize_scalar

BETA = math.log2(1.5)


def rho_exact():
    # rho = min_kappa f(kappa), f from journal (Cramer function of block step)
    def logf(k):
        return (-math.log(2**(k+1)-1) + k*math.log(1.5)
                - math.log(2 - 1.5**k))
    res = minimize_scalar(logf, bounds=(0.01, 0.99), method="bounded",
                          options={"xatol": 1e-15})
    return math.exp(res.fun), res.x


RHO, KAPPA0 = rho_exact()   # ~= 0.863744281224, kappa0 ~= 0.524205069218
C_TAU = 2.436706978    # journal extra5/extra6
C1 = -10.601402        # journal Abel value


def dp_tau(N, umax_factor=8):
    """Return array P[n]=Pr(tau>n) for n=0..N in the density model."""
    Umax = umax_factor * N + 100
    Smax = int(BETA * Umax) + 2
    F = np.zeros((Umax + 1, Smax + 1))
    F[0, 0] = 1.0
    # mask[U,S] = S <= beta*U
    U = np.arange(Umax + 1)[:, None]
    S = np.arange(Smax + 1)[None, :]
    mask = (S <= BETA * U)
    P = [1.0]
    for n in range(1, N + 1):
        # crop to reachable box to save time: U<=8n+100 handled by full grid
        F = lfilter([0.0, 0.5], [1.0, -0.5], F, axis=0)
        F = lfilter([0.0, 0.5], [1.0, -0.5], F, axis=1)
        F *= mask
        P.append(F.sum())
    return np.array(P)


def analytic_P1():
    # sum_u 2^-u * P(s <= beta u) = sum_u 2^-u (1 - 2^-floor(beta u))
    return sum(2.0**-u * (1 - 2.0**-math.floor(BETA * u)) for u in range(1, 300))


def brute_P2():
    tot = 0.0
    for u1 in range(1, 80):
        for s1 in range(1, 80):
            if s1 > BETA * u1:
                continue
            p1 = 2.0**(-u1 - s1)
            for u2 in range(1, 80):
                # P(s2 <= beta(u1+u2)-s1)
                lim = math.floor(BETA * (u1 + u2) - s1)
                if lim >= 1:
                    tot += p1 * 2.0**-u2 * (1 - 2.0**-lim)
    return tot


def main():
    N = 250
    P = dp_tau(N)
    print(f"DP done N={N}")
    print(f"P1 DP={P[1]:.12f} analytic={analytic_P1():.12f} "
          f"diff={abs(P[1]-analytic_P1()):.2e}  (journal non-descent 1 run: 0.286275)")
    print(f"P2 DP={P[2]:.12f} brute={brute_P2():.12f} diff={abs(P[2]-brute_P2()):.2e}")
    assert abs(P[1] - analytic_P1()) < 1e-12
    assert abs(P[2] - brute_P2()) < 1e-10
    assert np.all(np.diff(P) < 0), "tau tail must strictly decrease"
    print("Pr(tau>n) strictly decreasing, >0 for all n<=250: min P250 =", P[250])

    # truncation check at n=100 with doubled Umax factor
    P100_wide = dp_tau(100, umax_factor=16)[100]
    print(f"truncation check P100: factor8={P[100]:.15e} factor16={P100_wide:.15e} "
          f"rel.diff={abs(P[100]-P100_wide)/P[100]:.2e}")

    n = np.arange(N + 1)
    print(f"rho from Cramer min: rho={RHO:.12f} kappa0={KAPPA0:.12f} "
          f"(journal rho~=0.86374, kappa0~=0.52421)")
    # raw ratio estimate is biased by the (1+c1/n) factor: +|c1|/n^2 relative
    ratio = P[1:] / P[:-1] * (n[1:] / np.maximum(n[:-1], 1))**1.5
    print("raw rho estimate from ratio at n=50,100,150,200,250:",
          [f"{ratio[k-1]:.6f}" for k in (50, 100, 150, 200, 250)],
          " (biased high, as predicted)")
    rho = RHO
    R = P[1:] * n[1:]**1.5 / rho**n[1:]
    print("R_n: " + " ".join(f"R{k}={R[k-1]:.6f}" for k in (50, 100, 150, 200, 250)))
    print("journal: R100=2.210, R600=2.393, C_tau=2.436707")

    # monotonicity attack on R_n (naive monotone convergence to C_tau)
    dR = np.diff(R)
    dec = np.where(dR < 0)[0]
    print(f"\nR_n decreases at {len(dec)} of {len(dR)} steps n=2..250; "
          f"smallest increment {dR.min():.3e} at n={np.argmin(dR)+2}")
    print("first decrease steps (n where R_n<R_{n-1}):", (dec[:15] + 2).tolist())

    # implied c2(n) fixing journal C_tau, c1: c2_implied = n^2 (R_n/C -1 -c1/n)
    print("\nimplied c2(n) with C,c1 fixed at journal values (Pi_n omitted):")
    for k in (30, 50, 75, 100, 125, 150, 175, 200, 225, 250):
        c2i = k*k * (R[k-1]/C_TAU - 1 - C1/k)
        print(f"  n={k:4d}  R={R[k-1]:.6f}  c2_implied={c2i:9.2f}")
    c2_all = n[1:]**2 * (R/C_TAU - 1 - C1/n[1:])
    for lo, hi in [(50, 100), (100, 150), (150, 200), (200, 250)]:
        seg = c2_all[lo-1:hi]
        print(f"  c2_implied n in [{lo},{hi}]: min={seg.min():.1f} max={seg.max():.1f} "
              f"mean={seg.mean():.1f} sd={seg.std():.1f}")

    # window fits R_n = C + B/n + D/n^2 (linear), c1=B/C, c2=D/C; no Pi term
    print("\nwindow fits without Pi_n (the naive 3-parameter fit):")
    for lo, hi in [(30, 80), (50, 100), (80, 150), (100, 200), (150, 250), (50, 250)]:
        x = 1.0 / n[lo:hi+1]
        A = np.vstack([np.ones_like(x), x, x*x]).T
        coef, *_ = np.linalg.lstsq(A, R[lo-1:hi], rcond=None)
        pred = A @ coef
        rms = np.sqrt(np.mean((pred - R[lo-1:hi])**2))
        print(f"  n=[{lo},{hi}]: C={coef[0]:.6f} c1={coef[1]/coef[0]:.4f} "
              f"c2={coef[2]/coef[0]:.1f} residRMS={rms:.2e} "
              f"pred R250={coef[0]+coef[1]/250+coef[2]/250**2:.6f} (true {R[249]:.6f})")

    # fit without c2 at all
    print("\nwindow fits R_n=C+B/n only:")
    for lo, hi in [(50, 100), (100, 200), (150, 250)]:
        x = 1.0 / n[lo:hi+1]
        A = np.vstack([np.ones_like(x), x]).T
        coef, *_ = np.linalg.lstsq(A, R[lo-1:hi], rcond=None)
        rms = np.sqrt(np.mean((A@coef - R[lo-1:hi])**2))
        print(f"  n=[{lo},{hi}]: C={coef[0]:.6f} c1={coef[1]/coef[0]:.4f} residRMS={rms:.2e}")

    # extrapolation attack: fit on n<=100, predict n=250; journal model pred
    x = 1.0 / n[50:101]
    A = np.vstack([np.ones_like(x), x, x*x]).T
    coef, *_ = np.linalg.lstsq(A, R[49:100], rcond=None)
    pred250 = coef[0] + coef[1]/250 + coef[2]/250**2
    journal_pred = C_TAU * (1 + C1/250 + 181/250**2)
    print(f"\nextrapolation to n=250: fit[50,100] pred={pred250:.6f} err={pred250-R[249]:+.6f}; "
          f"journal (C,c1,c2=181, no Pi) pred={journal_pred:.6f} err={journal_pred-R[249]:+.6f}; "
          f"true R250={R[249]:.6f}")

    # sensitivity: c1 uncertainty +-0.00003 (journal Abel) vs c2 at n=250
    print(f"\nsensitivity at n=250: dc1=3e-5 shifts R by {C_TAU*3e-5/250:.2e}; "
          f"dc2=6 shifts R by {C_TAU*6/250**2:.2e}; "
          f"rho 5-digit rounding (5e-6) shifts R250 by factor "
          f"{(1+5e-6/RHO)**250-1:.2e} relative")


if __name__ == "__main__":
    main()
