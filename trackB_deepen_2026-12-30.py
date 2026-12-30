#!/usr/bin/env python3
"""
Track B deepen (2026-12-30): weighted transfer operator / pressure function.

Pre-registered falsifiable criteria (stated before the checks below):
 C1  Unrestricted operator eigenvalue Z(t)=sum_a 2^-a e^{t a}=e^t/(2-e^t)
     matches truncated sum + exact geometric tail to <1e-12 at sample t.
 C2  Accelerated-step Cramer function f_acc(k)=3^k/(2^{k+1}-1) is minimized
     at k*= -log2(1-1/alpha)-1, alpha=log2(3), with min value 2^{-I(alpha)},
     I(alpha)=alpha-H(q_alpha)=0.0793186... bits. Mismatch >1e-12 fails.
 C3  Stage-clock Cramer f_stage(k)=[1/(2^{k+1}-1)]*(3/2)^k/(2-(3/2)^k)
     minimized at kappa0=0.5242050692..., rho=0.8637442812... (journal),
     and renewal identity G_k(1/f_acc(k))=1 exactly (numeric <1e-12).
 C4  Finite-horizon pressure roots W_s(d)=1, W_s(d)=sum_{surviving words,
     length s} 2^{-d(A+1)}, reproduce journal 0.7747/0.8453/0.8880/0.9140
     at s=20/40/80/160 (tol 5e-4), keep increasing, and at s=5120 lie in
     (0.947, delta*), delta*=H(q_alpha)/alpha=0.9499555...
     If root(5120)<0.92, the claim "0.914 is only a finite-s approximant,
     limit delta*" is falsified. Also log W_s(delta*)/log s in [-1.45,-1.25]
     at s=5120 (predicted -> -3/2 ballot factor).
 C5  Constrained pressure P_S(d)=ln3*(delta*-d) for d<=1+k*,
     =-log(2^d-1) for d>=1+k*: DP log W_s(d)/s at s=5120 within 0.01.
 C6  3n-1 control: cycles {1} (a=1), {5,7} (a=1,2) verified; every tested
     exponent word is realized by exactly one odd residue class modulo
     2^{A+1} for BOTH signs (same exponent law / same pressure).
 C7  Endpoint rates: stage P_n^{1/n} -> rho, accelerated
     P_m^{acc,1/m} -> 2^{-I(alpha)}=0.9465046..., distinct from rho.
     (Two clocks; conflating them is the error this session guards against.)
 C8  H(q_mu)/mu -> delta* as mu -> alpha- (dimension lower-bound ratios).

Floating-point computation = numerical evidence, not proof.
"""
import math
from math import log, log2, exp, floor, lgamma

LN2 = log(2.0)
ALPHA = log2(3.0)                 # log2(3)
R_STAR = 1.0 - 1.0 / ALPHA        # geometric ratio of q_alpha
# q_alpha(a) = (1-r) r^{a-1}, mean alpha; entropy in bits:
H_ALPHA = -(log2(1 - R_STAR) + (ALPHA - 1) * log2(R_STAR))
DELTA_STAR = H_ALPHA / ALPHA
I_ALPHA_BITS = ALPHA - H_ALPHA
KAPPA_STAR = -log2(R_STAR) - 1.0  # accelerated-clock minimizer

print(f"alpha={ALPHA:.15f} r*={R_STAR:.15f} H(q_alpha)={H_ALPHA:.15f} bits")
print(f"delta*=H/alpha={DELTA_STAR:.15f} I(alpha)={I_ALPHA_BITS:.15f} bits "
      f"kappa*={KAPPA_STAR:.15f}")

# ---------------------------------------------------------------- C1
print("\nC1 unrestricted eigenvalue Z(t)=e^t/(2-e^t)")
for t in (-0.5, 0.0, 0.3, 0.6):
    ratio = exp(t) / 2.0
    trunc = sum(ratio ** a for a in range(1, 200))
    tail = ratio ** 200 / (1 - ratio)          # exact geometric tail a>=200
    closed = exp(t) / (2 - exp(t))
    print(f"  t={t:+.1f} Z={closed:.15f} trunc+tail={trunc+tail:.15f}")
    assert abs(trunc + tail - closed) < 1e-12

# mean of q_t is P'(t); at t=(1-delta)ln2 eigenvalue is 1/(2^delta-1)
for d in (0.5, DELTA_STAR, 1.0, 1.5):
    z = exp((1 - d) * LN2) / (2 - exp((1 - d) * LN2))
    assert abs(z - 1.0 / (2 ** d - 1)) < 1e-12
print("  dimension parametrization: Z((1-d)ln2)=1/(2^d-1)  OK")

# ---------------------------------------------------------------- C2
def f_acc(k):
    return 3.0 ** k / (2.0 ** (k + 1) - 1.0)

print("\nC2 accelerated Cramer f_acc(k)=3^k/(2^{k+1}-1)")
print(f"  f_acc(0)={f_acc(0):.15f} f_acc(1)={f_acc(1):.15f} "
      f"f_acc(k*)={f_acc(KAPPA_STAR):.15f} 2^-I={2**(-I_ALPHA_BITS):.15f}")
assert abs(f_acc(0) - 1) < 1e-15 and abs(f_acc(1) - 1) < 1e-15
assert abs(f_acc(KAPPA_STAR) - 2 ** (-I_ALPHA_BITS)) < 1e-12
# q_{k*} mean: geometric ratio 2^{-(1+k*)} = r*, mean 1/(1-r*) = alpha
assert abs(2 ** (-(1 + KAPPA_STAR)) - R_STAR) < 1e-15
assert abs(1 / (1 - R_STAR) - ALPHA) < 1e-15
# minimum check on a grid
grid_min = min(f_acc(k / 1000) for k in range(-500, 2000))
assert grid_min >= f_acc(KAPPA_STAR) - 1e-12
print(f"  grid min={grid_min:.12f} >= f_acc(k*)  OK; "
      f"rate/step={f_acc(KAPPA_STAR):.10f}")

# ---------------------------------------------------------------- C3
def f_stage(k):
    return (1.0 / (2.0 ** (k + 1) - 1.0)) * ((1.5 ** k) / (2 - 1.5 ** k))

def dlog_f_stage(k):
    return (-LN2 * 2.0 ** (k + 1) / (2.0 ** (k + 1) - 1.0)
            + log(1.5)
            + log(1.5) * 1.5 ** k / (2 - 1.5 ** k))

lo, hi = 0.0, 1.0
for _ in range(200):
    mid = (lo + hi) / 2
    if dlog_f_stage(mid) < 0:
        lo = mid
    else:
        hi = mid
KAPPA0 = (lo + hi) / 2
RHO = f_stage(KAPPA0)
print("\nC3 stage Cramer f_stage")
print(f"  kappa0={KAPPA0:.13f} rho={RHO:.13f} log rho={log(RHO):.13f}")
print(f"  f_stage(0)={f_stage(0):.15f} f_stage(1)={f_stage(1):.15f}")
assert abs(KAPPA0 - 0.5242050692) < 1e-9
assert abs(RHO - 0.8637442812) < 1e-9
assert abs(f_stage(0) - 1) < 1e-15 and abs(f_stage(1) - 1) < 1e-15
# renewal identity: G_k(z)= [1/(2^{k+1}-1)] * w/(1-w), w=z*3^k/2^{k+1};
# G_k(1/f_acc(k)) = 1  (stage generating function at step-fugacity 1/f_acc)
for k in (0.0, KAPPA_STAR, KAPPA0, 1.0):
    z = 1.0 / f_acc(k)
    w = z * 3.0 ** k / 2.0 ** (k + 1)
    G = (1.0 / (2.0 ** (k + 1) - 1.0)) * w / (1 - w)
    print(f"  k={k:.6f} G_k(1/f_acc(k))={G:.15f}")
    assert abs(G - 1.0) < 1e-12
# tilted stage means under kappa0 (journal: E_Q[U]=2.62063, E_Q[s]=1.53297)
rU = 1.5 ** KAPPA0 / 2.0
rs = 2.0 ** (-(KAPPA0 + 1))
print(f"  E_Q[U]={1/(1-rU):.6f} E_Q[s]={1/(1-rs):.6f} "
      f"rho^(1/E_Q[U])={RHO**(1-rU):.6f} vs 2^-I={2**(-I_ALPHA_BITS):.6f}")

# ---------------------------------------------------------------- C4/C5
# DP over A for q_alpha-probability of surviving words (A_j<=j*alpha all j).
# dp[A] = Prob_q(survive to length s and A_s=A). Transition convolution with
# geometric q(k)=(1-r)r^{k-1} via recurrence nd[B]=r*nd[B-1]+(1-r)*dp[B-1].
# log W_s(d) recovered by change of measure:
#   count(A) 2^{-d(A+1)}: log count(A)=log dp[A]-s log(1-r)-(A-s)log r.
TARGETS = [20, 40, 80, 160, 320, 640, 1280, 2560, 5120]
JOURNAL_ROOTS = {20: 0.7747, 40: 0.8453, 80: 0.8880, 160: 0.9140}
r = R_STAR
dp = [0.0, 1.0]           # s=0: dp[0]=1 (index=A); pad as needed
dp = [1.0] + [0.0] * 4
snapshots = {}
for s in range(1, max(TARGETS) + 1):
    cap = floor(s * ALPHA)
    nd = [0.0] * (cap + 2)
    val = 0.0
    omr = 1 - r
    for B in range(s, cap + 1):
        if B == s:
            val = omr * (dp[s - 1] if s - 1 < len(dp) else 0.0)
        else:
            val = r * val + omr * (dp[B - 1] if B - 1 < len(dp) else 0.0)
        nd[B] = val
    dp = nd
    if s in TARGETS:
        snapshots[s] = dp[:]

def logW(s, d):
    dp_s = snapshots[s]
    terms = []
    base = -s * log(1 - r) + s * log(r)   # -s log(1-r) -(A-s)log r = base -A log r
    for A, c in enumerate(dp_s):
        if c > 0:
            terms.append(log(c) + base - A * log(r) - d * (A + 1) * LN2)
    m = max(terms)
    return m + log(sum(exp(t - m) for t in terms))

print("\nC4 finite-horizon pressure roots W_s(d)=1 (surviving words)")
roots = {}
for s in TARGETS:
    lo, hi = 0.0, 1.5
    for _ in range(60):
        mid = (lo + hi) / 2
        if logW(s, mid) > 0:
            lo = mid
        else:
            hi = mid
    roots[s] = (lo + hi) / 2
    lw = logW(s, DELTA_STAR)
    print(f"  s={s:5d} root={roots[s]:.6f} logW_s(delta*)={lw:9.4f} "
          f"logW/log s={lw/log(s):.4f} surv_q={sum(snapshots[s]):.6f}")
    if s in JOURNAL_ROOTS:
        assert abs(roots[s] - JOURNAL_ROOTS[s]) < 5e-4, s
assert all(roots[TARGETS[i]] < roots[TARGETS[i + 1]]
           for i in range(len(TARGETS) - 1)), "roots increasing"
assert 0.947 < roots[5120] < DELTA_STAR, roots[5120]
ratio = logW(5120, DELTA_STAR) / log(5120)
assert -1.45 < ratio < -1.25, ratio
print(f"  root(5120)={roots[5120]:.6f} in (0.947, delta*={DELTA_STAR:.6f}); "
      f"0.914 was s=160 finite-horizon value, NOT the limit. OK")

def P_S(d):
    if d <= 1 + KAPPA_STAR:
        return log(3.0) * (DELTA_STAR - d)
    return -log(2.0 ** d - 1.0)

print("\nC5 constrained pressure P_S(d) vs DP log W_s(d)/s at s=5120")
for d in (0.5, DELTA_STAR, 1.0, 1.2, 1 + KAPPA_STAR, 1.6):
    approx = logW(5120, d) / 5120
    print(f"  d={d:.6f} P_S={P_S(d):+.6f} DP={approx:+.6f} diff={approx-P_S(d):+.6f}")
    assert abs(approx - P_S(d)) < 0.01
# survival probability (accelerated coefficient tau): W_s(1)*2 = Prob(tau_coef>s)
# since W_s(1)=sum 2^{-(A+1)} = (1/2) sum 2^{-A}. Rate -I_nat, poly s^-3/2:
I_NAT = I_ALPHA_BITS * LN2
poly = (logW(5120, 1.0) + I_NAT * 5120) / log(5120)
print(f"  (log W_5120(1)+I_nat*5120)/log(5120)={poly:.4f} (predicted -> -3/2)")
assert -1.75 < poly < -1.25

# weighted-space operator norm bound (deficit operator, d<1+kappa*):
# sup_d sum_{a<=d+alpha} 2^{-d a} e^{eta(alpha-a)} <= exp(P_S(d)),
# eta=-log r* - d ln2. Check numeric approach from below as d grows.
print("\n  weighted deficit-operator row sums -> exp(P_S(d)) from below")
for d in (0.5, DELTA_STAR, 1.0):
    eta = -log(R_STAR) - d * LN2
    for D in (0.0, 5.0, 20.0):
        amax = floor(D + ALPHA)
        row = sum(2.0 ** (-d * a) * exp(eta * (ALPHA - a))
                  for a in range(1, amax + 1))
        assert row <= exp(P_S(d)) + 1e-12
    print(f"  d={d:.6f} exp(P_S)={exp(P_S(d)):.10f} row(D=20)={row:.10f}")

# ---------------------------------------------------------------- C6
print("\nC6 3n-1 control")
def step_pm(x, sign):
    v = 3 * x + sign
    a = (v & -v).bit_length() - 1
    return v >> a, a

# cycles of 3n-1: 1 -> 1 (a=1); 5 -> 7 -> 5 (a=1,2)
assert step_pm(1, -1) == (1, 1)
assert step_pm(5, -1) == (7, 1) and step_pm(7, -1) == (5, 2)
print("  3n-1 cycles: {1} a=(1,) mean 1; {5,7} a=(1,2) mean 1.5 < alpha")
# word realization: exactly one odd residue mod 2^{A+1} for both signs
for word in [(1,), (2,), (1, 2, 1), (3, 1, 1, 2), (1, 1, 1, 1, 1)]:
    A = sum(word)
    mod = 2 ** (A + 1)
    for sign in (+1, -1):
        hits = []
        for x in range(1, mod, 2):
            y, ok = x, True
            for a_want in word:
                y, a_got = step_pm(y, sign)
                if a_got != a_want:
                    ok = False
                    break
            if ok:
                hits.append(x)
        assert len(hits) == 1, (word, sign, hits)
    print(f"  word {word} A={A}: exactly 1 odd class mod {mod} for 3n+1 and 3n-1")

# ---------------------------------------------------------------- C7
print("\nC7 endpoint rates, two clocks")
def log_binom_pmf_neg(A, n):
    # P(sum of n Geom(1/2) on {1..} equals A) = C(A-1,n-1) 2^{-A}
    return (lgamma(A) - lgamma(n) - lgamma(A - n + 1) - A * LN2)

# accelerated: P_m^acc = Prob(A_m < m alpha)
for m in (50, 100, 200, 400):
    cap = ceil_m = math.ceil(m * ALPHA) - 1   # A <= ceil(m alpha)-1  <=> A<m alpha
    terms = [log_binom_pmf_neg(A, m) for A in range(m, cap + 1)]
    mx = max(terms)
    logP = mx + log(sum(exp(t - mx) for t in terms))
    print(f"  acc m={m:4d} P={exp(logP):.6e} P^(1/m)={exp(logP/m):.6f} "
          f"(limit 2^-I={2**(-I_ALPHA_BITS):.6f})")
    if m == 400:
        # prefactor m^-1/2: log-rate error O(log m / m)
        assert abs(logP / m + I_ALPHA_BITS * LN2) < 0.01

# stage: P_n = Prob(S_n<0), M,D iid negbin(n): S_n<0 <=> M+D < M alpha
# <=> D < M*(alpha-1). Sum over M.
for n in (25, 50, 100):
    total = 0.0
    for M in range(n, 40 * n):
        pM = exp(log_binom_pmf_neg(M, n))
        if pM < 1e-300:
            continue
        dmax = math.ceil(M * (ALPHA - 1)) - 1   # D<=dmax <=> D<M(alpha-1)
        if dmax < n:
            continue
        terms = [log_binom_pmf_neg(D, n) for D in range(n, dmax + 1)]
        mx = max(terms)
        pD = exp(mx) * sum(exp(t - mx) for t in terms)
        total += pM * pD
    print(f"  stage n={n:4d} P={total:.6e} P^(1/n)={total**(1/n):.6f} "
          f"(limit rho={RHO:.6f})")
    if n == 100:
        # Bahadur-Rao prefactor C/sqrt(n): log-rate error O(log n / n)
        assert abs(log(total) / n - log(RHO)) < 0.03

# ---------------------------------------------------------------- C8
print("\nC8 dimension lower-bound ratios H(q_mu)/mu, mu -> alpha-")
def H_geo_bits(mu):
    rr = 1 - 1 / mu
    return -(log2(1 - rr) + (mu - 1) * log2(rr))

prev = 0
for mu in (1.2, 1.4, 1.5, 1.57, 1.584, ALPHA):
    val = H_geo_bits(mu) / mu
    print(f"  mu={mu:.6f} H/mu={val:.6f}")
    assert val > prev
    prev = val
assert abs(H_geo_bits(ALPHA) / ALPHA - DELTA_STAR) < 1e-15
# delta* = 1 - I(alpha)/alpha
assert abs(DELTA_STAR - (1 - I_ALPHA_BITS / ALPHA)) < 1e-15
print(f"  delta*=1-I(alpha)/alpha={1-I_ALPHA_BITS/ALPHA:.15f}  OK")

print("\nALL CHECKS PASSED")
