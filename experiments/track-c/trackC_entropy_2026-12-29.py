#!/usr/bin/env python3
"""Track C entropy checks, 2026-12-29. Deterministic seed.
Theory: a_i iid P(a)=2^-a under Haar/natural density (fixed block length).
Empirics: (i) fixed-horizon many large starts, (ii) long orbits to 1,
(iii) exact large-deviation probabilities via binomial identity.
"""
import math, random
from collections import Counter

rng = random.Random(20261229)
ALPHA = math.log2(3)

def H_of_counts(counts):
    N = sum(counts.values())
    return -sum((c/N)*math.log2(c/N) for c in counts.values() if c)

def mm_correction(K, N):
    # Miller-Madow plug-in bias approx -(K-1)/(2 N ln 2) bits
    return (K-1)/(2*N*math.log(2))

def accel_step(x):
    y = 3*x+1
    a = (y & -y).bit_length()-1  # v2(y)
    return y >> a, a

print("=== THEORY ===")
# H(p)=E[a]=2 exactly; grouped alphabet 1..7,>=8
p_group = [2.0**-a for a in range(1,8)] + [2.0**-7]  # P(a>=8)=2^-7
H_group = -sum(p*math.log2(p) for p in p_group)
print(f"log2(3) alpha          = {ALPHA:.12f}")
print(f"E[a]=H(a)              = 2 bits/accel step (exact)")
print(f"E[orig steps/accel]    = E[a+1] = 3")
print(f"entropy/orig step      = {2/3:.12f} bits")
print(f"drift log2 mult/accel  = alpha-2 = {ALPHA-2:.12f}")
print(f"drift/orig step        = {(ALPHA-2)/3:.12f}")
print(f"grouped H(1..7,>=8)    = {H_group:.12f} bits (tail grouped)")

def H_geom_mean(mu):
    # geometric on {1,2,...} with mean mu: H = log2 mu + (mu-1)log2(mu/(mu-1))
    return math.log2(mu) + (mu-1)*math.log2(mu/(mu-1))

for mu in [1.0+1e-12, 1.2, 1.4, ALPHA, 1.8, 2.0, 3.0]:
    if mu > 1.000001:
        H = H_geom_mean(mu); I = mu - H  # D(q_mu||p)=E_q[a]-H(q), bits
        print(f"mu={mu:.6f}  H(q_mu)={H:.9f}  I=D={I:.9f} bits/step  factor/step={2**-I:.9f}")
H_alpha = H_geom_mean(ALPHA); I_alpha = ALPHA - H_alpha
print(f"at alpha: H={H_alpha:.12f}, deficit vs 2 = {2-H_alpha:.12f}, "
      f"I={I_alpha:.12f} bits/accel, 2^-I={2**-I_alpha:.12f}")
print(f"dim (sequence metric 2^-n) sup H s.t. mean<=alpha = {H_alpha:.9f} of max 2")
print(f"dim in Z2 (cylinder bits ~ alpha*n) = H/alpha = {H_alpha/ALPHA:.9f}")
print(f"all-ones segment: H=0, mean=1, D=1 bit/step, density 2^-n, growth (3/2)^n")

print("\n=== CYLINDER / INVERSE-BRANCH CHECKS ===")
# Proportion of odd residues mod 2^12 with given exponent pattern = 2^-A
for pat in [(1,), (2,), (1,1), (1,2), (2,1), (3,1,2), (1,1,1,1), (4,3)]:
    A = sum(pat); cnt = 0; tot = 0
    for x in range(1, 1 << 12, 2):
        tot += 1; y = x; ok = True
        for a in pat:
            y, aa = accel_step(y)
            if aa != a: ok = False; break
        cnt += ok
    print(f"pattern {pat}: count {cnt}/{tot} = {cnt/tot:.6f}, 2^-A = {2.0**-A:.6f}")
    assert cnt/tot == 2.0**-A
# Inverse branch: y odd, a>=1 -> x=(2^a y-1)/3 in Z2; check on integers
# where 2^a y = 1 mod 3 (choose y accordingly), then T(x)=y, v2=a.
for a in range(1, 9):
    for y in range(1, 200, 2):
        if (2**a * y - 1) % 3 == 0:
            x = (2**a * y - 1)//3
            yy, aa = accel_step(x)
            assert yy == y and aa == a and x % 2 == 1
print("inverse-branch integer checks passed (a=1..8)")

print("\n=== EXACT LD: P(A_n <= n*alpha), A_n=sum of iid Geom(1/2) ===")
# Identity: P(A_n<=m)=P(Bin(m,1/2)>=n)
def binom_tail(m, n):
    return sum(math.comb(m, k) for k in range(n, m+1)) / 2**m
theta = math.log(2*(1-1/ALPHA))          # natural tilt, negative
sig2 = ALPHA*(ALPHA-1)                    # Var under q_alpha
for n in [10, 20, 50, 100, 200, 500]:
    m = int(n*ALPHA)                      # floor; A_n<=n alpha iff A_n<=m
    P = binom_tail(m, n)
    rate = -math.log2(P)/n
    # lattice Bahadur-Rao prefactor (standard, cited not proved here)
    P_br = 2**(-n*I_alpha) / ((1-math.exp(theta))*math.sqrt(2*math.pi*n*sig2))
    print(f"n={n:4d} m={m:4d} P={P:.6e} rate={rate:.6f} bits (I={I_alpha:.6f}) "
          f"P/P_BR={P/P_br:.4f}")
print(f"theta={theta:.9f}, sigma_alpha^2={sig2:.9f}")

print("\n=== EMPIRICAL 1: fixed horizon, many large starts ===")
M, NSTEP, BITS = 4000, 100, 512
all_a = []; per_start_mean = []; grouped = Counter(); pairs = Counter()
maxA = 0; frac_le = {20:0, 50:0, 100:0}
for _ in range(M):
    x = rng.getrandbits(BITS) | (1 << (BITS-1)) | 1
    seq = []
    for _ in range(NSTEP):
        x, a = accel_step(x); seq.append(a)
    all_a += seq; per_start_mean.append(sum(seq)/NSTEP)
    maxA = max(maxA, sum(seq))
    for h in frac_le:
        if sum(seq[:h]) <= h*ALPHA: frac_le[h] += 1
    g = [min(a, 8) for a in seq]
    grouped.update(g); pairs.update(zip(g, g[1:]))
N = len(all_a); cnt = Counter(all_a)
mean_a = sum(all_a)/N
H_plug = H_of_counts(cnt)
print(f"M={M} starts ({BITS}-bit odd), {NSTEP} accel steps each, N={N}, max sum A={maxA} (<<{BITS})")
print(f"mean a = {mean_a:.6f} (theory 2; sd of mean ~ {math.sqrt(2/N):.6f} if iid, Var=2)")
for a in range(1, 9):
    print(f"  freq a={a}: {cnt[a]/N:.6f}  theory {2.0**-a:.6f}")
print(f"  freq a>=9: {sum(c for a,c in cnt.items() if a>=9)/N:.6f}  theory {2.0**-8:.6f}")
print(f"max a observed = {max(all_a)}, distinct values K={len(cnt)}")
print(f"plug-in H = {H_plug:.6f} bits; Miller-Madow +{mm_correction(len(cnt),N):.2e} "
      f"-> {H_plug+mm_correction(len(cnt),N):.6f} (theory 2)")
Hg = H_of_counts(grouped)
print(f"grouped H(1..7,>=8) plug-in = {Hg:.6f} (theory {H_group:.6f}), "
      f"MM +{mm_correction(8,N):.2e}")
Hpair = H_of_counts(pairs); Np = sum(pairs.values())
print(f"grouped pair H(a_i,a_i+1) plug-in = {Hpair:.6f} (theory {2*H_group:.6f}), "
      f"MM +{mm_correction(64,Np):.2e} -> {Hpair+mm_correction(64,Np):.6f}")
print(f"grouped conditional H(next|cur) est = {Hpair-Hg:.6f} (theory {H_group:.6f})")
sd_start = math.sqrt(sum((v-2)**2 for v in per_start_mean)/M)
print(f"per-start mean-a sd = {sd_start:.6f} (iid theory sqrt(2/100)={math.sqrt(0.02):.6f})")
for h in (20, 50, 100):
    print(f"frac starts mean_a(first {h})<=alpha: {frac_le[h]/M:.6f} "
          f"exact model P={binom_tail(int(h*ALPHA), h):.6f}")

print("\n=== EMPIRICAL 2: long orbits to 1 (absorption-censored) ===")
all_long = []; lens = []
for _ in range(20):
    x = rng.getrandbits(4096) | (1 << 4095) | 1
    seq = []
    while x != 1 and len(seq) < 200000:
        x, a = accel_step(x); seq.append(a)
    assert x == 1
    lens.append(len(seq)); all_long += seq
    print(f"  orbit len {len(seq):6d} mean a {sum(seq)/len(seq):.4f} "
          f"H plug-in {H_of_counts(Counter(seq)):.4f}")
Nl = len(all_long); cntl = Counter(all_long)
print(f"pooled: {Nl} steps, mean a={sum(all_long)/Nl:.6f}, "
      f"H plug-in={H_of_counts(cntl):.6f}, MM +{mm_correction(len(cntl),Nl):.2e}, "
      f"freq a=2 {cntl[2]/Nl:.6f} (theory 0.25; terminal step into 1 has a=2)")

print("\n=== ZERO-ENTROPY EXCEPTIONAL SEGMENTS ===")
x = 2**64 - 1; seq = []
for _ in range(70):
    x, a = accel_step(x); seq.append(a)
print(f"x=2^64-1 first exponents: {seq[:8]} ... run of 1s = "
      f"{next(i for i,a in enumerate(seq) if a!=1)} (=63), then a={seq[63]}")
x = 27; seq = []
while x != 1:
    x, a = accel_step(x); seq.append(a)
print(f"x=27: {len(seq)} accel steps, mean a={sum(seq)/len(seq):.4f}, "
      f"H plug-in={H_of_counts(Counter(seq)):.4f} (small-sample, biased down)")
print("ALL CHECKS DONE")
