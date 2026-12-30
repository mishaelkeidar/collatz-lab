#!/usr/bin/env python3
"""
Track C (29 Dec 2026, late afternoon): discovering regularity via orbit compression.

Question: are exponent sequences a_i = v2(3x_i+1) of the accelerated Collatz map
T(x) = (3x+1)/2^{a} more compressible / lower-entropy than iid geometric(1/2)
controls (P(a=k)=2^-k), in ways not explained by conditioning, censoring,
concatenation boundaries, alphabet truncation, or finite-length bias?

Designs:
  MAIN      fixed-horizon, huge starts (no censoring, no survival conditioning):
            R=320 sequences, L=1000 accelerated steps, 8192-bit odd starts
            (E[sum a]=2000 << 8192, so cylinder counts are exact up to
            relative error ~2^-6000; no censoring, x_L still ~7777 bits).
            Controls: iid geometric, 3n-1 on the SAME starts, shuffled Collatz.
  BLOCK     pooled block entropies H_k/k, k=1..8, uncapped and capped at 4
            (cap4 iid truth: probs 1/2,1/4,1/8,1/8, H1=1.75 bits exactly),
            with sequence-bootstrap CIs for the capped version.
  FINITE    iid at L=100/500/2000/10000: finite-length bias scale.
  CONDITION survival/growth conditioning (L=100, 30000 starts): Collatz kept
            iff x_L > x_0; iid kept iff sum(a) < L*log2(3); tilted iid with
            mean log2(3) as the Sanov limit. This is the adversarial break.
  POOLED    all odd starts in [3,200000) run to 1, concatenated: boundary,
            termination and length-weighting artifacts, quantified; trimming.
  SINGLE    longest orbit in that range and n=27 vs iid of the same length.
  TRUNC     alphabet truncation effect on H1.

Exact sanity checks asserted at the end (cylinder uniqueness for both signs,
conditioned-on-sum uniformity, cap4 entropy). No proof of Collatz, no novelty.
"""
import math, random, zlib
from collections import Counter, defaultdict
import numpy as np

SEED = 20261229
rng = random.Random(SEED)
np_rng = np.random.default_rng(SEED)
LOG2_3 = math.log2(3)

# ---------------------------------------------------------------- primitives
def orbit(x, L, sign=+1):
    seq = []
    for _ in range(L):
        y = 3 * x + sign
        a = (y & -y).bit_length() - 1
        seq.append(a)
        x = y >> a
    return seq, x

def iid_geom(R, L, mean=2.0):
    # P(a=k) = (1-r) r^{k-1}, mean = 1/(1-r); mean=2 -> P(a=k)=2^-k
    r = 1.0 - 1.0 / mean
    return np_rng.geometric(p=1.0 - r, size=(R, L)).tolist()

def H_from_counts(counts):
    n = sum(counts)
    return -sum((c / n) * math.log2(c / n) for c in counts if c)

def lz78(s):
    d = {}
    cur = 0
    phrases = 0
    for a in s:
        key = (cur, a)
        nxt = d.get(key)
        if nxt is None:
            phrases += 1
            d[key] = len(d) + 1
            cur = 0
        else:
            cur = nxt
    if cur:
        phrases += 1
    return phrases

def lz77_phrases(s, minmatch=3):
    pos = defaultdict(list)
    i, n, phrases = 0, len(s), 0
    while i < n:
        best = 0
        if i + minmatch <= n:
            for j in pos.get(tuple(s[i:i + minmatch]), [])[-30:]:
                l = minmatch
                while i + l < n and s[j + l] == s[i + l]:
                    l += 1
                if l > best:
                    best = l
        step = best if best >= minmatch else 1
        phrases += 1
        for t in range(i, min(i + step, n - minmatch + 1)):
            pos[tuple(s[t:t + minmatch])].append(t)
        i += step
    return phrases

def repair_size(s):
    """Re-Pair grammar size = #rules + final sequence length."""
    s = list(s)
    nxt = max(s) + 1
    rules = 0
    while len(s) > 1:
        (p, q), f = Counter(zip(s, s[1:])).most_common(1)[0]
        if f < 2:
            break
        rules += 1
        out, i = [], 0
        while i < len(s):
            if i < len(s) - 1 and s[i] == p and s[i + 1] == q:
                out.append(nxt); i += 2
            else:
                out.append(s[i]); i += 1
        s = out; nxt += 1
    return rules + len(s)

def unary_pack(s):
    """Codeword for a: (a-1) zeros then a one; length a bits = -log2 P(a)."""
    bits = n = 0
    out = bytearray()
    for a in s:
        bits = (bits << a) | 1; n += a
        while n >= 8:
            n -= 8; out.append((bits >> n) & 255)
        bits &= (1 << n) - 1 if n else 0
    if n:
        out.append(bits << (8 - n))
    return bytes(out)

def seq_metrics(s):
    L = len(s)
    runs = 1 + sum(1 for i in range(1, L) if s[i] != s[i - 1])
    maxrun1 = cur = 0
    for a in s:
        cur = cur + 1 if a == 1 else 0
        maxrun1 = max(maxrun1, cur)
    cap4 = [min(a, 4) for a in s]
    kmers4 = Counter(tuple(s[i:i + 4]) for i in range(L - 3))
    kmers6c = Counter(tuple(cap4[i:i + 6]) for i in range(L - 5))
    return {
        "mean_a": sum(s) / L,
        "H1": H_from_counts(Counter(s).values()),
        "max_a": max(s),
        "runs_per_sym": runs / L,
        "max_run_1s": maxrun1,
        "lz78_phrases": lz78(s),
        "lz77_phrases": lz77_phrases(s),
        "repair_size": repair_size(s),
        "zlib_byte_bytes": len(zlib.compress(bytes(min(a, 255) for a in s), 9)),
        "zlib_unary_bytes": len(zlib.compress(unary_pack(s), 9)),
        "unary_bytes": len(unary_pack(s)),
        "distinct_4mers": len(kmers4),
        "maxfreq_4mer": max(kmers4.values()),
        "distinct_6mers_cap4": len(kmers6c),
    }

def summarise(name, seqs):
    ms = [seq_metrics(s) for s in seqs]
    print(f"\n[{name}] R={len(seqs)} L={len(seqs[0])} total_sym={len(seqs)*len(seqs[0])}")
    out = {}
    for k in ms[0]:
        v = np.array([m[k] for m in ms], dtype=float)
        out[k] = (v.mean(), v.std(ddof=1), v.std(ddof=1) / math.sqrt(len(v)))
        print(f"  {k:20s} mean={v.mean():10.4f} sd={v.std(ddof=1):8.4f} sem={out[k][2]:.4f}")
    return out

def compare(label, A, B, R):
    print(f"\n--- difference {label}: (mean_A-mean_B)/sqrt(sem_A^2+sem_B^2) ---")
    for k in A:
        d = A[k][0] - B[k][0]
        z = d / math.hypot(A[k][2], B[k][2])
        print(f"  {k:20s} diff={d:+10.4f}  z={z:+.2f}")

# ---------------------------------------------------------------- MAIN
R, L = 320, 1000
starts = [rng.getrandbits(8192) | 1 | (1 << 8191) for _ in range(R)]
collatz, minus = [], []
for x in starts:
    s, xL = orbit(x, L, +1); collatz.append(s)
    assert xL.bit_length() > 6000, "censoring: orbit got small"
    s, _ = orbit(x, L, -1); minus.append(s)
iid = iid_geom(R, L)
shuffled = [list(np_rng.permutation(s)) for s in collatz]

print("=" * 78)
print("MAIN fixed-horizon ensembles (8192-bit starts, L=1000, no censoring/conditioning)")
S_col = summarise("collatz 3n+1", collatz)
S_iid = summarise("iid geometric", iid)
S_min = summarise("3n-1 same starts", minus)
S_shf = summarise("shuffled collatz", shuffled)
compare("collatz - iid", S_col, S_iid, R)
compare("collatz - 3n-1", S_col, S_min, R)
compare("collatz - shuffled (order only; marginals identical)", S_col, S_shf, R)

# large-a tail (truncation relevance)
for name, seqs in [("collatz", collatz), ("iid", iid)]:
    flat = [a for s in seqs for a in s]
    print(f"{name}: P(a>=8)={np.mean([a>=8 for a in flat]):.5f} (theory {2**-7:.5f}) "
          f"P(a>=10)={np.mean([a>=10 for a in flat]):.5f} (theory {2**-9:.5f}) max_a={max(flat)}")

# ---------------------------------------------------------------- BLOCK ENTROPY
print("\n" + "=" * 78)
print("POOLED BLOCK ENTROPY H_k/k (overlapping, within-sequence only)")
def pooled_block(seqs, k, cap=None):
    """Equal-length sequences; numpy rolling codes (base=cap, or base 32
    'uncapped' with an assertion no symbol reaches 32)."""
    A = np.array(seqs, dtype=np.int64)
    if cap:
        A = np.minimum(A, cap); base = cap
    else:
        assert A.max() < 32; base = 32
    A = A - 1
    codes = np.zeros((A.shape[0], A.shape[1] - k + 1), dtype=np.int64)
    for j in range(k):
        codes = codes * base + A[:, j:j + A.shape[1] - k + 1]
    _, counts = np.unique(codes, return_counts=True)
    N = int(counts.sum()); S = len(counts)
    H = H_from_counts(counts.tolist())
    mm = H + (S - 1) / (2 * N * math.log(2))     # Miller-Madow, bits
    return H / k, mm / k, S, N

for cap, truth in [(None, 2.0), (4, 1.75)]:
    print(f"\ncap={cap} (iid truth H_k/k = {truth} for all k)")
    print(f"{'k':>2} {'col plug':>9} {'iid plug':>9} {'minus':>9} {'shuf':>9} "
          f"{'col MM':>9} {'iid MM':>9} {'distinct col/iid':>18} {'N':>8}")
    for k in range(1, 9):
        row = [pooled_block(seqs, k, cap) for seqs in (collatz, iid, minus, shuffled)]
        print(f"{k:>2} {row[0][0]:9.4f} {row[1][0]:9.4f} {row[2][0]:9.4f} {row[3][0]:9.4f} "
              f"{row[0][1]:9.4f} {row[1][1]:9.4f} {row[0][2]:8d}/{row[1][2]:<8d} {row[0][3]:8d}")

# sequence-bootstrap CI for cap4 H_k/k difference collatz-iid
print("\nbootstrap over sequences (B=200), cap4 H_k/k, collatz - iid:")
def cap4_codes(seqs, k):
    A = np.minimum(np.array(seqs), 4) - 1            # symbols 0..3
    codes = np.zeros((A.shape[0], A.shape[1] - k + 1), dtype=np.int64)
    for j in range(k):
        codes = codes * 4 + A[:, j:j + A.shape[1] - k + 1]
    return codes
def H_of_codes(codes, k):
    c = np.bincount(codes.ravel(), minlength=4 ** k).astype(float)
    p = c[c > 0] / c.sum()
    return float(-(p * np.log2(p)).sum() / k)
for k in [1, 2, 3, 4, 6, 8]:
    cc, ci = cap4_codes(collatz, k), cap4_codes(iid, k)
    diffs = []
    for _ in range(200):
        idx = np_rng.integers(0, R, R)
        diffs.append(H_of_codes(cc[idx], k) - H_of_codes(ci[np_rng.integers(0, R, R)], k))
    diffs = np.array(diffs)
    print(f"  k={k}: point diff={H_of_codes(cc,k)-H_of_codes(ci,k):+.5f} "
          f"bootstrap sd={diffs.std():.5f} 95% CI [{np.percentile(diffs,2.5):+.5f},"
          f" {np.percentile(diffs,97.5):+.5f}]")

# ---------------------------------------------------------------- FINITE LENGTH
print("\n" + "=" * 78)
print("FINITE-LENGTH BIAS (iid only): plug-in H1, H4/4 uncapped, LZ78/L")
for Lx, Rx in [(100, 3200), (500, 640), (1000, 320), (10000, 32)]:
    seqs = iid_geom(Rx, Lx)
    h1 = np.mean([H_from_counts(Counter(s).values()) for s in seqs])
    h4 = pooled_block(seqs, 4)[0]
    h4c = pooled_block(seqs, 4, cap=4)[0]
    lz = np.mean([lz78(s) for s in seqs]) / Lx
    print(f"  L={Lx:6d} R={Rx:5d} per-seq H1={h1:.4f} (truth 2) pooled H4/4={h4:.4f} "
          f"H4/4 cap4={h4c:.4f} (truth 1.75) LZ78/L={lz:.4f}")

# ---------------------------------------------------------------- CONDITIONING
print("\n" + "=" * 78)
print("CONDITIONING / SURVIVAL (the adversarial break), L=100")
Lc, M = 100, 30000
col_all, col_kept, agree = [], [], 0
for _ in range(M):
    x = rng.getrandbits(512) | 1 | (1 << 511)
    s, xL = orbit(x, Lc, +1)
    col_all.append(s)
    grow = xL > x
    agree += (grow == (sum(s) < Lc * LOG2_3))
    if grow:
        col_kept.append(s)
iid_all = iid_geom(M, Lc)
iid_kept = [s for s in iid_all if sum(s) < Lc * LOG2_3]
tilted = iid_geom(1000, Lc, mean=LOG2_3)
print(f"collatz kept x_L>x_0: {len(col_kept)}/{M} = {len(col_kept)/M:.5f}; "
      f"iid kept sum<L*log2(3): {len(iid_kept)}/{M} = {len(iid_kept)/M:.5f}; "
      f"large-deviation scale 2^(-I*L), I=0.079319: {2**(-0.079319*Lc):.5f}")
print(f"collatz growth <=> sum condition agreement: {agree}/{M}")
def light(name, seqs):
    ma = np.array([np.mean(s) for s in seqs])
    h1 = np.array([H_from_counts(Counter(s).values()) for s in seqs])
    lz = np.array([lz78(s) for s in seqs], dtype=float)
    rp = np.array([repair_size(s) for s in seqs], dtype=float)
    print(f"  {name:28s} n={len(seqs):6d} mean_a={ma.mean():.4f} (sd {ma.std(ddof=1):.4f}) "
          f"H1={h1.mean():.4f} (sd {h1.std(ddof=1):.4f}) LZ78={lz.mean():.2f} repair={rp.mean():.2f}")
    return ma, h1, lz
light("collatz unconditioned", col_all[:1000])
light("iid unconditioned", iid_all[:1000])
light("collatz SURVIVORS x_L>x_0", col_kept)
light("iid CONDITIONED sum<L log2 3", iid_kept)
light("iid tilted mean=log2(3)", tilted)
print(f"  tilted theory: H = mean - D, D=I(log2 3)=0.079319 -> H={LOG2_3-0.079319:.4f} "
      f"(journal: optimal entropy at balance 1.505644)")
# exact conditioned-sum probability: sum of L iid Geom(1/2) is NegBin,
# P(A=s)=C(s-1,L-1)2^-s. The 2^(-IL) scale omits the polynomial prefactor.
from math import comb
p_cond = sum(comb(s - 1, Lc - 1) * 2.0 ** -s for s in range(Lc, 159))
ea_cond = sum(s * comb(s - 1, Lc - 1) * 2.0 ** -s for s in range(Lc, 159)) / p_cond
print(f"exact P(sum<=158)={p_cond:.6f}, exact E[mean_a | sum<=158]={ea_cond/Lc:.4f}")

# ---------------------------------------------------------------- POOLED SMALL
print("\n" + "=" * 78)
print("POOLED SMALL ORBITS: odd starts in [3,200000) run to 1, concatenated")
orbits_small = []
for n in range(3, 200000, 2):
    x, s = n, []
    while x != 1:
        y = 3 * x + 1
        a = (y & -y).bit_length() - 1
        s.append(a); x = y >> a
    orbits_small.append(s)
lens = np.array([len(s) for s in orbits_small])
concat = [a for s in orbits_small for a in s]
Ntot = len(concat)
print(f"orbits={len(orbits_small)} total_sym={Ntot} mean_len={lens.mean():.2f} "
      f"max_len={lens.max()} at start={2*int(lens.argmax())+3}")
print(f"pooled mean_a={np.mean(concat):.5f} pooled H1={H_from_counts(Counter(concat).values()):.5f} "
      f"(iid truth 2,2); orbit-weighted mean of per-orbit mean_a="
      f"{np.mean([np.mean(s) for s in orbits_small]):.5f}")
freq = Counter(concat)
print("pooled freq:", {k: round(freq[k] / Ntot, 5) for k in range(1, 9)},
      " iid:", {k: 2.0 ** -k for k in range(1, 9)})
first = Counter(s[0] for s in orbits_small); last = Counter(s[-1] for s in orbits_small)
print("first-step freq:", {k: round(first[k] / len(orbits_small), 4) for k in range(1, 7)})
print("last-step freq:", {k: round(last[k] / len(orbits_small), 4) for k in sorted(last)[:6]})
print(f"boundary positions: {len(orbits_small)}/{Ntot} = {len(orbits_small)/Ntot:.4%}; "
      f"crossing 8-mers fraction ~ {7*len(orbits_small)/Ntot:.4%}")

iid_big = iid_geom(1, Ntot)[0]
# numpy rolling cap4 codes over the concatenation; `remaining[i]` = steps
# left in i's orbit including i, so within-orbit k-blocks starting at i are
# exactly remaining[i]>=k, and trimming the last t steps is remaining>=k+t.
concat_np = np.minimum(np.array(concat, dtype=np.int64), 4) - 1
remaining = np.concatenate([np.arange(len(s), 0, -1) for s in orbits_small])
iid_np = np.minimum(np.array(iid_big, dtype=np.int64), 4) - 1
def flat_codes(t, k):
    codes = np.zeros(len(t) - k + 1, dtype=np.int64)
    for j in range(k):
        codes = codes * 4 + t[j:j + len(t) - k + 1]
    return codes
def H_codes(codes, k):
    _, counts = np.unique(codes, return_counts=True)
    return H_from_counts(counts.tolist()) / k
for k in [1, 2, 4, 8]:
    codes = flat_codes(concat_np, k)
    rem = remaining[:len(codes)]
    print(f"  cap4 H{k}/{k}: concatenated={H_codes(codes,k):.5f} "
          f"within-orbit={H_codes(codes[rem>=k],k):.5f} "
          f"trim-last1={H_codes(codes[rem>=k+1],k):.5f} "
          f"trim-last5={H_codes(codes[rem>=k+5],k):.5f} "
          f"iid-same-N={H_codes(flat_codes(iid_np,k),k):.5f} (truth 1.75)")
# mechanism: pooled-over-starts weights each tree node by how many starts
# pass through it; orbits share suffixes. Count distinct visited odd nodes.
seen_nodes = set()
repeat_steps = 0
for n in range(3, 200000, 2):
    x = n
    while x != 1:
        if x in seen_nodes:
            repeat_steps += 1
        else:
            seen_nodes.add(x)
        y = 3 * x + 1
        x = y >> ((y & -y).bit_length() - 1)
print(f"distinct odd nodes visited={len(seen_nodes)} vs total steps={Ntot}; "
      f"steps landing on an already-seen node (shared suffix)="
      f"{repeat_steps}/{Ntot} = {repeat_steps/Ntot:.4%}")
# entropy by steps-remaining (position from the end) and by position from start
for r in [1, 2, 3, 5, 10, 20]:
    vals = concat_np[remaining == r]
    print(f"  cap4 H1 at steps-remaining={r}: n={len(vals)} "
          f"H1={H_from_counts(np.bincount(vals, minlength=4).tolist()):.4f} "
          f"freq={np.round(np.bincount(vals, minlength=4)/len(vals),4)}")
vals = concat_np[remaining > 20]
print(f"  cap4 H1 at steps-remaining>20: n={len(vals)} "
      f"H1={H_from_counts(np.bincount(vals, minlength=4).tolist()):.4f}")
pos_from_start = np.concatenate([np.arange(len(s)) for s in orbits_small])
codes4 = flat_codes(concat_np, 4)
for i0 in [0, 5, 10, 20]:
    sel = codes4[(pos_from_start[:len(codes4)] == i0) & (remaining[:len(codes4)] >= 4)]
    print(f"  cap4 H4/4 for blocks starting at position {i0}: n={len(sel)} "
          f"H4/4={H_codes(sel,4):.4f} (truth 1.75)")
sel = codes4[remaining[:len(codes4)] >= 24]
print(f"  cap4 H4/4 within-orbit, >=20 steps before end: n={len(sel)} "
      f"H4/4={H_codes(sel,4):.4f}")
print(f"LZ78 concatenated={lz78(concat)}  iid same N={lz78(iid_big)}  "
      f"sum of per-orbit LZ78 (reset each orbit)={sum(lz78(s) for s in orbits_small)}")
print(f"zlib bytes: concatenated={len(zlib.compress(bytes(concat),9))} "
      f"iid={len(zlib.compress(bytes(iid_big),9))} N={Ntot}")

# ---------------------------------------------------------------- SINGLE ORBIT
print("\n" + "=" * 78)
print("SINGLE LONG ORBITS vs iid of same length (20000 iid replicates)")
for label, s in [("longest in range", orbits_small[int(lens.argmax())]),
                 ("n=27", None)]:
    if s is None:
        x, s = 27, []
        while x != 1:
            y = 3 * x + 1; a = (y & -y).bit_length() - 1; s.append(a); x = y >> a
    start = 156159 if label == "longest in range" else 27
    print(f"  endpoint identity: mean_a={np.mean(s):.4f} vs "
          f"log2(3)+log2(start)/L={LOG2_3 + math.log2(start)/len(s):.4f} "
          f"(diff = (1/L)sum log2(1+1/(3x_i)) >= 0)")
    reps = iid_geom(20000, len(s))
    for nm, f in [("mean_a", lambda t: np.mean(t)),
                  ("H1", lambda t: H_from_counts(Counter(t).values())),
                  ("lz78", lz78)]:
        vals = np.array([f(t) for t in reps], dtype=float)
        obs = f(s)
        pct = 100 * np.mean(vals <= obs)
        print(f"  {label} L={len(s)} {nm}: obs={obs:.4f} iid mean={vals.mean():.4f} "
              f"sd={vals.std():.4f} percentile={pct:.1f}")

# ---------------------------------------------------------------- TRUNCATION
print("\n" + "=" * 78)
print("ALPHABET TRUNCATION: pooled H1 of min(a,cap), main ensembles")
for cap in [2, 3, 4, 5, 6, 8, 100]:
    def pooled_H1(seqs):
        return H_from_counts(Counter(min(a, cap) for s in seqs for a in s).values())
    p = [2.0 ** -k for k in range(1, cap)] + [2.0 ** -(cap - 1)]
    truth = -sum(q * math.log2(q) for q in p)
    print(f"  cap={cap:3d} collatz={pooled_H1(collatz):.5f} iid={pooled_H1(iid):.5f} "
          f"iid truth={truth:.5f} cap-symbol freq collatz="
          f"{np.mean([a>=cap for s in collatz for a in s]):.5f} (theory {2.0**-(cap-1):.5f})")

# ---------------------------------------------------------------- EXACT CHECKS
print("\n" + "=" * 78)
print("EXACT SANITY CHECKS")
# (i) every exponent vector with sum A<=10 is realised by exactly one odd
#     residue mod 2^{A+1}, for both signs 3x+1 and 3x-1.
def compositions(A):
    if A == 0:
        yield []
    else:
        for first in range(1, A + 1):
            for rest in compositions(A - first):
                yield [first] + rest
checked = 0
for sign in (+1, -1):
    # exponent sequences (10 steps) of every odd residue mod 2^11, once
    seqs_r = {}
    for r in range(1, 2 ** 11, 2):
        x, got = r, []
        for _ in range(10):
            y = 3 * x + sign
            a = (y & -y).bit_length() - 1
            got.append(a); x = y >> a
        seqs_r[r] = got
    for A in range(1, 11):
        for vec in compositions(A):
            hits = [r for r in range(1, 2 ** (A + 1), 2)
                    if seqs_r[r][:len(vec)] == vec]
            assert len(hits) == 1, (vec, sign, hits)
            checked += 1
print(f"(i) cylinder uniqueness: {checked} (vector,sign) pairs, sum<=10, "
      f"exactly one odd residue mod 2^(A+1) each: OK")
# (ii) conditioned on sum A, iid geometric is uniform over compositions:
#      P(vec)=2^-A for every vec with sum A (asserted arithmetically).
for vec in ([1] * 12, [12], [3, 1, 4, 1, 3], [2, 2, 2, 2, 2, 2]):
    assert abs(2.0 ** -sum(vec) - math.prod(2.0 ** -a for a in vec)) < 1e-15
print("(ii) P(vec)=2^(-sum) independent of shape => uniform over compositions "
      "given the sum: OK")
# (iii) cap4 iid entropy is exactly 1.75
assert abs(-sum(q * math.log2(q) for q in (0.5, 0.25, 0.125, 0.125)) - 1.75) < 1e-12
print("(iii) cap4 iid H1 = 1.75 exactly: OK")
print("\nALL CHECKS PASSED")
