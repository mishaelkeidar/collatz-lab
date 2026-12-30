#!/usr/bin/env python3
"""Track B (cyclic memory), 2026-12-29 afternoon.
Memory of the accelerated Collatz map T(x)=(3x+1)/2^{a}, a=v2(3x+1), x odd.
Exact Haar formulas (verified against P_k matrices / residue enumeration)
+ empirical MI along integer orbits. No proof claims beyond stated lemmas.
"""
import json, math, os
from fractions import Fraction
import numpy as np

rng_global = np.random.default_rng(20261229)
LN2 = math.log(2.0)

def mi_bits(C):
    C = np.asarray(C, dtype=float)
    N = C.sum()
    if N == 0: return float('nan'), 0
    P = C / N
    px = P.sum(axis=1, keepdims=True); py = P.sum(axis=0, keepdims=True)
    nz = P > 0
    mi = float(np.sum(P[nz] * np.log2(P[nz] / (px @ py)[nz])))
    # Miller-Madow plug-in bias (bits), using nominal bin counts
    r, c = C.shape
    bias = (r - 1) * (c - 1) / (2 * N * LN2)
    return mi, bias

def entropy_bits(counts):
    counts = np.asarray(counts, dtype=float); N = counts.sum()
    p = counts[counts > 0] / N
    return float(-np.sum(p * np.log2(p)))

def jackknife_mi(block_tables):
    """delete-one-block jackknife SE for plug-in MI (bits)."""
    tabs = [np.asarray(t, dtype=float) for t in block_tables]
    total = sum(tabs)
    full, _ = mi_bits(total)
    n = len(tabs)
    jk = np.array([mi_bits(total - t)[0] for t in tabs])
    se = math.sqrt((n - 1) * np.sum((jk - jk.mean()) ** 2))
    return full, float(se), jk.tolist()

# ---------- exact Haar formulas ----------
def S_dist(t, smax=600):
    """P(S_t=s), S_t=sum of t iid Geom P(a=j)=2^-j (j>=1)."""
    if t == 0:
        return {0: 1.0}
    out = {}
    for s in range(t, smax + 1):
        out[s] = math.comb(s - 1, t - 1) * 2.0 ** (-s)
    return out

def I_state(k, t):
    """Claim: I(X0 mod 2^k ; X_t mod 2^k) = E[(k-1-S_t)_+] bits."""
    return sum(p * max(k - 1 - s, 0) for s, p in S_dist(t).items())

def H_at_given_R(k, t):
    """Claim: H(a_t | X0 mod 2^k) = E[min(2, 2^{S_t-k+2})]."""
    return sum(p * min(2.0, 2.0 ** (s - k + 2)) for s, p in S_dist(t).items())

def P_S_le(t, bound):
    return sum(p for s, p in S_dist(t).items() if s <= bound)

def E_determined(k):
    """E[max m : S_m <= k-1] = sum_{m>=1} P(S_m<=k-1)."""
    return sum(P_S_le(m, k - 1) for m in range(1, 200) if P_S_le(m, k - 1) > 1e-15)

def E_tau_reveal(k):
    """E[min m>=1: S_m>=k-1] (steps for exponent seq to reveal X0 mod 2^k)."""
    # E tau = sum_{m>=0} P(tau>m) = sum_{m>=0} P(S_m<k-1), S_0=0
    return sum(P_S_le(m, k - 2) for m in range(0, 200) if m == 0 or P_S_le(m, k - 2) > 1e-15)

# ---------- verify sequence-class claim by enumeration ----------
def seq_of_residue(x, m):
    out = []
    for _ in range(m):
        y = 3 * x + 1
        a = (y & -y).bit_length() - 1
        out.append(a); x = y >> a
    return tuple(out)

def check_seq_classes():
    checks = []
    # all sequences length<=4 with sum<=9: exactly one odd class mod 2^{A+1}
    def gen(m, prefix):
        if m == 0:
            yield prefix; return
        for a in range(1, 8):
            yield from gen(m - 1, prefix + (a,))
    bad = 0; tot = 0
    for m in range(1, 5):
        for seq in gen(m, ()):
            A = sum(seq)
            if A > 9: continue
            tot += 1
            mod = 1 << (A + 1)
            hits = [x for x in range(1, mod, 2) if seq_of_residue(x, m) == seq]
            if len(hits) != 1: bad += 1
    checks.append(dict(claim="seq class unique mod 2^{A+1}", tested=tot, failures=bad))
    return checks

# ---------- verify I_state against P_k matrix ----------
def Pk(k):
    N = 1 << (k - 1); mod = 1 << k
    idx = {r: i for i, r in enumerate(range(1, mod, 2))}
    P = np.zeros((N, N))
    for r in range(1, mod, 2):
        y = 3 * r + 1; a = (y & -y).bit_length() - 1
        if a < k:
            y0 = (y >> a) % (1 << (k - a))
            for j in range(1 << a):
                P[idx[r], idx[y0 + j * (1 << (k - a))]] += 2.0 ** (-a)
        else:
            P[idx[r], :] = 1.0 / N
    return P

def check_Pk():
    rows = []
    for k in range(3, 10):
        P = Pk(k); N = P.shape[0]
        Pt = np.eye(N)
        for t in range(0, k + 2):
            joint = Pt / N  # R uniform
            mi, _ = mi_bits(joint * 10**12)  # scale irrelevant
            rows.append(dict(k=k, t=t, MI_matrix=mi, MI_formula=I_state(k, t),
                             absdiff=abs(mi - I_state(k, t))))
            Pt = Pt @ P
    return rows

# ---------- vectorised orbit machinery ----------
def step_vec(x):
    y = 3 * x + 1
    low = y & -y
    a = np.log2(low.astype(np.float64)).astype(np.int64)
    return y >> a, a

# sanity: log2 lowbit trick
_test = rng_global.integers(1, 1 << 50, size=100000, dtype=np.int64) | 1
_, _a = step_vec(_test)
assert all(int(_a[i]) == ((3*int(_test[i])+1) & -(3*int(_test[i])+1)).bit_length()-1
           for i in range(0, 100000, 997))

CAP = 6  # bins a=1..5,6+

def pooled_orbits(limit=2_000_000, nblocks=20):
    starts = np.arange(1, limit, 2, dtype=np.int64)
    x = starts.copy()
    block = (np.arange(len(starts)) * nblocks // len(starts)).astype(np.int64)
    step_idx = np.zeros(len(starts), dtype=np.int64)
    steps_done = np.zeros(len(starts), dtype=np.int64)
    hist = [np.full(len(starts), -1, dtype=np.int64) for _ in range(5)]  # lag1..5 prev bins
    hist2 = np.full(len(starts), -1, dtype=np.int64)  # bin(a_{i-1}) cap4 for block MI
    prev_stepband = np.zeros(len(starts), dtype=np.int64)
    prev_sizeband = np.zeros(len(starts), dtype=np.int64)
    lag_tables = [np.zeros((CAP, CAP)) for _ in range(5)]
    lag1_blocks = [np.zeros((CAP, CAP)) for _ in range(nblocks)]
    stepband_tables = [np.zeros((CAP, CAP)) for _ in range(6)]
    sizeband_tables = [np.zeros((CAP, CAP)) for _ in range(5)]
    block_table = np.zeros((16, 4))  # (a_{i-1},a_i) cap4 -> a_{i+1} cap4
    a_counts = np.zeros(64, dtype=np.int64)
    ks = [3, 4, 6, 8, 10]
    rstar = {k: (-pow(3, -1, 1 << k)) % (1 << k) for k in ks}
    rstar_count = {k: 0 for k in ks}
    rstar_a_hist = {k: np.zeros(64, dtype=np.int64) for k in ks}
    rstar_a_eq_k = {k: 0 for k in ks}
    total_steps = 0; max_x = 0
    for it in range(2000):
        active = x > 1
        if not active.any(): break
        xa = x[active]
        max_x = max(max_x, int(xa.max()))
        assert max_x < (1 << 60)
        xn, a = step_vec(xa)
        b = np.minimum(a, CAP) - 1
        b4 = np.minimum(a, 4) - 1
        total_steps += len(xa)
        np.add.at(a_counts, np.minimum(a, 63), 1)
        # residue-state stats at this step
        for k in ks:
            m = (xa % (1 << k)) == rstar[k]
            rstar_count[k] += int(m.sum())
            if m.any():
                np.add.at(rstar_a_hist[k], np.minimum(a[m], 63), 1)
                rstar_a_eq_k[k] += int((a[m] == k).sum())
        idx = np.flatnonzero(active)
        # lag tables
        for lag in range(5):
            h = hist[lag][idx]
            ok = h >= 0
            if ok.any():
                code = h[ok] * CAP + b[ok]
                lag_tables[lag] += np.bincount(code, minlength=CAP*CAP).reshape(CAP, CAP)
                if lag == 0:
                    bc = block[idx][ok] * (CAP*CAP) + code
                    bt = np.bincount(bc, minlength=nblocks*CAP*CAP).reshape(nblocks, CAP, CAP)
                    for bb in range(nblocks): lag1_blocks[bb] += bt[bb]
                    sb = prev_stepband[idx][ok]
                    code2 = sb * (CAP*CAP) + code
                    st = np.bincount(code2, minlength=6*CAP*CAP).reshape(6, CAP, CAP)
                    for s in range(6): stepband_tables[s] += st[s]
                    zb = prev_sizeband[idx][ok]
                    code3 = zb * (CAP*CAP) + code
                    zt = np.bincount(code3, minlength=5*CAP*CAP).reshape(5, CAP, CAP)
                    for s in range(5): sizeband_tables[s] += zt[s]
        # update histories (shift): hist[lag] for next step = a_{i+1-lag}
        new_hist = [np.full(len(starts), -1, dtype=np.int64) for _ in range(5)]
        new_hist[0][idx] = b
        for lag in range(1, 5):
            new_hist[lag][idx] = hist[lag-1][idx]
        hist = new_hist
        # bands describing current step (for pair ending next step)
        si = step_idx[idx]
        sb = np.digitize(si, [1, 5, 10, 20, 40])  # 0,1-4,5-9,10-19,20-39,40+
        prev_stepband[:] = 0; prev_stepband[idx] = sb
        logx = np.log2(xa.astype(np.float64))
        zb = np.digitize(logx, [10, 15, 20, 25])
        prev_sizeband[:] = 0; prev_sizeband[idx] = zb
        # advance
        x_new = np.ones(len(starts), dtype=np.int64)
        x_new[idx] = xn
        x = x_new
        step_idx[idx] += 1
        steps_done[idx] += 1
    return dict(total_steps=int(total_steps), max_x=int(max_x),
                n_starts=int(len(starts)),
                a_counts=a_counts.tolist(),
                lag_tables=[t.tolist() for t in lag_tables],
                lag1_blocks=[t.tolist() for t in lag1_blocks],
                stepband_tables=[t.tolist() for t in stepband_tables],
                sizeband_tables=[t.tolist() for t in sizeband_tables],
                block_table=block_table.tolist(),
                rstar={str(k): dict(count=int(rstar_count[k]),
                                     a_hist=rstar_a_hist[k].tolist(),
                                     a_eq_k=int(rstar_a_eq_k[k])) for k in ks},
                steps_done_max=int(steps_done.max()),
                steps_done_argmax_start=int(starts[int(steps_done.argmax())]),
                steps_done_mean=float(steps_done.mean()))

# Block MI recomputed in a dedicated clean pass below.

def pooled_block_mi(limit=2_000_000):
    """Clean pass: I((a_{i-1},a_i) cap4 ; a_{i+1} cap4) pooled to termination."""
    x = np.arange(1, limit, 2, dtype=np.int64)
    prev1 = np.full(len(x), -1, dtype=np.int64)  # a_{i-1} cap4 bin at current step i
    prev0 = np.full(len(x), -1, dtype=np.int64)  # a_i? filled after step
    # maintain last two bins per start: last, second_last
    last = np.full(len(x), -1, dtype=np.int64)
    second = np.full(len(x), -1, dtype=np.int64)
    table = np.zeros((16, 4))
    for it in range(2000):
        active = x > 1
        if not active.any(): break
        idx = np.flatnonzero(active)
        xn, a = step_vec(x[idx])
        b4 = np.minimum(a, 4) - 1
        s, l = second[idx], last[idx]
        ok = (s >= 0) & (l >= 0)
        if ok.any():
            code = (s[ok] * 4 + l[ok]) * 4 + b4[ok]
            table += np.bincount(code, minlength=64).reshape(16, 4)
        new_second = np.full(len(x), -1, dtype=np.int64)
        new_last = np.full(len(x), -1, dtype=np.int64)
        new_second[idx] = l; new_last[idx] = b4
        second, last = new_second, new_last
        x_new = np.ones(len(x), dtype=np.int64); x_new[idx] = xn; x = x_new
    return table

def fixed_horizon(nbits, N=1_000_000, L=40, seed=1, nblocks=20):
    rng = np.random.default_rng(seed)
    x = (rng.integers(0, 1 << (nbits - 1), size=N, dtype=np.int64) * 2 + 1)
    A = np.zeros((N, L), dtype=np.int64)
    alive = np.zeros((N, L), dtype=bool)
    for i in range(L):
        alive[:, i] = x > 1
        x, a = step_vec(x)
        A[:, i] = a
    out = dict(nbits=nbits, N=N, L=L,
               frac_alive=[float(alive[:, i].mean()) for i in range(L)],
               mi_lag1_by_i=[], mi_lag1_by_i_se=[], mi_lag1_by_i_bias=[],
               cond_next1_given_cur_at_i10=None)
    block = np.arange(N) * nblocks // N
    for i in range(L - 1):
        ok = alive[:, i] & alive[:, i + 1]
        b0 = np.minimum(A[ok, i], CAP) - 1
        b1 = np.minimum(A[ok, i + 1], CAP) - 1
        code = b0 * CAP + b1
        table = np.bincount(code, minlength=CAP*CAP).reshape(CAP, CAP)
        mi, bias = mi_bits(table)
        bc = block[ok] * (CAP*CAP) + code
        bt = np.bincount(bc, minlength=nblocks*CAP*CAP).reshape(nblocks, CAP, CAP)
        _, se, _ = jackknife_mi(list(bt))
        out['mi_lag1_by_i'].append(mi); out['mi_lag1_by_i_se'].append(se)
        out['mi_lag1_by_i_bias'].append(bias)
    i = 10
    ok = alive[:, i] & alive[:, i + 1]
    cond = []
    for j in range(1, 7):
        m = ok & (np.minimum(A[:, i], 6) == j)
        cond.append(dict(a_cur=j if j < 6 else '6+', n=int(m.sum()),
                         P_next_eq_1=float((A[m, i+1] == 1).mean()) if m.any() else None,
                         mean_next=float(A[m, i+1].mean()) if m.any() else None))
    out['cond_next1_given_cur_at_i10'] = cond
    # pooled over i=0..29 lag1 + block (a_{i-1},a_i)->a_{i+1} cap4
    codes = []; codes_blk = []
    for i in range(30):
        ok = alive[:, i] & alive[:, i + 1]
        codes.append((np.minimum(A[ok, i], CAP) - 1) * CAP + np.minimum(A[ok, i+1], CAP) - 1)
    table = np.bincount(np.concatenate(codes), minlength=CAP*CAP).reshape(CAP, CAP)
    mi, bias = mi_bits(table)
    out['mi_lag1_pooled_i0_29'] = dict(mi=mi, bias=bias, N=int(table.sum()))
    codes = []
    for i in range(1, 30):
        ok = alive[:, i-1] & alive[:, i] & alive[:, i+1]
        pair = (np.minimum(A[ok, i-1], 4) - 1) * 4 + (np.minimum(A[ok, i], 4) - 1)
        codes.append(pair * 4 + (np.minimum(A[ok, i+1], 4) - 1))
    table = np.bincount(np.concatenate(codes), minlength=64).reshape(16, 4)
    mi, bias = mi_bits(table)
    out['mi_block2_pooled'] = dict(mi=mi, bias=bias, N=int(table.sum()))
    out['a_marginal_i0'] = [float((A[:, 0] == j).mean()) for j in range(1, 8)]
    out['a_marginal_i20_alive'] = [float((A[alive[:, 20], 20] == j).mean()) for j in range(1, 8)]
    return out

def single_orbit(start):
    x = start; seq = []
    while x > 1:
        y = 3 * x + 1; a = (y & -y).bit_length() - 1
        seq.append(a); x = y >> a
    b = np.minimum(np.array(seq[:-1]), CAP) - 1
    b1 = np.minimum(np.array(seq[1:]), CAP) - 1
    table = np.bincount(b * CAP + b1, minlength=CAP*CAP).reshape(CAP, CAP)
    mi, bias = mi_bits(table)
    return dict(start=start, steps=len(seq), mean_a=float(np.mean(seq)),
                mi_lag1_plugin=mi, mi_bias_millermadow=bias, N_pairs=int(table.sum()))

def main():
    res = {}
    res['seq_class_checks'] = check_seq_classes()
    pk = check_Pk()
    res['Pk_max_absdiff_I_state'] = max(r['absdiff'] for r in pk)
    res['Pk_rows_k8'] = [r for r in pk if r['k'] == 8]
    # exact tables
    res['exact'] = {}
    for k in [2, 3, 4, 6, 8, 10, 12, 16, 20]:
        res['exact'][str(k)] = dict(
            state_bits=k - 1,
            H_a_next_given_Rk=H_at_given_R(k, 0),
            err_predict_next_a=2.0 ** (-k),
            E_determined_exponents=E_determined(k),
            E_tau_reveal=E_tau_reveal(k),
            P_certain_next_m={str(m): P_S_le(m, k - 1) for m in [1, 2, 3, 5, 10]},
            I_state_by_t={str(t): I_state(k, t) for t in range(0, 13)},
            I_R_at_by_t={str(t): 2.0 - H_at_given_R(k, t) for t in range(0, 13)},
        )
    print("exact done", flush=True)
    pooled = pooled_orbits()
    print("pooled done", pooled['total_steps'], flush=True)
    lag = []
    for lag_i, t in enumerate(pooled['lag_tables']):
        mi, bias = mi_bits(np.array(t))
        lag.append(dict(lag=lag_i + 1, mi=mi, bias=bias, mi_corrected=mi - bias,
                        N=int(np.sum(t))))
    full, se, _ = jackknife_mi([np.array(t) for t in pooled['lag1_blocks']])
    lag[0]['jackknife_se'] = se
    pooled_summary = dict(
        n_starts=pooled['n_starts'], total_steps=pooled['total_steps'],
        mean_steps=pooled['steps_done_mean'], max_steps=pooled['steps_done_max'],
        argmax_start=pooled['steps_done_argmax_start'], max_x=pooled['max_x'],
        a_marginal=[pooled['a_counts'][j] / pooled['total_steps'] for j in range(1, 9)],
        mean_a=sum(j * pooled['a_counts'][j] for j in range(64)) / pooled['total_steps'],
        P_a_eq_1=pooled['a_counts'][1] / pooled['total_steps'],
        lag_mi=lag,
        stepband_mi=[dict(band=s, mi=mi_bits(np.array(t))[0],
                          bias=mi_bits(np.array(t))[1],
                          N=int(np.sum(t))) for s, t in enumerate(pooled['stepband_tables'])],
        sizeband_mi=[dict(band=s, mi=mi_bits(np.array(t))[0],
                          bias=mi_bits(np.array(t))[1],
                          N=int(np.sum(t))) for s, t in enumerate(pooled['sizeband_tables'])],
        cond_next_given_cur=[],
        rstar={},
    )
    t1 = np.array(pooled['lag_tables'][0], dtype=float)
    for j in range(CAP):
        row = t1[j]
        pooled_summary['cond_next_given_cur'].append(dict(
            a_cur=j + 1 if j < 5 else '6+', n=int(row.sum()),
            P_next_eq_1=float(row[0] / row.sum())))
    for k_str, d in pooled['rstar'].items():
        k = int(k_str); tot = pooled['total_steps']
        hist = np.array(d['a_hist'], dtype=float)
        pooled_summary['rstar'][k_str] = dict(
            P_rstar=d['count'] / tot, P_rstar_haar=2.0 ** (-(k - 1)),
            H_a_given_rstar=entropy_bits(hist[1:]) if d['count'] else None,
            H_a_given_Rk_pooled=(d['count'] / tot) * (entropy_bits(hist[1:]) if d['count'] else 0),
            H_a_given_Rk_haar=2.0 ** (2 - k),
            err_predict_next=1 - (1 - d['count'] / tot) - d['a_eq_k'] / tot,
            err_haar=2.0 ** (-k))
    bt = pooled_block_mi()
    mi, bias = mi_bits(bt)
    pooled_summary['block2_mi'] = dict(mi=mi, bias=bias, mi_corrected=mi - bias, N=int(bt.sum()))
    res['pooled_orbits_odd_lt_2e6'] = pooled_summary
    print("pooled summary done", flush=True)
    res['fixed_horizon_40bit'] = fixed_horizon(40, N=1_000_000, L=40, seed=11)
    print("40bit done", flush=True)
    res['fixed_horizon_20bit'] = fixed_horizon(20, N=1_000_000, L=40, seed=12)
    print("20bit done", flush=True)
    res['pooled_variants'] = pooled_variants()
    print('variants done', flush=True)
    res['single_orbits'] = [single_orbit(27), single_orbit(pooled['steps_done_argmax_start'])]
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 'trackB_memory_2026-12-29_results.json'), 'w') as f:
        json.dump(res, f, indent=1)
    print(json.dumps(res, indent=1)[:12000])


def pooled_variants(limit=2_000_000):
    starts = np.arange(1, limit, 2, dtype=np.int64)
    # pass 1: lengths
    x = starts.copy(); lengths = np.zeros(len(starts), dtype=np.int64)
    for _ in range(2000):
        active = x > 1
        if not active.any(): break
        idx = np.flatnonzero(active)
        xn, a = step_vec(x[idx])
        x_new = np.ones(len(starts), dtype=np.int64); x_new[idx] = xn; x = x_new
        lengths[idx] += 1
    # pass 2
    x = starts.copy(); step_idx = np.zeros(len(starts), dtype=np.int64)
    prev_b = np.full(len(starts), -1, dtype=np.int64)
    prev_logx = np.zeros(len(starts)); prev_rem = np.zeros(len(starts), dtype=np.int64)
    Ds = [0, 5, 10, 20]
    tables_D = {D: np.zeros((CAP, CAP)) for D in Ds}
    tables_size = {s: np.zeros((CAP, CAP)) for s in [15, 20]}
    fixed_i = [np.zeros((CAP, CAP)) for _ in range(61)]
    weighted = np.zeros((CAP, CAP)); sum_w = 0.0; sum_w2 = 0.0
    remband = [np.zeros((CAP, CAP)) for _ in range(5)]  # remaining after a_i: 1,2-5,6-10,11-20,21+
    for _ in range(2000):
        active = x > 1
        if not active.any(): break
        idx = np.flatnonzero(active)
        xn, a = step_vec(x[idx])
        b = np.minimum(a, CAP) - 1
        pb = prev_b[idx]; ok = pb >= 0
        if ok.any():
            code = pb[ok] * CAP + b[ok]
            rem = prev_rem[idx][ok]          # steps remaining incl. a_i step? defined below
            lgx = prev_logx[idx][ok]
            ii = (step_idx[idx][ok] - 1)     # i of a_i
            for D in Ds:
                m = rem > D
                tables_D[D] += np.bincount(code[m], minlength=CAP*CAP).reshape(CAP, CAP)
            for s in tables_size:
                m = lgx >= s
                tables_size[s] += np.bincount(code[m], minlength=CAP*CAP).reshape(CAP, CAP)
            m = ii <= 60
            ft = np.bincount(ii[m] * (CAP*CAP) + code[m], minlength=61*CAP*CAP).reshape(61, CAP, CAP)
            for i in range(61): fixed_i[i] += ft[i]
            rb = np.digitize(rem, [2, 6, 11, 21])
            rt = np.bincount(rb * (CAP*CAP) + code, minlength=5*CAP*CAP).reshape(5, CAP, CAP)
            for s in range(5): remband[s] += rt[s]
            w = 1.0 / np.maximum(lengths[idx][ok] - 1, 1)
            weighted += np.bincount(code, weights=w, minlength=CAP*CAP).reshape(CAP, CAP)
            sum_w += float(w.sum()); sum_w2 += float((w * w).sum())
        # store current as prev: remaining steps from current step inclusive = lengths-step_idx
        prev_b[:] = -1; prev_b[idx] = b
        prev_logx[:] = 0; prev_logx[idx] = np.log2(x[idx].astype(np.float64))
        prev_rem[:] = 0; prev_rem[idx] = lengths[idx] - step_idx[idx]
        x_new = np.ones(len(starts), dtype=np.int64); x_new[idx] = xn; x = x_new
        step_idx[idx] += 1
    out = dict(excl_last={}, size_thresh={}, fixed_i_mi=[], remband_mi=[])
    for D, t in tables_D.items():
        mi, bias = mi_bits(t)
        out['excl_last'][str(D)] = dict(mi=mi, bias=bias, N=int(t.sum()),
            cond_P_next1=[float(t[j, 0] / t[j].sum()) for j in range(CAP)])
    for s, t in tables_size.items():
        mi, bias = mi_bits(t)
        out['size_thresh'][str(s)] = dict(mi=mi, bias=bias, N=int(t.sum()))
    for i, t in enumerate(fixed_i):
        mi, bias = mi_bits(t)
        out['fixed_i_mi'].append(dict(i=i, mi=mi, bias=bias, N=int(t.sum())))
    for s, t in enumerate(remband):
        mi, bias = mi_bits(t)
        out['remband_mi'].append(dict(band=s, mi=mi, bias=bias, N=int(t.sum())))
    mi_w, _ = mi_bits(weighted)
    out['per_orbit_weighted'] = dict(mi=mi_w, sum_w=sum_w,
                                     N_eff=sum_w**2 / sum_w2 if sum_w2 else None)
    return out

if __name__ == '__main__':
    main()
