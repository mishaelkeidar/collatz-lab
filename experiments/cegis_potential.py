#!/usr/bin/env python3
"""
CEGIS (counterexample-guided inductive synthesis) search for a per-step
Collatz potential

    phi(n) = log n + w . F(n),        n odd, n > 1,
    T(n)   = (3n+1) / 2^{v2(3n+1)}     (accelerated odd-to-odd map),

demanding Delta phi(n) = phi(T(n)) - phi(n) < 0 for every odd n > 1
(n = 1 is excluded: T(1) = 1, so Delta phi(1) = 0 for every phi).

PROPERNESS NORMALISATION (essential): log-type features can represent
-log n itself (log((n+1)/2^v2(n+1)) + v2(n+1)*log 2 = log(n+1)), so
without further restriction the LP trivially cancels the log n term and
returns phi ~ const, Delta phi ~ 0 -- useless, since a descent
potential must tend to infinity.  We therefore impose, for a fixed
alpha (default 1/2), the asymptotic growth constraints
    1 + w . (F(n)/log n) >= alpha
along a list of large-n directions (Mersenne, 2^k+1, alternating,
dense block, sparse, run peak, predecessors, random 2000-bit, ...),
i.e. phi(n) >= alpha*log n asymptotically in those directions.
One extra run with alpha = 0 (no normalisation) is included to exhibit
the degenerate cancellation, plus alpha = 0.1 / 0.9 sensitivity runs.
This normalisation is a search convention, not a proved necessary
condition in this exact form; any genuine potential must however be
unbounded below along orbits / proper in some sense.

Loop (explicit CEGIS):
  1. Synthesizer: LP minimax over the counterexample constraints collected
     so far:  minimize s (+ tiny L1 regularisation) subject to
     Delta log n + w.Delta F(n) <= s for each collected n, |w_i| <= BOX.
  2. Adversary: exact argmax of Delta phi over a large pool
     (all odd n <= 200001; structured families with parameter up to ~1024,
     including prescribed-landing predecessors n = (2^a T - 1)/3;
     seeded random odd integers up to 512 bits).
  3. If the adversary maximum is <= 0, the candidate survives the pool.
     Otherwise its argmax is added as a new constraint and we repeat.
     If the argmax is already a constraint, the LP value s is the exact
     minimax value over the whole pool (pool-optimal; s > 0 = failure).

Feature variants (ablations) are run with the same pool / loop.
A held-out verification pool (structured parameter up to 8192, random
2048-bit odds) tests whether counterexamples were merely pushed out of
the training pool.  Asymptotic slope vectors of the structured families
(Delta F(k) ~ k*A + B) are also extracted: Delta phi < 0 for all k
forces A.w <= 0, a necessary condition independent of the pool size.

Sanity test: the same loop / LP for the 3n-1 accelerated map
T_-(n) = (3n-1)/2^{v2(3n-1)} on positive odd n, whose cycles
{1}, {5,7}, {17,25,37,55,41,61,91} force max Delta phi >= 0 on each
cycle for EVERY phi (telescoping sum = 0).  By conjugation n -> -n
these are the negative 3n+1 cycles {-1}, {-5,-7},
{-17,-25,-37,-55,-41,-61,-91} (with phi extended via log|n|, F(|n|)).

Nothing here is a proof of Collatz, and no novelty is claimed: bounded
corrections and v2(n+1)-only corrections were already shown impossible
in proof_notes.md (29 Dec 2026, exploratory session).  This script
quantifies what happens with richer, partly unbounded features.

Usage:  python3 experiments/cegis_potential.py [--rounds 250] [--quick]
Output: printed summary + data/cegis_potential_results.json (repo-root data/).
"""

import argparse
import json
import math
import os
import random
import sys
import time

import numpy as np
from scipy.optimize import linprog

BOX = 3.0
REG = 1e-7
SEED = 20261229

# ---------------------------------------------------------------- features

FEATURE_NAMES = [
    "v2p",        # v2(n+1)                      (unbounded)
    "v2m",        # v2(n-1), 0 if n == 1         (unbounded)
    "log_up",     # log((n+1)/2^v2(n+1))        (unbounded, ~log n)
    "log_um",     # log((n-1)/2^v2(n-1)), 0 if n==1
    "loglog",     # log log(n+2)                 (slowly unbounded)
    "invlog",     # 1/log(n+2)                   (bounded)
    "fracbit",    # bitlen(n) - log2(n) in (0,1] (bounded, log-periodic)
    "pop",        # popcount(n)                  (unbounded, ~bitlen/2)
    "popratio",   # popcount(n)/bitlen(n)        (bounded)
    "runs",       # number of 1-runs in binary   (unbounded)
    "mod8_3", "mod8_5", "mod8_7",                # periodic indicators
    "mod3_1", "mod3_2",
    "sin32", "cos32",                            # Fourier-like, period 32
    "sin27", "cos27",                            # Fourier-like, period 27
]
D = len(FEATURE_NAMES)
IDX = {name: i for i, name in enumerate(FEATURE_NAMES)}

VARIANTS = {
    # only bounded features (periodic / ratios): known impossible in
    # general (run of a=1 steps), LP should reproduce the log(3/2) floor
    "bounded_periodic": ["invlog", "fracbit", "popratio",
                         "mod8_3", "mod8_5", "mod8_7", "mod3_1", "mod3_2",
                         "sin32", "cos32", "sin27", "cos27"],
    "v2_only": ["v2p", "v2m"],
    "core_log": ["v2p", "v2m", "log_up", "log_um"],
    "core_plus": ["v2p", "v2m", "log_up", "log_um", "loglog", "invlog",
                  "fracbit", "pop", "popratio", "runs"],
    "pop_runs": ["pop", "runs", "popratio", "fracbit", "loglog", "invlog"],
    "full": FEATURE_NAMES,
}


def v2(x):
    """2-adic valuation of a positive integer."""
    return (x & -x).bit_length() - 1


def log_int(n):
    """Natural log of a positive Python int of any size."""
    b = n.bit_length()
    if b <= 53:
        return math.log(n)
    shift = b - 53
    return math.log(n >> shift) + shift * math.log(2.0)


def features(n):
    """F(n) for odd n >= 1, as a float array of length D."""
    vp = v2(n + 1)
    log_up = log_int((n + 1) >> vp)
    if n > 1:
        vm = v2(n - 1)
        log_um = log_int((n - 1) >> vm)
    else:
        vm, log_um = 0, 0.0
    ln = log_int(n) if n > 1 else 0.0
    bitlen = n.bit_length()
    pop = n.bit_count()
    # number of 1-runs: count transitions 0->1 in binary representation
    runs = bin(n).count("01") + (1 if n & (1 << (bitlen - 1)) else 0)
    # (bin(n) starts with '0b1', so the leading run is not counted by "01")
    r8, r3 = n % 8, n % 3
    a32 = 2.0 * math.pi * (n % 32) / 32.0
    a27 = 2.0 * math.pi * (n % 27) / 27.0
    return np.array([
        vp, vm, log_up, log_um,
        math.log(math.log(n + 2.0)) if n < 10**15 else math.log(ln),
        1.0 / (ln + math.log(2.0)) if n > 1 else 1.0 / math.log(3.0),
        bitlen - ln / math.log(2.0),
        pop, pop / bitlen, runs,
        1.0 if r8 == 3 else 0.0, 1.0 if r8 == 5 else 0.0,
        1.0 if r8 == 7 else 0.0,
        1.0 if r3 == 1 else 0.0, 1.0 if r3 == 2 else 0.0,
        math.sin(a32), math.cos(a32), math.sin(a27), math.cos(a27),
    ], dtype=float)


def T_plus(n):
    x = 3 * n + 1
    return x >> v2(x)


def T_minus(n):
    x = 3 * n - 1
    return x >> v2(x)


def properness_directions():
    """(label, g) with g = F(n)/log n for large representative n.

    Constraint 1 + w.g >= alpha  <=>  phi(n) >= alpha*log n at that n.
    """
    rng = random.Random(SEED + 7)
    cand = [
        ("mersenne", (1 << 2000) - 1),
        ("pow2+1", (1 << 2000) + 1),
        ("pow2+3", (1 << 2000) + 3),
        ("alternating", ((1 << 2000) - 1) // 3),
        ("dense_block", (1 << 2000) - (1 << 1000) - 1),
        ("sparse", (1 << 2000) + (1 << 1000) + 1),
        ("run_peak", 2 * 3**1000 - 1),
        ("pow3", 3**1000),
        ("pred_mersenne", ((1 << 2003) - 5) // 3),
        ("pred_pow2p1", ((1 << 2001) + 1) // 3),
        ("pred_dense", ((1 << 2002) - 7) // 3),
    ]
    for i in range(5):
        cand.append((f"random2000_{i}",
                     rng.getrandbits(2000) | (1 << 1999) | 1))
    return [(lab, features(n) / log_int(n)) for lab, n in cand]


PROPERNESS = None  # lazily built (features() must exist; it does)


def properness():
    global PROPERNESS
    if PROPERNESS is None:
        PROPERNESS = properness_directions()
    return PROPERNESS


# ------------------------------------------------------------------- pools

def structured_entries(kmax, sign=+1):
    """(label, n) pairs: forward families + prescribed-landing predecessors.

    Predecessor construction: for odd target T and a >= 1, if
    n = (2^a T - sign)/3 is a positive integer then 3n+sign = 2^a T with
    T odd, so the accelerated map (3n+sign) sends n to T exactly.
    sign=+1 is Collatz; sign=-1 is the 3n-1 sanity map.  Choosing T with extreme features
    (Mersenne = dense, 2^k+1 = sparse, ...) forces one-step feature jumps
    of size ~k at bounded log-ratio -- the adversary's main weapon.
    """
    out = []
    ks = list(range(3, kmax + 1))
    for k in ks:
        out.append((f"mersenne k={k}", (1 << k) - 1))          # run step
        out.append((f"pow2+1 k={k}", (1 << k) + 1))            # a=2 step
        out.append((f"pow2+3 k={k}", (1 << k) + 3))            # a=1 step
        if k % 2 == 0:
            out.append((f"big_a j={k//2}", ((1 << k) - 1) // 3))  # T=1
    for t in range(1, kmax // 2 + 1):
        out.append((f"run_peak t={t}", 2 * 3**t - 1))          # v2p=1, up=3^t
        out.append((f"pow3 t={t}", 3**t))
    targets = []
    for k in ks:
        targets += [(f"T=2^{k}-1", (1 << k) - 1),
                    (f"T=2^{k}+1", (1 << k) + 1),
                    (f"T=2^{k}-3", (1 << k) - 3),
                    (f"T=2^{k}+3", (1 << k) + 3),
                    (f"T=2^{k}+5", (1 << k) + 5)]
    for t in range(2, kmax // 2 + 1):
        targets.append((f"T=3^{t}", 3**t))
        targets.append((f"T=2*3^{t}-1", 2 * 3**t - 1))
    for tlabel, tval in targets:
        if tval <= 1:
            continue
        for a in (1, 2, 3):
            num = (1 << a) * tval - sign
            if num % 3 == 0:
                n = num // 3
                if n > 1 and n % 2 == 1:
                    out.append((f"pred a={a} {tlabel}", n))
    # residue class n = -1 mod 2^k 3^j (kills periodic features)
    for k in range(3, 13):
        for j in range(0, 7):
            out.append((f"minus1 mod 2^{k}3^{j}", (1 << k) * 3**j - 1))
    return out


def build_pool(entries, tmap):
    """Deduplicate by n (keep first label); precompute Delta log, Delta F."""
    seen = {}
    for label, n in entries:
        if n > 1 and n % 2 == 1 and n not in seen:
            seen[n] = label
    ns = list(seen.keys())
    labels = [seen[n] for n in ns]
    dlog = np.empty(len(ns))
    dF = np.empty((len(ns), D))
    aval = np.empty(len(ns), dtype=int)
    for i, n in enumerate(ns):
        m = tmap(n)
        x = 3 * n + 1 if tmap is T_plus else 3 * n - 1
        aval[i] = v2(x)
        dlog[i] = (log_int(m) if m > 1 else 0.0) - log_int(n)
        dF[i] = features(m) - features(n)
    return {"n": ns, "label": labels, "dlog": dlog, "dF": dF, "a": aval}


def training_pool(quick=False):
    entries = [(f"brute n={n}", n)
               for n in range(3, 200002, 2)]
    entries += structured_entries(256 if quick else 1024)
    rng = random.Random(SEED)
    for _ in range(4000 if quick else 20000):
        bits = rng.randint(8, 512)
        n = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        entries.append((f"random {bits}bit", n))
    return build_pool(entries, T_plus)


def heldout_pool():
    entries = structured_entries(8192)
    rng = random.Random(SEED + 1)
    for _ in range(5000):
        bits = rng.randint(1024, 2048)
        n = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        entries.append((f"heldout random {bits}bit", n))
    # keep only genuinely held-out scale: structured entries with big
    # parameter or the big randoms (small structured ones are in training)
    big = [(lab, n) for lab, n in entries if n.bit_length() > 600]
    return build_pool(big, T_plus)


# ---------------------------------------------------------------------- LP

SLOPE_DATA = None


def slope_data():
    """[(label, A, dlog_slope)] for SLOPE_FAMILIES (defined below).

    Delta phi(k) ~ k*(A.w + dlog_slope) + O(1) along each family, so
    Delta phi < 0 for all k forces A.w + dlog_slope <= 0.  Adding these
    as synthesizer constraints prevents the finite-pool overfit in which
    a tiny positive slope is hidden by a negative intercept up to the
    pool's maximum parameter (k <= 1024) and then blows up held-out.
    """
    global SLOPE_DATA
    if SLOPE_DATA is None:
        linear_idx = [IDX[n] for n in ("v2p", "v2m", "log_up", "log_um",
                                       "pop", "runs")]
        out = []
        for name, k0 in SLOPE_FAMILIES:
            dlog1, dF1 = delta_of(family_n(name, k0))
            dlog2, dF2 = delta_of(family_n(name, k0 + 180))
            A = np.zeros(D)
            A[linear_idx] = (dF2 - dF1)[linear_idx] / 180.0
            out.append((name, A, (dlog2 - dlog1) / 180.0))
        SLOPE_DATA = out
    return SLOPE_DATA


def solve_lp(dF_c, dlog_c, mask, alpha=0.5, slope_constraints=False):
    """min s + REG*sum|w|  s.t. dlog + dF.w <= s on constraints, |w|<=BOX,
    and properness 1 + w.g >= alpha along properness() directions
    (skipped if alpha <= 0).

    Variables: w (len(mask)), s, aux (len(mask)) with aux >= |w|.
    Returns (w_full_length_D, s).
    """
    m = len(mask)
    A = dF_c[:, mask] if len(dlog_c) else np.zeros((0, m))
    prop = properness() if alpha > 0 else []
    slopes = slope_data() if slope_constraints else []
    nrows = len(dlog_c) + len(prop) + len(slopes) + 2 * m
    # constraints: A w - s <= -dlog ; -g.w <= 1-alpha ;
    #              A_slope.w <= -dlog_slope ; w - aux <= 0 ; -w - aux <= 0
    A_ub = np.zeros((nrows, 2 * m + 1))
    A_ub[:len(dlog_c), :m] = A
    A_ub[:len(dlog_c), m] = -1.0
    for r, (_lab, g) in enumerate(prop):
        A_ub[len(dlog_c) + r, :m] = -g[mask]
    for r, (_lab, A_s, _ds) in enumerate(slopes):
        A_ub[len(dlog_c) + len(prop) + r, :m] = A_s[mask]
    off = len(dlog_c) + len(prop) + len(slopes)
    A_ub[off:off + m, :m] = np.eye(m)
    A_ub[off:off + m, m + 1:] = -np.eye(m)
    A_ub[off + m:, :m] = -np.eye(m)
    A_ub[off + m:, m + 1:] = -np.eye(m)
    b_ub = np.concatenate([-dlog_c,
                           np.full(len(prop), 1.0 - alpha),
                           np.array([-ds for _l, _a, ds in slopes]),
                           np.zeros(2 * m)])
    c = np.concatenate([np.zeros(m), [1.0], REG * np.ones(m)])
    bounds = [(-BOX, BOX)] * m + [(-2.0, 5.0)] + [(0.0, BOX)] * m
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        raise RuntimeError(f"LP failed: {res.message}")
    w = np.zeros(D)
    w[mask] = res.x[:m]
    return w, float(res.x[m])


def polish(dF_c, dlog_c, mask, s_star, alpha=0.5, slope_constraints=False):
    """Among near-minimax w, pick smallest L1 (cleaner coefficients)."""
    m = len(mask)
    A = dF_c[:, mask]
    prop = properness() if alpha > 0 else []
    slopes = slope_data() if slope_constraints else []
    A_ub = np.zeros((len(dlog_c) + len(prop) + len(slopes) + 2 * m, 2 * m))
    A_ub[:len(dlog_c), :m] = A
    for r, (_lab, g) in enumerate(prop):
        A_ub[len(dlog_c) + r, :m] = -g[mask]
    for r, (_lab, A_s, _ds) in enumerate(slopes):
        A_ub[len(dlog_c) + len(prop) + r, :m] = A_s[mask]
    off = len(dlog_c) + len(prop) + len(slopes)
    A_ub[off:off + m, :m] = np.eye(m)
    A_ub[off:off + m, m:] = -np.eye(m)
    A_ub[off + m:, :m] = -np.eye(m)
    A_ub[off + m:, m:] = -np.eye(m)
    b_ub = np.concatenate([np.full(len(dlog_c), s_star + 1e-6) - dlog_c,
                           np.full(len(prop), 1.0 - alpha),
                           np.array([-ds for _l, _a, ds in slopes]),
                           np.zeros(2 * m)])
    c = np.concatenate([np.zeros(m), np.ones(m)])
    bounds = [(-BOX, BOX)] * m + [(0.0, BOX)] * m
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return None
    w = np.zeros(D)
    w[mask] = res.x[:m]
    return w


# ------------------------------------------------------------------- CEGIS

def short_n(n):
    if n < 10**18:
        return str(n)
    return f"<{n.bit_length()}-bit, ~10^{int(n.bit_length()*0.30103)}>"


def cegis(pool, variant, max_rounds, verbose=True, alpha=0.5, label=None,
          slope_constraints=False):
    mask = [IDX[name] for name in VARIANTS[variant]]
    label = label or variant
    constraints = []          # pool indices
    in_c = set()
    history = []
    w, s_lp = np.zeros(D), None
    status = "round_limit"
    for rnd in range(max_rounds + 1):
        w, s_lp = solve_lp(pool["dF"][constraints], pool["dlog"][constraints],
                           mask, alpha=alpha,
                           slope_constraints=slope_constraints)
        dphi = pool["dlog"] + pool["dF"] @ w
        i = int(np.argmax(dphi))
        adv_max = float(dphi[i])
        history.append({
            "round": rnd, "s_lp": s_lp, "adv_max": adv_max,
            "adv_label": pool["label"][i], "adv_n": short_n(pool["n"][i]),
            "adv_bitlen": pool["n"][i].bit_length(), "adv_a": int(pool["a"][i]),
            "w_norm_inf": float(np.max(np.abs(w))),
            "n_constraints": len(constraints),
        })
        if verbose and (rnd < 12 or rnd % 10 == 0):
            print(f"  [{label}] round {rnd:3d}  s_lp={s_lp:+.6f}  "
                  f"adv_max={adv_max:+.6f}  at {pool['label'][i]} "
                  f"n={short_n(pool['n'][i])} a={pool['a'][i]}")
        if adv_max <= 1e-9:
            status = "survives_pool"
            break
        if i in in_c:
            status = "pool_optimal_failure"   # s_lp = pool minimax > 0
            break
        constraints.append(i)
        in_c.add(i)
    # final candidate: polished (min L1 among near-minimax on constraints)
    w_pol = polish(pool["dF"][constraints], pool["dlog"][constraints],
                   mask, s_lp, alpha=alpha,
                   slope_constraints=slope_constraints) if constraints else None
    if w_pol is not None:
        w = w_pol
    dphi = pool["dlog"] + pool["dF"] @ w
    i = int(np.argmax(dphi))
    result = {
        "variant": label, "alpha": alpha,
        "slope_constraints": slope_constraints, "status": status, "rounds": history[-1]["round"],
        "n_constraints": len(constraints),
        "s_lp_final": s_lp,
        "pool_max_dphi": float(dphi[i]),
        "pool_argmax_label": pool["label"][i],
        "pool_argmax_n": short_n(pool["n"][i]),
        "pool_frac_positive": float(np.mean(dphi > 0)),
        "pool_mean_hinge": float(np.mean(np.maximum(dphi, 0.0))),
        "w": {FEATURE_NAMES[j]: float(w[j]) for j in range(D)
              if abs(w[j]) > 1e-9},
        "history": history,
        "constraint_labels": [pool["label"][j] for j in constraints],
    }
    return result, w


def evaluate_on(pool, w):
    dphi = pool["dlog"] + pool["dF"] @ w
    i = int(np.argmax(dphi))
    return {
        "max_dphi": float(dphi[i]), "argmax_label": pool["label"][i],
        "argmax_n": short_n(pool["n"][i]),
        "frac_positive": float(np.mean(dphi > 0)),
    }


# ------------------------------------------------------- asymptotic slopes

def family_n(name, k):
    """Parameterised structured families (valid for the k used below)."""
    if name == "mersenne_run":            # n=2^k-1, a=1, bounded Delta
        return (1 << k) - 1
    if name == "pow2p1_step":             # n=2^k+1, a=2, bounded Delta
        return (1 << k) + 1
    if name == "pow2p3_step":             # n=2^k+3, a=1, bounded Delta
        return (1 << k) + 3
    if name == "pred_mersenne_a2":        # T=2^k-1, k odd
        return ((1 << (k + 2)) - 5) // 3
    if name == "pred_pow2p1_a1":          # T=2^k+1, k odd
        return ((1 << (k + 1)) + 1) // 3
    if name == "pred_dense_a1":           # T=2^k-3, k odd
        return ((1 << (k + 1)) - 7) // 3
    if name == "pred_pow2p1_a3":          # T=2^k+1, k even
        return (8 * ((1 << k) + 1) - 1) // 3
    if name == "big_a_to_1":              # n=(2^k-1)/3, k even, T=1
        return ((1 << k) - 1) // 3
    if name == "big_a_to_5":              # n=(5*2^k-1)/3, k odd, T=5
        return (5 * (1 << k) - 1) // 3
    raise ValueError(name)


SLOPE_FAMILIES = [   # Delta F(k) = k*A + B + o(1): need A.w <= 0
    ("pred_mersenne_a2", 2001), ("pred_pow2p1_a1", 2000),
    ("pred_dense_a1", 2001), ("pred_pow2p1_a3", 2000),
    ("big_a_to_1", 2000), ("big_a_to_5", 2001),
]
BOUNDED_FAMILIES = [  # Delta F(k) -> B (up to periodic residue): B.w + dlog_inf <= 0
    ("mersenne_run", 2000), ("pow2p1_step", 2000), ("pow2p3_step", 2000),
]


def delta_of(n, tmap=T_plus):
    m = tmap(n)
    return ((log_int(m) if m > 1 else 0.0) - log_int(n),
            features(m) - features(n))


def asymptotic_analysis(w_full, pool=None):
    """Slope vectors A (per unit k) and bounded-step limits B.

    Slope estimated exactly-ish from k and k+180 (180 fixes parity and
    residues mod 27 / mod 32 behaviour of 2^k for large k).  Also solves
    the asymptotic LP: minimise s subject to A_i.w <= 0 for all slope
    families and B_j.w + dlog_inf_j <= s for bounded families, |w|<=BOX.
    If its optimum s_asym > 0, no w in the box can make Delta phi < 0
    along all these families simultaneously (modulo the o(1) terms).
    """
    # only these features can have a nonzero linear-in-k slope; the rest
    # are bounded or sublinear (loglog, invlog, fracbit, popratio, periodic)
    linear_idx = [IDX[n] for n in ("v2p", "v2m", "log_up", "log_um",
                                   "pop", "runs")]
    slopes, bounded = {}, {}
    for name, k0 in SLOPE_FAMILIES:
        _, dF1 = delta_of(family_n(name, k0))
        _, dF2 = delta_of(family_n(name, k0 + 180))
        A = np.zeros(D)
        A[linear_idx] = (dF2 - dF1)[linear_idx] / 180.0
        slopes[name] = {"A": A, "A_dot_w_full": float(A @ w_full)}
    for name, k0 in BOUNDED_FAMILIES:
        dlog, dF = delta_of(family_n(name, k0))
        bounded[name] = {"B": dF, "dlog": dlog,
                         "dphi_full_at_k": float(dlog + dF @ w_full)}
    # asymptotic LP over full feature set: slope constraints A.w <= 0,
    # bounded-step constraints for k = 2000..2179 (all residue classes,
    # so periodic coefficients cannot exploit one residue), and the
    # alpha = 1/2 properness normalisation.
    A_ub, b_ub = [], []
    for name, A_s, ds in slope_data():
        row = np.zeros(D + 1); row[:D] = A_s
        A_ub.append(row); b_ub.append(-ds)   # total slope <= 0
        # intercept: Delta phi(k) <= s for a window of large k
        k0 = dict(SLOPE_FAMILIES)[name]
        for t in range(90):
            dlog, dF = delta_of(family_n(name, k0 + 2 * t))
            row = np.zeros(D + 1); row[:D] = dF; row[D] = -1.0
            A_ub.append(row); b_ub.append(-dlog)
    for name, _k0 in BOUNDED_FAMILIES:
        for k in range(2000, 2180):
            dlog, dF = delta_of(family_n(name, k))
            row = np.zeros(D + 1); row[:D] = dF; row[D] = -1.0
            A_ub.append(row); b_ub.append(-dlog)
    for _lab, g in properness():
        row = np.zeros(D + 1); row[:D] = -g
        A_ub.append(row); b_ub.append(0.5)
    if pool is not None:
        # full adversary pool: without it the family constraints alone
        # are too weak (bounded-feature coefficients exploit the few
        # listed families); with it this LP is the exact minimax over
        # pool + slope + properness constraints.
        A_pool = np.zeros((len(pool["dlog"]), D + 1))
        A_pool[:, :D] = pool["dF"]
        A_pool[:, D] = -1.0
        A_ub.extend(list(A_pool))
        b_ub.extend(list(-pool["dlog"]))
    res = linprog(np.concatenate([np.zeros(D), [1.0]]),
                  A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                  bounds=[(-BOX, BOX)] * D + [(-2.0, 5.0)], method="highs")
    out = {
        "slopes": {name: {"A_dot_w_full": v["A_dot_w_full"],
                          "total_slope_dphi": v["A_dot_w_full"] + dict(
                              (n, ds) for n, _a, ds in slope_data())[name],
                          "A_nonzero": {FEATURE_NAMES[j]: float(v["A"][j])
                                        for j in range(D)
                                        if abs(v["A"][j]) > 1e-6}}
                   for name, v in slopes.items()},
        "bounded": {name: {"dlog": v["dlog"],
                           "dphi_full_at_k2000": v["dphi_full_at_k"]}
                    for name, v in bounded.items()},
        "asymptotic_lp_s": float(res.x[D]) if res.success else None,
        "asymptotic_lp_w": ({FEATURE_NAMES[j]: float(res.x[j])
                             for j in range(D) if abs(res.x[j]) > 1e-9}
                            if res.success else None),
    }
    return out


# ------------------------------------------------------------------ 3n - 1

CYCLES_MINUS = [[1], [5, 7], [17, 25, 37, 55, 41, 61, 91]]


def sanity_3n_minus_1(w_full, max_rounds):
    # verify cycles and the negative conjugation
    for cyc in CYCLES_MINUS:
        for i, n in enumerate(cyc):
            assert T_minus(n) == cyc[(i + 1) % len(cyc)], (n, cyc)
    def T_plus_signed(n):   # accelerated 3n+1 on negative odds
        x = 3 * n + 1
        return x // (1 << v2(-x))
    assert T_plus_signed(-1) == -1
    assert T_plus_signed(-5) == -7 and T_plus_signed(-7) == -5
    neg17 = [-17, -25, -37, -55, -41, -61, -91]
    for i, n in enumerate(neg17):
        assert T_plus_signed(n) == neg17[(i + 1) % len(neg17)]

    # cycle-only LP: minimax s over all cycle points (full features, box)
    cyc_pool = build_pool([(f"cycle n={n}", n)
                           for cyc in CYCLES_MINUS for n in cyc if n > 1],
                          T_minus)
    # n=1 separately: Delta phi = 0 identically
    w_cyc, s_cyc = solve_lp(cyc_pool["dF"], cyc_pool["dlog"], list(range(D)),
                            alpha=0.0)  # pure cycle obstruction, no normalisation
    # best 3n+1 candidate evaluated on the cycles: max must be >= 0
    dphi_cyc = cyc_pool["dlog"] + cyc_pool["dF"] @ w_full
    # full CEGIS loop for 3n-1 on brute + structured-style pool
    entries = [(f"brute n={n}", n) for n in range(3, 200002, 2)]
    entries += structured_entries(1024, sign=-1)
    rng = random.Random(SEED)
    for _ in range(20000):
        bits = rng.randint(8, 512)
        entries.append((f"random {bits}bit",
                        rng.getrandbits(bits) | (1 << (bits - 1)) | 1))
    entries += [(f"cycle n={n}", n) for cyc in CYCLES_MINUS for n in cyc]
    pool_m = build_pool(entries, T_minus)
    res_m, w_m = cegis(pool_m, "full", max_rounds, verbose=True)
    return {
        "cycles": CYCLES_MINUS,
        "cycle_only_lp_s": s_cyc,
        "cycle_only_lp_w": {FEATURE_NAMES[j]: float(w_cyc[j])
                            for j in range(D) if abs(w_cyc[j]) > 1e-9},
        "dphi_on_cycle_points_with_3nplus1_w": [float(x) for x in dphi_cyc],
        "max_dphi_on_cycles_with_3nplus1_w": float(np.max(dphi_cyc)),
        "cegis_3n_minus_1": {k: res_m[k] for k in
                             ("status", "rounds", "n_constraints",
                              "s_lp_final", "pool_max_dphi",
                              "pool_argmax_label", "pool_argmax_n",
                              "pool_frac_positive", "w")},
    }


# --------------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rounds", type=int, default=250)
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    t0 = time.time()

    print("Building training pool ...", flush=True)
    pool = training_pool(quick=args.quick)
    cats = {}
    for lab in pool["label"]:
        cats[lab.split()[0]] = cats.get(lab.split()[0], 0) + 1
    print(f"  pool size {len(pool['n'])}  categories {cats}  "
          f"({time.time()-t0:.1f}s)")

    results = {"pool_size": len(pool["n"]), "pool_categories": cats,
               "box": BOX, "variants": {}}
    w_by_variant = {}
    configs = [(v, 0.5, v, False) for v in VARIANTS] + [
        ("full", 0.0, "full_no_properness", False),
        ("full", 0.1, "full_alpha0.1", False),
        ("full", 0.9, "full_alpha0.9", False),
        ("full", 0.5, "full_slope", True),
        ("core_log", 0.5, "core_log_slope", True),
    ]
    for variant, alpha, label, slope_c in configs:
        print(f"\n=== CEGIS variant: {label} "
              f"({len(VARIANTS[variant])} features, alpha={alpha}) ===")
        res, w = cegis(pool, variant, args.rounds, alpha=alpha, label=label,
                       slope_constraints=slope_c)
        w_by_variant[label] = w
        print(f"  -> status={res['status']} rounds={res['rounds']} "
              f"constraints={res['n_constraints']} s_lp={res['s_lp_final']:+.6f} "
              f"pool_max={res['pool_max_dphi']:+.6f} at {res['pool_argmax_label']} "
              f"frac>0={res['pool_frac_positive']:.4f} "
              f"mean_hinge={res['pool_mean_hinge']:.6f}")
        print(f"     w = { {k: round(v, 6) for k, v in res['w'].items()} }")
        results["variants"][label] = res

    print("\nBuilding held-out pool (bitlen > 600) ...", flush=True)
    held = heldout_pool()
    print(f"  held-out size {len(held['n'])}")
    results["heldout"] = {}
    for variant, w in w_by_variant.items():
        ev = evaluate_on(held, w)
        results["heldout"][variant] = ev
        print(f"  [{variant}] held-out max Delta phi = {ev['max_dphi']:+.6f} "
              f"at {ev['argmax_label']} n={ev['argmax_n']} "
              f"frac>0={ev['frac_positive']:.4f}")

    print("\nAsymptotic slope analysis (full variant w) ...")
    asym = asymptotic_analysis(w_by_variant["full"], pool=pool)
    results["asymptotic"] = asym
    for name, v in asym["slopes"].items():
        print(f"  slope {name:20s} A.w = {v['A_dot_w_full']:+.6f} "
              f"total dphi slope = {v['total_slope_dphi']:+.6f}   "
              f"A = { {k: round(x, 4) for k, x in v['A_nonzero'].items()} }")
    for name, v in asym["bounded"].items():
        print(f"  bounded {name:18s} dlog={v['dlog']:+.6f} "
              f"Delta phi(k=2000)={v['dphi_full_at_k2000']:+.6f}")
    print(f"  asymptotic LP optimum s_asym = {asym['asymptotic_lp_s']:+.6f}")
    print(f"  asymptotic LP w = "
          f"{ {k: round(v, 6) for k, v in (asym['asymptotic_lp_w'] or {}).items()} }")

    # properness check: phi(n)/log n along large families (full w)
    print("\nProperness phi(n)/log n at large n (full w):")
    prop = {}
    for name, n in [("mersenne 2^2000-1", (1 << 2000) - 1),
                    ("pow2+1 2^2000+1", (1 << 2000) + 1),
                    ("pred_mersenne k=2001", family_n("pred_mersenne_a2", 2001)),
                    ("run_peak t=1000", 2 * 3**1000 - 1)]:
        phi = log_int(n) + float(features(n) @ w_by_variant["full"])
        prop[name] = phi / log_int(n)
        print(f"  {name:24s} phi/log n = {prop[name]:+.4f}")
    results["properness_phi_over_log_n"] = prop
    # min phi/log n over a held-out subsample, normalised vs not
    sub = held["n"][::20]
    for lab in ("full", "full_no_properness"):
        ratios = [(log_int(n) + float(features(n) @ w_by_variant[lab]))
                  / log_int(n) for n in sub]
        results.setdefault("heldout_phi_over_log_n_min", {})[lab] = \
            float(min(ratios))
        print(f"  held-out min phi/log n [{lab}] = {min(ratios):+.4f} "
              f"(subsample {len(sub)})")

    print("\n=== Sanity: 3n-1 map ===")
    sanity = sanity_3n_minus_1(w_by_variant["full"], args.rounds)
    results["sanity_3n_minus_1"] = sanity
    print(f"  cycle-only LP minimax s = {sanity['cycle_only_lp_s']:+.6f} "
          f"(must be >= 0; n=1 gives Delta phi = 0 identically)")
    print(f"  max Delta phi on cycle points with 3n+1 full w = "
          f"{sanity['max_dphi_on_cycles_with_3nplus1_w']:+.6f} (must be >= 0)")
    cm = sanity["cegis_3n_minus_1"]
    print(f"  3n-1 CEGIS: status={cm['status']} rounds={cm['rounds']} "
          f"s_lp={cm['s_lp_final']:+.6f} pool_max={cm['pool_max_dphi']:+.6f} "
          f"at {cm['pool_argmax_label']}")

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "..", "data", "cegis_potential_results.json")
    with open(out_path, "w") as fh:
        json.dump(results, fh, indent=1)
    print(f"\nWrote {out_path}  (total {time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
