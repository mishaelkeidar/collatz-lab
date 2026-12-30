#!/usr/bin/env python3
"""
Track B (30 Dec 2026, after midnight): SMT/SAT unsatisfiability for
hypothetical Collatz cycles of the accelerated map

    T(x) = (3x+1) / 2^a,   a = v2(3x+1),   x odd.

Question: can an SMT solver prove "no nontrivial positive cycle with
exactly m odd elements" for small m, what exactly does such an unsat
result prove, and how does it compare with the exhaustive
exponent-composition enumeration already in the journal (m <= 20,
2,333,838,384 compositions, reports/track-a/trackA_notes.md sec. 4)?

Environment (checked 30 Dec 2026):
  * No z3 / cvc5 / minisat / kissat / cadical binaries on PATH,
    no z3 / pysat python packages preinstalled.
  * `pip3 install --user --break-system-packages z3-solver` -> z3 5.5.0
    (40.3 MB wheel).  ENABLE_USER_SITE is False in this python, so the
    user site-packages dir is added to sys.path below (equivalently run
    with PYTHONPATH=$HOME/.local/lib/python3.12/site-packages).
  * `pip3 install --user --break-system-packages cvc5` -> cvc5 1.5.0
    (14.5 MB wheel), used only as an independent cross-check on the
    SMT-LIB text emitted by z3.  If cvc5 is absent that section is
    skipped, not faked.

Encodings
---------
A cycle is x_0..x_{m-1} (odd), indices mod m, with exponents a_i >= 1:
    2^{a_i} * x_{i+1} = 3 x_i + 1.                         (*)
x_{i+1} odd is exactly the statement a_i = v2(3x_i+1) (the quotient
(3x_i+1)/2^{a_i} is odd), so (*) + oddness is the exact-exponent
condition; no separate v2 constraint is needed or added.

(1) INT encoding (unbounded integers, QF_LIA with disjunctions):
    x_i >= 1, x_i odd, Or(x_i > 1), and per step
    Or_{a=1..amax} (2^a x_{i+1} = 3 x_i + 1).
    No bound on x_i at all.  The only finiteness input is amax.
    Lemma L1 (amax = m+1 suffices): for a positive cycle,
    2^A = prod_i (3 + 1/x_i) <= 4^m, so A <= 2m and
    a_i <= A-(m-1) <= m+1.  (Product telescopes from (*) / x_i.)
    So INT-unsat at given m + L1 = no nontrivial positive m-cycle,
    modulo solver correctness.  Variants: + x_0 = max (rotation
    symmetry breaking: some rotation of any cycle has x_0 maximal),
    + x_i >= 3 (a nontrivial cycle cannot contain 1: T(1)=1 forces
    all elements 1), selector-Boolean encoding of a_i with a sum-A
    constraint (tried; slower, see report).

(2) BV encoding (bit-vectors, widened so nothing wraps):
    x_i is W-bit unsigned, zero-extended to W2 = W + amax + 2 bits;
    step equation Or_a ((x_{i+1} << a) = 3 x_i + 1) in W2 bits.
    LHS < 2^{W+amax}, RHS < 3*2^W + 1 < 2^{W+2}, so with W2 as above
    the BV equation is the exact integer equation for x_i < 2^W.
    *** The width bound IS an assumption: BV-unsat alone only excludes
    cycles with all x_i < 2^W. ***  It becomes unconditional for the
    given m only via Lemma L2 below, which bounds x_i for a
    nontrivial cycle; we then take W = bit_length(B(m)) so that
    x_i <= B(m) < 2^W covers every hypothetical cycle.
    Lemma L2: nontrivial => x_i >= 3, so 3^m < 2^A <= (10/3)^m
    (exact integer A-range computed below, no floats), hence
    a_i <= Ahi-m+1, and with C_r the usual cycle numerator,
    x_r = C_r/(2^A-3^m),
    C_r = sum_{j=0}^{m-1} 3^{m-1-j} 2^{p_j},  p_j = a_r+...+a_{r+j-1},
    p_j <= A-(m-j)  (the remaining m-j exponents are >= 1), so
    C_r <= 2^{A-m} * sum_j 3^{m-1-j} 2^j = 2^{A-m} (3^m - 2^m),
    x_r <= B(m) := max_{A in range} floor(2^{A-m}(3^m-2^m)/(2^A-3^m)).
    B(m) is small for small m (B(15)=3018, B(20)=17666) because
    2^A-3^m is not yet tiny compared with the numerator bound.
    m in {1,2,4}: the A-range is empty, i.e. the inequalities alone
    already exclude a nontrivial cycle (known; journal trackA_notes).

Sanity / adversarial checks (each claim gets a breaking test):
  * trivial cycle SAT (m=1, x=1, a=2); m=3 all-ones SAT but NOT
    primitive -- "length m" in the encoding means m labelled slots,
    repetitions allowed; nontriviality is what excludes them.
  * sign flip: 3x+1 with x_i <= -1, some x_i < -1: SAT at m=2
    (-5,-7) and m=7 (-17 cycle).  Positivity is load-bearing.
  * 3x-1 with x_i >= 1 nontrivial: SAT at m=2 (5,7), m=7 (17 cycle).
  * drop oddness: still unsat -- oddness is REDUNDANT in the cyclic
    encoding, since 2^{a_i} x_{i+1} = 3x_i+1 with a_i>=1 forces
    3x_i+1 even, i.e. x_i odd, for every i.  (It would matter in an
    open chain, for the last element.)
  * drop cycle closure (open chain): SAT trivially.
  * naive BV without widening: wrap-around creates spurious SAT.
  * amax too small (m=1, amax=1): trivial cycle becomes unsat --
    the amax bound must be proved (L1/L2), not chosen for convenience.
  * every SAT model returned is re-verified in plain Python
    (exact v2, closure), independent of the solver.

Certificates: z3 unsat core (tracked assertions) and z3 proof object
(global proof=True) are produced for m=3 and their sizes reported;
the core is ALL assertions (uninformative) and the proof is in z3's
own format with no independent checker installed here, so neither is
treated as a checkable certificate.  The cvc5 cross-check on the
emitted SMT-LIB is the practical independence test.

What finite-m unsat does NOT prove: anything about m' > m, anything
about divergent trajectories, and (for BV without L2) anything about
cycles with an element >= 2^W.  See the .md report.
"""

import math
import os
import sys
import time
from fractions import Fraction
from itertools import combinations

# --- make pip --user installs importable (ENABLE_USER_SITE is False) ---
for _p in (os.path.expanduser("~/.local/lib/python3.12/site-packages"),):
    if os.path.isdir(_p) and _p not in sys.path:
        sys.path.insert(0, _p)

import z3  # noqa: E402

RESULTS = []


def log(line=""):
    print(line, flush=True)
    RESULTS.append(line)


# ---------------------------------------------------------------- lemmas
def a_range(m):
    """Exact A-range for a nontrivial positive cycle: 3^m < 2^A <= (10/3)^m.
    Returns (Alo, Ahi) with Alo > Ahi iff empty.  Integer arithmetic only."""
    alo = 1
    while 2 ** alo <= 3 ** m:
        alo += 1
    ahi = alo
    while 3 ** m * 2 ** (ahi + 1) <= 10 ** m:
        ahi += 1
    if 3 ** m * 2 ** ahi > 10 ** m:
        ahi = alo - 1
    return alo, ahi


def x_bound(m):
    """B(m) from Lemma L2, or None if the A-range is empty."""
    alo, ahi = a_range(m)
    if alo > ahi:
        return None
    return max((2 ** (A - m) * (3 ** m - 2 ** m)) // (2 ** A - 3 ** m)
               for A in range(alo, ahi + 1))


def verify_lemma_L2_algebra(mmax=9):
    """Adversarial check of the C_r formula and the C_r bound on every
    composition with A in range, m <= mmax, in exact rationals:
    x0 = C/(2^A-3^m) must satisfy the m step equations cyclically
    (as rationals), and C <= 2^{A-m}(3^m-2^m)."""
    checked = 0
    for m in range(1, mmax + 1):
        alo, ahi = a_range(m)
        for A in range(alo, ahi + 1):
            for cuts in combinations(range(1, A), m - 1):
                a = [cuts[0]] + [cuts[i + 1] - cuts[i]
                                  for i in range(m - 2)] + [A - cuts[-1]] \
                    if m > 1 else [A]
                assert sum(a) == A and all(v >= 1 for v in a)
                C, prefix = 0, 0
                for j in range(m):
                    C += 3 ** (m - 1 - j) * 2 ** prefix
                    prefix += a[j]
                assert C <= 2 ** (A - m) * (3 ** m - 2 ** m), (m, a, C)
                x = Fraction(C, 2 ** A - 3 ** m)
                xs = [x]
                for i in range(m):
                    xs.append((3 * xs[-1] + 1) / 2 ** a[i])
                assert xs[-1] == xs[0], (m, a, xs)
                checked += 1
    log(f"L2 algebra verified on {checked} compositions (m<={mmax}): "
        f"C formula closes cyclically, C <= 2^(A-m)(3^m-2^m) always.")


# ---------------------------------------------------------------- helpers
def v2(n):
    assert n != 0
    return (n & -n).bit_length() - 1


def verify_model(xs, sign=+1):
    """Independent Python check: xs is an exact accelerated cycle."""
    exps = []
    for i, x in enumerate(xs):
        y = 3 * x + sign
        a = v2(y)
        assert y // 2 ** a == xs[(i + 1) % len(xs)], (xs, i)
        assert x % 2 == 1
        exps.append(a)
    return exps


def solve_int(m, amax=None, sign=+1, domain="pos", nontrivial=True,
              max_first=False, ge3=False, odd=True, close=True,
              timeout_ms=30000, track=False, selectors=False):
    """INT encoding. domain: 'pos' (x>=1) or 'neg' (x<=-1)."""
    if amax is None:
        amax = m + 1
    s = z3.Solver()
    s.set(timeout=timeout_ms)
    n = m if close else m + 1
    x = [z3.Int(f"x{i}") for i in range(n)]

    def add(c, name):
        if track:
            s.assert_and_track(c, name)
        else:
            s.add(c)

    for i in range(n):
        if domain == "pos":
            add(x[i] >= (3 if ge3 else 1), f"dom{i}")
        else:
            add(x[i] <= -1, f"dom{i}")
        if odd:
            add(x[i] % 2 == 1, f"odd{i}")
    if max_first:
        for i in range(1, m):
            add(x[0] >= x[i], f"max{i}")
    if nontrivial and not ge3:
        if domain == "pos":
            add(z3.Or([xi > 1 for xi in x[:m]]), "nontriv")
        else:
            add(z3.Or([xi < -1 for xi in x[:m]]), "nontriv")
    steps = m if close else m
    if selectors:
        terms = []
        for i in range(steps):
            nxt = x[(i + 1) % m] if close else x[i + 1]
            bs = []
            for a in range(1, amax + 1):
                b = z3.Bool(f"b{i}_{a}")
                bs.append(b)
                s.add(z3.Implies(b, (2 ** a) * nxt == 3 * x[i] + sign))
                terms.append(a * z3.If(b, 1, 0))
            s.add(z3.PbEq([(b, 1) for b in bs], 1))
        alo = math.floor(m * math.log2(3)) + 1
        s.add(z3.Sum(terms) >= alo, z3.Sum(terms) <= 2 * m)
    else:
        for i in range(steps):
            nxt = x[(i + 1) % m] if close else x[i + 1]
            add(z3.Or([(2 ** a) * nxt == 3 * x[i] + sign
                       for a in range(1, amax + 1)]), f"step{i}")
    t = time.time()
    r = s.check()
    dt = time.time() - t
    model = None
    if r == z3.sat:
        model = [s.model()[xi].as_long() for xi in x]
    core = [str(c) for c in s.unsat_core()] if (r == z3.unsat and track) else None
    return r, dt, model, core, s


def solve_bv(m, W=None, timeout_ms=30000, max_first=True, widen=True):
    """BV encoding. Default W from Lemma L2 bound B(m); widen=False is
    the naive wrapping encoding (adversarial demo only)."""
    alo, ahi = a_range(m)
    B = x_bound(m)
    amax = (ahi - m + 1) if B is not None else m + 1
    if W is None:
        W = max(2, B.bit_length()) if B is not None else 8
    W2 = W + amax + 2 if widen else W
    s = z3.Solver()
    s.set(timeout=timeout_ms)
    x = [z3.BitVec(f"x{i}", W) for i in range(m)]
    for i in range(m):
        s.add(z3.UGE(x[i], 3), z3.Extract(0, 0, x[i]) == 1)
        if max_first:
            s.add(z3.UGE(x[0], x[i]))
        if widen:
            xi = z3.ZeroExt(W2 - W, x[i])
            xn = z3.ZeroExt(W2 - W, x[(i + 1) % m])
        else:
            xi, xn = x[i], x[(i + 1) % m]
        s.add(z3.Or([(xn << a) == 3 * xi + 1 for a in range(1, amax + 1)]))
    t = time.time()
    r = s.check()
    dt = time.time() - t
    model = None
    if r == z3.sat:
        model = [s.model()[xi].as_long() for xi in x]
    return r, dt, model, (W, W2, amax, B, alo, ahi), s


# ---------------------------------------------------------------- main
def main():
    # Fixed seeds: BV frontier timing is strongly seed-dependent
    # (m=22: 4.7s / 9.9s / 23.9s / unknown-at-30s for seeds 42/1/3/2).
    z3.set_param("sat.random_seed", 42)
    z3.set_param("smt.random_seed", 42)
    log(f"z3 version: {z3.get_version_string()} (random_seed=42)")
    verify_lemma_L2_algebra()

    log("\n== Lemma L2 bounds (exact A-range, B(m), BV width) ==")
    for m in range(1, 27):
        alo, ahi = a_range(m)
        B = x_bound(m)
        if B is None:
            log(f"m={m:2d}  A-range empty (inequalities alone exclude)")
        else:
            log(f"m={m:2d}  A in [{alo},{ahi}]  amax_i={ahi-m+1}  "
                f"B(m)={B}  W={max(2, B.bit_length())}")

    log("\n== (1) INT encoding, base: x>=1 odd, some x>1, amax=m+1 (L1), "
        "NO x bound ==")
    for m in range(1, 11):
        r, dt, model, _, _ = solve_int(m, timeout_ms=30000)
        log(f"INT base   m={m:2d}  {r}  {dt:.2f}s")
        assert model is None

    log("\n== (1b) INT + x0=max rotation breaking (amax=m+1, no x bound) ==")
    for m in range(8, 13):
        r, dt, model, _, _ = solve_int(m, max_first=True, ge3=True,
                                       timeout_ms=30000)
        log(f"INT max    m={m:2d}  {r}  {dt:.2f}s")

    log("\n== (1c) INT selector-Boolean encoding + sum-A constraint "
        "(expected slower) ==")
    for m in (8, 9, 10):
        r, dt, model, _, _ = solve_int(m, selectors=True, max_first=True,
                                       ge3=True, timeout_ms=20000)
        log(f"INT sel    m={m:2d}  {r}  {dt:.2f}s")

    log("\n== (2) BV encoding, W from L2 bound, widened (no wrap), "
        "x>=3 odd, x0=max ==")
    for m in range(1, 27):  # m=26 = frontier probe (unknown at 30s in prototyping)
        if x_bound(m) is None:
            log(f"BV         m={m:2d}  skipped: A-range empty")
            continue
        r, dt, model, (W, W2, amax, B, alo, ahi), _ = solve_bv(
            m, timeout_ms=45000)
        log(f"BV         m={m:2d}  W={W} W2={W2} amax={amax} B={B}  "
            f"{r}  {dt:.2f}s")
        assert model is None

    log("\n== (2b) BV ablation: fixed larger W at m=10 (bound assumption "
        "explicit) ==")
    for W in (10, 16, 24, 32):
        r, dt, model, info, _ = solve_bv(10, W=W, timeout_ms=60000)
        log(f"BV m=10 W={W:2d} (excludes only x<2^{W} by itself)  "
            f"{r}  {dt:.2f}s")
    r, dt, model, info, _ = solve_bv(12, max_first=False, timeout_ms=60000)
    log(f"BV m=12 no-max-rotation  {r}  {dt:.2f}s")

    log("\n== Sanity: known cycles must be SAT, models re-verified ==")
    cases = [
        ("trivial 3x+1 m=1", dict(m=1, nontrivial=False), +1),
        ("trivial repeated m=3 (not primitive)",
         dict(m=3, nontrivial=False), +1),
        ("negative 3x+1 m=1 (-1)", dict(m=1, domain="neg",
                                         nontrivial=False), +1),
        ("negative 3x+1 m=2 (-5)", dict(m=2, domain="neg"), +1),
        ("negative 3x+1 m=7 (-17)", dict(m=7, domain="neg"), +1),
        ("3x-1 positive m=1 (1)", dict(m=1, sign=-1,
                                       nontrivial=False), -1),
        ("3x-1 positive m=2 (5)", dict(m=2, sign=-1), -1),
        ("3x-1 positive m=7 (17)", dict(m=7, sign=-1), -1),
    ]
    for name, kw, sign in cases:
        r, dt, model, _, _ = solve_int(timeout_ms=30000, **kw)
        exps = verify_model(model, sign=sign) if model else None
        log(f"{name}: {r} model={model} exponents={exps} ({dt:.2f}s)")
        assert r == z3.sat

    log("\n== Adversarial breaks ==")
    # drop oddness
    r, dt, model, _, _ = solve_int(2, odd=False, timeout_ms=30000)
    log(f"drop oddness m=2: {r} model={model} "
        f"(oddness redundant cyclically: step eq. forces x_i odd)")
    # drop closure: open chain of 3 steps
    r, dt, model, _, _ = solve_int(3, close=False, timeout_ms=30000)
    log(f"drop closure (chain) m=3: {r} model={model}")
    # amax too small kills the trivial cycle
    r, dt, model, _, _ = solve_int(1, amax=1, nontrivial=False,
                                   timeout_ms=30000)
    log(f"amax=1 at m=1 (trivial cycle needs a=2): {r} "
        f"(bound must be proved, cf. L1)")
    # amax too small kills -17 (needs a=4 somewhere)
    r, dt, model, _, _ = solve_int(7, amax=3, domain="neg",
                                   timeout_ms=30000)
    log(f"amax=3 negative m=7 (-17 needs a=4): {r} model={model}")
    # naive BV wrap
    r, dt, model, info, _ = solve_bv(1, W=8, widen=False,
                                     timeout_ms=30000)
    log(f"naive BV no-widen m=1 W=8, x>=3 odd: {r} model={model} "
        f"(wrap-around spurious if sat)")
    if model:
        x0 = model[0]
        log(f"   check: 3*{x0}+1={3*x0+1}; exact T({x0})="
            f"{(3*x0+1)//2**v2(3*x0+1)} != {x0} in integers")

    log("\n== Certificates at m=3 (INT, ge3+max) ==")
    r, dt, model, core, s = solve_int(3, ge3=True, max_first=True,
                                      track=True, timeout_ms=30000)
    log(f"unsat core ({len(core)} tracked assertions): {sorted(core)}")
    log(f"SMT-LIB size: {len(s.to_smt2())} chars")
    # Proof object needs the global proof parameter set BEFORE any
    # solver is created in the process (setting it later silently
    # yields "there is no current proof"), so use a subprocess.
    import subprocess
    out = subprocess.run([sys.executable, os.path.abspath(__file__),
                          "--proof-demo"], capture_output=True, text=True,
                         timeout=120)
    log("z3 proof subprocess: " + (out.stdout.strip() or out.stderr.strip()))

    log("\n== Independent cross-check with cvc5 on z3-emitted SMT-LIB ==")
    try:
        import cvc5
        from cvc5 import InputParser, Solver as CvcSolver, TermManager
    except ImportError:
        log("cvc5 not installed; cross-check skipped")
        return
    log(f"cvc5 version: {cvc5.__version__}")
    # NOTE: cvc5 BV m=15 gave no result within ~3 min and was killed
    # (its tlimit option was not honoured through the parser path used
    # here); keep cvc5 cases to ones observed to finish.
    for label, logic, solver_obj in [
            ("INT m=5", "QF_LIA", solve_int(5, ge3=True, max_first=True,
                                            timeout_ms=60000)[4]),
            ("INT m=6", "QF_LIA", solve_int(6, ge3=True, max_first=True,
                                            timeout_ms=60000)[4]),
            ("BV m=12", "QF_BV", solve_bv(12, timeout_ms=60000)[4]),
            ("BV m=10", "QF_BV", solve_bv(10, timeout_ms=60000)[4])]:
        txt = f"(set-logic {logic})\n" + solver_obj.to_smt2()
        slv = CvcSolver(TermManager())
        slv.setOption("tlimit", "30000")
        parser = InputParser(slv)
        parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, txt, label)
        out, t = [], time.time()
        while True:
            cmd = parser.nextCommand()
            if cmd.isNull():
                break
            res = cmd.invoke(slv, parser.getSymbolManager())
            if res:
                out.append(res.strip())
        log(f"cvc5 {label}: {out} ({time.time()-t:.2f}s, "
            f"SMT-LIB {len(txt)} chars)")


def proof_demo():
    z3.set_param(proof=True)
    r, dt, model, _, s = solve_int(3, ge3=True, max_first=True,
                                   timeout_ms=30000)
    try:
        print(f"m=3 {r}, proof object {len(s.proof().sexpr())} chars sexpr "
              f"(z3-internal format, no independent checker here)")
    except Exception as e:  # noqa: BLE001
        print(f"m=3 {r}, proof unavailable ({e})")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--proof-demo":
        proof_demo()
    else:
        main()
