#!/usr/bin/env python3
"""
Track B, 30 Dec 2026: falsifiable mini-tests / proved obstructions for
directions 23 (matroids), 25 (structural Ramsey), 27 (matching),
28 (graph coloring), 32 (bifurcation), 38 (algebraic topology),
40 (symplectic geometry).

No proof of Collatz and no novelty claim.  Tiers are labelled in the
generated .md: proved here / computed exactly (finite) / cited standard
theorem / heuristic-empirical.

Definitions (journal, reports/track-b/trackB_transition_graph_2026-12-29.md):
  T_s(x) = (3x+s)/2^{v2(3x+s)}, x odd, s = +1 (Collatz) or -1 (control).
  G_k^s: vertices odd residues mod 2^k; edge r->s' iff some odd lift
  x = r (mod 2^k) has T_s(x) = s' (mod 2^k)  (support graph; T itself
  is not well defined on residues mod 2^k).
  Succ(r) = coset (3r+s)/2^{a(r)} mod 2^{k-a(r)}  (size 2^{a(r)}),
  a(r)=v2(3r+s)<k, except r* with 3r*+s=0 mod 2^k, Succ(r*)=all,
  bookkeeping a(r*)=k.  In-degree is exactly k (journal, re-verified).
"""
import itertools
import math
import random
from collections import Counter, deque
from fractions import Fraction
from pathlib import Path

OUT = (Path(__file__).resolve().parents[2] / "reports" / "track-b"
       / "trackB_untried16_2026-12-30.md")
lines = []
def emit(s=""):
    lines.append(s)

# ---------------------------------------------------------------- basics
def v2(n):
    assert n != 0
    return (n & -n).bit_length() - 1

def T(x, sign=+1):
    v = 3 * x + sign
    a = v2(v)
    return v // (2 ** a), a

def G(k, sign=+1):
    """Return (verts, directed edges as index pairs, a_of_vertex list)."""
    mod = 1 << k
    verts = list(range(1, mod, 2))
    idx = {r: i for i, r in enumerate(verts)}
    edges, avals = [], []
    for r in verts:
        v = 3 * r + sign
        if v % mod == 0:
            avals.append(k)
            succ = verts[:]
        else:
            a = v2(v)
            assert a < k
            avals.append(a)
            y = (v >> a) % (1 << (k - a))
            succ = [s for s in verts if s % (1 << (k - a)) == y]
        edges += [(idx[r], idx[s]) for s in succ]
    return verts, edges, avals

def underlying(k, sign=+1):
    verts, edges, avals = G(k, sign)
    n = len(verts)
    adj = [0] * n
    und = set()
    loops = 0
    for a, b in edges:
        if a == b:
            loops += 1
        else:
            und.add((min(a, b), max(a, b)))
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    return verts, edges, avals, sorted(und), loops, adj

def cycle_value(word, sign=+1):
    """Fixed point of x -> (3^m x + C)/2^A for exponent word; exact."""
    P, Q, D = Fraction(1), Fraction(0), 1
    for a in word:
        P *= 3
        Q = 3 * Q + sign * D
        D *= 2 ** a
    return Q / (D - P), Q, D

def cylinder_rep(word, sign=+1):
    """Odd rep mod 2^{A+1} realising exponent word (journal cylinder)."""
    m, A = len(word), sum(word)
    _, C, D = cycle_value(word, sign)          # composition (3^m x+C)/2^A
    mod = 1 << (A + 1)
    x = ((D - int(C)) * pow(3 ** m, -1, mod)) % mod
    assert x % 2 == 1
    # verify exponents of the representative itself
    y, got = x, []
    for _ in range(m):
        y, a = T(y, sign)
        got.append(a)
    assert got == list(word), (word, sign, x, got)
    return x

# Master adversarial control: negation conjugacy / graph isomorphism.
for x in range(-999, 1000, 2):
    if x == 0:
        continue
    assert T(-x, +1)[0] == -T(x, -1)[0] and T(-x, +1)[1] == T(x, -1)[1]
for k in range(2, 9):
    vp, ep, _ = G(k, +1)
    vm, em, _ = G(k, -1)
    assert vp == vm
    n = len(vp)
    assert Counter(b for _, b in ep) == Counter({i: k for i in range(n)})
    assert len(ep) == k * n
    neg = {r: (-r) % (1 << k) for r in vp}
    idx = {r: i for i, r in enumerate(vp)}
    image = {(idx[neg[vp[a]]], idx[neg[vp[b]]]) for a, b in ep}
    assert image == set(em), k   # G_k^+ isomorphic to G_k^- via r -> -r

emit("# Track B — untried directions 23, 25, 27, 28, 32, 38, 40 (30 Dec 2026)")
emit()
emit("Quota at session start 59% (< 80% guard, per task). No proof of")
emit("Collatz, no novelty claim. Each direction: charitable formulation,")
emit("support / break / undecided criteria stated first, exact result,")
emit("adversarial control (3n-1 and almost-all vs all). Tiers: **proved**")
emit("(here, on paper), **computed** (exact, finite range stated),")
emit("**cited** (standard theorem used as hypothesis), **heuristic**")
emit("(empirical / iid model). Script: `experiments/track-b/trackB_untried16_2026-12-30.py`")
emit("(assertions throughout; this file is its output).")
emit()
emit("## Master control (proved): sign-blindness of the residue/dynamical shadow")
emit()
emit("Negation conjugates the two signs on odd integers and on odd Z_2:")
emit("T_+(-x) = -T_-(x) with the same exponent v2(3x-1) (checked exactly")
emit("for odd |x| < 1000; the identity is one line of algebra). Hence")
emit("r -> -r mod 2^k is an isomorphism G_k^+ ~= G_k^- (checked k <= 8),")
emit("every exponent word is realisable in both signs (cylinder, journal;")
emit("re-verified below), and any invariant of the abstract graph G_k, of")
emit("the exponent shift, or of the topological dynamical system")
emit("(odd Z_2, T) is identical for 3n+1 and 3n-1 — while their positive")
emit("cycles differ: 3n-1 has 1, (5,7), (17,25,37,55,41,61,91); these are")
emit("exactly the negatives of the 3n+1 cycles -1, (-5,-7), -17... (journal).")
emit("Positivity/integrality is archimedean data that these shadows erase.")
emit("Each test below therefore has to beat this control, not just exist.")
emit()

# ---------------------------------------------------------------- 23 matroids
emit("## 23. Matroids")
emit()
emit("Charitable formulations: (i) graphic matroid of G_k; (ii) family of")
emit("realisable exponent-support sets; (iii) descent-threshold family;")
emit("(iv) linear matroid of the cycle-equation matrix.")
emit("Support: a matroid invariant restricting exponent words beyond their")
emit("sum, or separating 3n+1 positive cycles from 3n-1. Break: the natural")
emit("candidates collapse to free/uniform/graphic and are sign-blind.")
emit("Undecided: a matroid whose ground set encodes lift size/positivity")
emit("(none formulated; that would likely be potential/Diophantine data).")
emit()
# (ii) free matroid: all support sets realisable, both signs
m = 5
for sign in (+1, -1):
    for word in itertools.product((1, 2, 3), repeat=m):
        cylinder_rep(word, sign)
supports = set()
for bits in itertools.product((0, 1), repeat=m):
    word = tuple(2 if b else 1 for b in bits)
    cylinder_rep(word, +1); cylinder_rep(word, -1)
    supports.add(frozenset(i for i, b in enumerate(bits) if b))
assert len(supports) == 2 ** m
emit(f"- **Proved/computed:** every exponent word in {{1,2,3}}^{m} is")
emit(f"  realisable in both signs (cylinder representative constructed and")
emit(f"  verified, {2*3**m} words), so the support family")
emit(f"  {{i : a_i >= 2}} is all {2**m} subsets of [{m}]: the **free matroid**")
emit("  U_{m,m}. No dependence, no restriction. In general this is the")
emit("  journal's 'no forbidden exponent word', restated.")
# (iii) uniform matroid from descent threshold
mm, cap = 10, 5
indep = [frozenset(s) for r in range(mm + 1)
         for s in itertools.combinations(range(mm), r) if r <= cap]
indep_set = set(indep)
assert frozenset() in indep_set
for A in indep:
    for B in indep:
        if len(A) < len(B):
            assert any((A | {e}) in indep_set for e in B - A)
emit(f"- **Computed:** descent-threshold family on [{mm}] with a_i in {{1,2}},")
emit(f"  independent iff sum a_i <= {mm+cap} iff |S| <= {cap}: matroid axioms")
emit(f"  verified over all {len(indep)} independent sets — it is the")
emit(f"  **uniform matroid** U_{{{cap},{mm}}}. It sees only |S| (i.e. the sum")
emit("  A), never positions/order, and is identical for 3n-1. (The reverse")
emit("  threshold sum > m log2(3) is upward-closed, empty set excluded:")
emit("  not a matroid at all.)")
# (i) graphic matroid
rows = []
for k in range(2, 8):
    verts, edges, avals, und, loops, adj = underlying(k)
    n = len(verts)
    seen, dq = {0}, deque([0])
    while dq:
        u = dq.popleft()
        for w in range(n):
            if adj[u] >> w & 1 and w not in seen:
                seen.add(w); dq.append(w)
    assert len(seen) == n                      # underlying graph connected
    rows.append((k, n, len(und), loops, n - 1, len(und) - n + 1))
emit("- **Computed + cited** (graphic matroid is standard): underlying")
emit("  simple graph of G_k is connected; loops (never independent) deleted.")
emit()
emit("  | k | N | E_undirected | loops | graphic rank N-1 | nullity E-N+1 |")
emit("  |---|---|---|---|---|---|")
for r in rows:
    emit(f"  | {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]} | {r[5]} |")
emit()
emit("  Bases are spanning trees of a sign-blind graph (master control):")
emit("  rank/nullity are functions of counts already in the journal.")
# (iv) cycle matrix linear matroid
def det_bareiss(M):
    M = [row[:] for row in M]; n = len(M); prev = 1; sign = 1
    for c in range(n - 1):
        if M[c][c] == 0:
            for r in range(c + 1, n):
                if M[r][c]:
                    M[c], M[r] = M[r], M[c]; sign = -sign; break
        for i in range(c + 1, n):
            for j in range(c + 1, n):
                M[i][j] = (M[i][j] * M[c][c] - M[i][c] * M[c][j]) // prev
        prev = M[c][c]
    return sign * M[n - 1][n - 1]

def rank_mod(M, p):
    M = [[x % p for x in row] for row in M]; n = len(M); r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if M[i][c] % p), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(n):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r

for word in [(1, 1, 2, 2), (1, 2, 1, 2), (2,), (1, 1, 1, 2, 1, 1, 4)]:
    mm2 = len(word)
    M = [[0] * mm2 for _ in range(mm2)]
    for i, a in enumerate(word):
        M[i][i] = -3
        M[i][(i + 1) % mm2] += 2 ** a
    d = det_bareiss(M)
    assert abs(d) == abs(2 ** sum(word) - 3 ** mm2) and d != 0
emit("- **Proved/computed:** cycle matrix (2^{a_i} x_{i+1} - 3 x_i) has")
emit("  |det| = |2^A - 3^m| != 0 always (unique factorisation; verified")
emit("  exactly on sample words incl. (1,1,2,2) and the -17 word), so its")
emit("  columns are independent over Q for every word: again the **free")
emit("  matroid**. Rank drops mod p iff p | 2^A - 3^m (e.g. word (1,1,2,2):")
w = (1, 1, 2, 2)
M = [[0] * 4 for _ in range(4)]
for i, a in enumerate(w):
    M[i][i] = -3; M[i][(i + 1) % 4] += 2 ** a
assert rank_mod(M, 17) == 3 and rank_mod(M, 5) == 4
emit("  det = 17, rank 3 mod 17, rank 4 mod 5) — that is exactly the")
emit("  known Diophantine divisibility Delta | C, repackaged, sign-blind")
emit("  (Delta depends only on A, m).")
emit("- Verdict: **break** for all four charitable candidates. Next step:")
emit("  none as a standalone direction; a matroid encoding archimedean")
emit("  size would first have to be formulated and shown not to be the")
emit("  potential/Diophantine machinery in disguise.")
emit()

# ---------------------------------------------------------------- 25 Ramsey
emit("## 25. Structural Ramsey theory")
emit()
emit("Charitable formulation: some finite length L forces, in every long")
emit("orbit segment, a structured sub-block (contiguous, mean exponent")
emit("> log2 3, length >= 2) giving descent; or a Ramsey-homogeneous")
emit("subsequence carrying a dynamical conclusion.")
emit("Support: such an L, or an order-independent conclusion from a")
emit("homogeneous subsequence. Break: arbitrarily long realisable words")
emit("with no descent block, and permutations with identical subsequence/")
emit("multiset data but different cycle integrality. Undecided: Ramsey")
emit("structure that preserves adjacency/order — that is word combinatorics,")
emit("where the journal already has 'no forbidden word'.")
emit()
L = 50
x_plus = 2 ** (L + 1) - 1
y, exps = x_plus, []
for _ in range(L):
    y, a = T(y, +1); exps.append(a)
assert exps == [1] * L
x_minus = 2 ** (L + 1) + 1
y, exps = x_minus, []
for _ in range(L):
    y, a = T(y, -1); exps.append(a)
assert exps == [1] * L
emit(f"- **Proved/computed:** word 1^{L} is realised in both signs")
emit(f"  (x = 2^{L+1}-1 for 3n+1, x = 2^{L+1}+1 for 3n-1; first {L} exponents")
emit("  verified all 1; same for every L by the cylinder). Every contiguous")
emit("  sub-block has mean exponent 1 < log2 3: **no finite L forces a")
emit("  descent block**. This is a single exceptional orbit segment, so")
emit("  almost-all/iid statements cannot repair it.")
alt = tuple(1 if i % 2 == 0 else 2 for i in range(L))
cylinder_rep(alt, +1); cylinder_rep(alt, -1)
emit(f"- **Computed:** alternating word (1,2)^{L//2} also realised in both")
emit("  signs: longest homogeneous contiguous run is 1, mean 1.5 < log2 3.")
emit("  Contiguous Ramsey forcing fails in both directions.")
perms = sorted(set(itertools.permutations((1, 1, 2, 2))))
vals = {p: cycle_value(p, +1)[0] for p in perms}
emit("- **Computed:** subsequence/multiset data cannot carry the conclusion.")
emit("  Permutations of (1,1,2,2) (same m, A, multiset, same homogeneous")
emit("  subsequences) have cycle values x = C/(2^A-3^m):")
for p in perms:
    emit(f"    {p}: x = {vals[p]}")
assert vals[(1, 2, 1, 2)] == -5 and vals[(2, 1, 2, 1)] == -7
assert all(vals[p].denominator == 17 for p in perms
           if p not in [(1, 2, 1, 2), (2, 1, 2, 1)])
emit("  Two rotations give the integer cycle -5/-7; the other orders give")
emit("  denominator 17, non-integer. Order (which Ramsey extraction")
emit("  discards) is exactly what C and integrality depend on. For 3n-1")
emit("  all values negate (5, 7 vs 101/17 etc.).")
# empirical control
rng = random.Random(20261230)
start = rng.getrandbits(4096) | 1 | (1 << 4095)
def orbit_exps(x, sign, steps):
    out = []
    for _ in range(steps):
        x, a = T(x, sign); out.append(a)
    assert x > 1
    return out
def longest_run(seq, val):
    best = cur = 0
    for a in seq:
        cur = cur + 1 if a == val else 0
        best = max(best, cur)
    return best
iid = []
for _ in range(2000):
    a = 1
    while rng.random() < 0.5:
        a += 1
    iid.append(a)
for name, seq in [("3n+1 orbit, 4096-bit start", orbit_exps(start, +1, 2000)),
                  ("3n-1 orbit, same start", orbit_exps(start, -1, 2000)),
                  ("iid geometric P(a=j)=2^-j", iid)]:
    emit(f"- **Heuristic/empirical:** {name}: 2000 exponents, "
         f"count(a=1)={seq.count(1)}, longest run of 1s={longest_run(seq,1)}, "
         f"mean a={sum(seq)/len(seq):.3f}.")
emit("  No excess structure vs iid at this scale; and per the journal the")
emit("  finite-horizon exponent law is exactly iid in density, so any")
emit("  Ramsey pattern found in typical orbits is already in the null model.")
emit("- Verdict: **break** (contiguous version false for every L;")
emit("  subsequence version true by pigeonhole but dynamically insufficient).")
emit("  Next step: none standalone.")
emit()

# ---------------------------------------------------------------- 27 matching
emit("## 27. Matching theory")
emit()
emit("Charitable formulation: bipartite double cover of G_k (left = source")
emit("residues, right = target residues); a perfect matching is a residue")
emit("permutation/cycle cover realisable edge-by-edge; Hall deficiency")
emit("would obstruct it. Support: Hall deficiency, or a matching forced")
emit("to be a genuine integer cycle/descent. Break: perfect matching")
emit("always exists, is sign-blind, and its cycles are 2-adic, not")
emit("positive-integer. Undecided: cost-weighted matching with lift sizes")
emit("(that is assignment/potential theory, not pure matching).")
emit()
def perfect_matching(k, sign=+1):
    verts, edges, avals = G(k, sign)
    n = len(verts)
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
    match_r = [-1] * n
    def aug(u, seen):
        for v in adj[u]:
            if seen[v]:
                continue
            seen[v] = True
            if match_r[v] < 0 or aug(match_r[v], seen):
                match_r[v] = u
                return True
        return False
    for u in range(n):
        assert aug(u, [False] * n), (k, u)
    match_l = [-1] * n
    for v, u in enumerate(match_r):
        match_l[u] = v
    assert sorted(match_l) == list(range(n))
    return verts, edges, avals, match_l

for k in range(2, 10):
    verts, edges, avals, _ = perfect_matching(k)
    n = len(verts)
    outdeg = Counter(a for a, _ in edges)
    # fractional perfect matching: weight 1/outdeg(r) on each edge r->s
    colsum = [Fraction(0)] * n
    for a, b in edges:
        colsum[b] += Fraction(1, outdeg[a])
    assert all(c == 1 for c in colsum), k
emit("- **Proved (modulo cited Birkhoff-von Neumann) + computed k <= 9:**")
emit("  weights w(r->s) = 1/outdeg(r) are doubly stochastic: row sums 1 by")
emit("  construction; column sum over predecessors of s is")
emit("  sum_{a=1}^{k-1} 2^{-a} + 1/N = 1 exactly (one predecessor of each")
emit("  exponent a<k, plus r*; journal predecessor formula). Hence a")
emit("  fractional, therefore integral, **perfect matching exists for all k**")
emit("  (explicit matchings computed and verified for k <= 9, both signs")
emit("  by the isomorphism). No Hall obstruction exists.")
verts, edges, avals, ml = perfect_matching(5)
seen = [False] * len(verts); cycles = []
for i in range(len(verts)):
    if not seen[i]:
        cyc, j = [], i
        while not seen[j]:
            seen[j] = True; cyc.append(j); j = ml[j]
        cycles.append(cyc)
emit("- **Computed:** one perfect matching at k=5 has permutation cycles")
for cyc in cycles:
    word = tuple(avals[i] for i in cyc)
    val = cycle_value(word, +1)[0]
    emit(f"    residues {[verts[i] for i in cyc]}, exponent word {word}, "
         f"2-adic cycle value x = {val}")
emit("  None is a positive integer cycle: a cycle cover of residues is a")
emit("  collection of closed walks, i.e. 2-adic cycles x=C/(2^A-3^m),")
emit("  exactly what G_k already knew. Different edges use incompatible")
emit("  lifts; no single orbit/descent is produced. Under negation the")
emit("  same matching exists for 3n-1, whose extra positive cycles are")
emit("  invisible here.")
for k in (3, 4, 5):
    verts, edges, avals = G(k)
    outdeg = Counter(a for a, _ in edges)
    assert min(outdeg.values()) == 2 and max(outdeg.values()) == len(verts)
emit("- **Proved:** decomposition of all edges into k perfect matchings")
emit("  (the regular-bipartite hope) is impossible for k > 2: left degrees")
emit("  range from 2 (a=1 vertices) to N (universal vertices), not k,")
emit("  although every right degree is k. Koenig edge-chromatic number of")
emit("  the double cover is N, forced by the universal vertices — trivial.")
emit("- Verdict: **break**. Next step: none for pure matching; weighted")
emit("  versions must specify lift-size costs and then face the journal's")
emit("  potential-function obstructions.")
emit()

# ---------------------------------------------------------------- 28 coloring
emit("## 28. Graph coloring")
emit()
emit("Charitable formulation: proper coloring of (underlying undirected)")
emit("G_k; color classes are residue sets with no realisable transition")
emit("inside them, so an orbit changes color every step. Support: bounded/")
emit("small chromatic number as k grows, or a coloring separating cycle")
emit("residues. Break: loops make G_k itself uncolorable; chi of the")
emit("loop-deleted graph grows (computed) and is sign-blind. Undecided:")
emit("asymptotic growth rate of chi (finite computation only).")
emit()
def max_clique(adj, n):
    best = []
    def expand(R, P):
        nonlocal best
        verts_c, colors = [], []
        p, c = P, 0
        while p:
            c += 1; q = p
            while q:
                v = (q & -q).bit_length() - 1
                verts_c.append(v); colors.append(c)
                p &= ~(1 << v); q &= ~(1 << v); q &= ~adj[v]
        for i in range(len(verts_c) - 1, -1, -1):
            if len(R) + colors[i] <= len(best):
                return
            v = verts_c[i]
            newP = P & adj[v]
            if newP:
                expand(R + [v], newP)
            elif len(R) + 1 > len(best):
                best = R + [v]
            P &= ~(1 << v)
    expand([], (1 << n) - 1)
    return best

def exact_chi(adj, n):
    order = sorted(range(n), key=lambda v: -bin(adj[v]).count("1"))
    color = [-1] * n; ub = 0
    for v in order:
        used = {color[u] for u in range(n) if adj[v] >> u & 1 and color[u] >= 0}
        c = 0
        while c in used:
            c += 1
        color[v] = c; ub = max(ub, c + 1)
    best = [ub]
    color = [-1] * n
    def rec(colored, used_colors):
        if used_colors >= best[0]:
            return
        if colored == n:
            best[0] = used_colors; return
        sel, selkey = -1, None
        for v in range(n):
            if color[v] < 0:
                sat = len({color[u] for u in range(n)
                           if adj[v] >> u & 1 and color[u] >= 0})
                key = (sat, bin(adj[v]).count("1"))
                if selkey is None or key > selkey:
                    selkey, sel = key, v
        v = sel
        forbidden = {color[u] for u in range(n)
                     if adj[v] >> u & 1 and color[u] >= 0}
        for c in range(min(used_colors + 1, best[0])):
            if c not in forbidden:
                color[v] = c
                rec(colored + 1, max(used_colors, c + 1))
                color[v] = -1
    rec(0, 0)
    return best[0]

rows = []
for k in range(2, 8):
    verts, edges, avals, und, loops, adj = underlying(k)
    n = len(verts)
    assert loops == k
    omega = len(max_clique(adj, n))
    comp = [(((1 << n) - 1) & ~adj[v] & ~(1 << v)) for v in range(n)]
    alpha = len(max_clique(comp, n))
    chi = exact_chi(adj, n) if k <= 6 else None
    rows.append((k, n, len(und), loops, omega, alpha, chi))
emit("- **Proved:** G_k has exactly k self-loops (journal; re-verified), so")
emit("  G_k as-is has **no proper coloring at all** — deleting loops deletes")
emit("  precisely the length-1 residue cycles. The actual functional graph")
emit("  likewise has the loop 1 -> 1 (and -1 -> -1).")
emit("- **Computed exactly** (DSATUR branch-and-bound for chi, Tomita")
emit("  branch-and-bound for omega/alpha; loop-deleted simple graph):")
emit()
emit("  | k | N | E | loops | omega | alpha | chi |")
emit("  |---|---|---|---|---|---|---|")
for k, n, e, loops, om, al, chi in rows:
    emit(f"  | {k} | {n} | {e} | {loops} | {om} | {al} | "
         f"{chi if chi is not None else 'not computed'} |")
emit()
assert [r[6] for r in rows[:5]] == [2, 4, 5, 6, 7]
emit("  chi = k+1 for k = 3..6 (observed pattern, **not proved**; chi > omega")
emit("  for k = 5, 6, so cliques do not explain it). alpha/N at k=7 is")
emit(f"  {rows[-1][5]}/{rows[-1][1]}: large independent sets exist, so a color")
emit("  class can have positive density — density/almost-all information,")
emit("  not an all-orbits restriction.")
# random graph control, heuristic
rng2 = random.Random(20261230)
n_r, m_r = 32, rows[4][2]
allpairs = [(i, j) for i in range(n_r) for j in range(i + 1, n_r)]
redges = rng2.sample(allpairs, m_r)
radj = [0] * n_r
for a, b in redges:
    radj[a] |= 1 << b; radj[b] |= 1 << a
best_greedy = n_r
for _ in range(200):
    order = list(range(n_r)); rng2.shuffle(order)
    color = [-1] * n_r
    for v in order:
        used = {color[u] for u in range(n_r) if radj[v] >> u & 1 and color[u] >= 0}
        c = 0
        while c in used:
            c += 1
        color[v] = c
    best_greedy = min(best_greedy, max(color) + 1)
emit(f"- **Heuristic control:** random graph G({n_r},{m_r}) (same N, E as k=6),")
emit(f"  best greedy coloring over 200 random orders uses {best_greedy} colors")
emit(f"  (upper bound only) vs exact chi = 7 for G_6: chi growth is not")
emit("  obviously special structure. And by the isomorphism chi(G_k^+) =")
emit("  chi(G_k^-) exactly, while positive cycles differ.")
emit("- Verdict: **break** as a Collatz lever (loops; growing, sign-blind")
emit("  chi). Next step: proving chi >= k+1 for all k would close the")
emit("  finite-coloring hope cleanly, but cannot distinguish the signs,")
emit("  so it is bookkeeping, not progress on the conjecture.")
emit()

# ---------------------------------------------------------------- 32 bifurcation
emit("## 32. Bifurcation theory")
emit()
emit("Charitable formulations: (i) integer family T_{a,c}(x) =")
emit("(a x + c)/2^{v2(a x + c)}, a, c odd; (ii) real-parameter cycle")
emit("equation for a fixed exponent word. Support: a continuous parameter")
emit("path inside integer maps with a bifurcation at/near (3,+1) separating")
emit("cycle existence. Break: parameter space inside the class is discrete;")
emit("the drift threshold is a = 4, unattainable; the real-parameter")
emit("'bifurcation' is a pole of a rational function, at fixed a = 3 there")
emit("is nothing to tune. Undecided: real extensions of Collatz (different")
emit("problem; would need a transfer theorem back to integers).")
emit()
def step_ac(x, a, c):
    v = a * x + c
    if v == 0:
        return None
    return v // (2 ** v2(v))
def sweep(a, c, lim=999, cap=10 ** 7, steps=300):
    outcomes, cycles = Counter(), Counter()
    for start in range(1, lim + 1, 2):
        x, seen = start, {}
        for i in range(steps):
            if x is None:
                outcomes["hits 0"] += 1; break
            if x in seen:
                path = list(seen)
                cycles[tuple(sorted(path[seen[x]:]))] += 1
                outcomes["cycle"] += 1; break
            if abs(x) > cap:
                outcomes["exceeds cap"] += 1; break
            seen[x] = i
            x = step_ac(x, a, c)
        else:
            outcomes["timeout"] += 1
    return outcomes, cycles
emit("- **Computed** (odd starts <= 999, cap 10^7, 300 steps; 'exceeds cap'")
emit("  is a finite classification, not proved escape):")
emit()
emit("  | a | c | outcomes | cycles found (with #starts) |")
emit("  |---|---|---|---|")
for a in (1, 3, 5, 7):
    for c in (+1, -1):
        o, cyc = sweep(a, c)
        cyc_s = "; ".join(f"{list(k)}:{v}" for k, v in
                          sorted(cyc.items(), key=lambda kv: -kv[1])[:4])
        emit(f"  | {a} | {c:+d} | {dict(o)} | {cyc_s} |")
emit()
emit("- **Proved:** inside the class, parameters are discrete: the")
emit("  primitive integer family has (a, c) in Z^2 (in the nondegenerate")
emit("  parity case a, c both odd, so v2(a x + c) >= 1 for odd x; mixed")
emit("  parity gives v2 = 0 and pure growth). Integer parameters admit")
emit("  no continuous path, hence no bifurcation diagram, inside the class.")
emit("- **Heuristic (iid/density model, journal):** E[log multiplier] =")
emit("  log a - E[exponent] log 2 = log(a/4), since E[exponent] = 2 under")
for a in (1, 3, 5, 7):
    emit(f"    a={a}: log(a/4) = {math.log(a/4):+.4f}")
emit("  The drift threshold a = 4 is not an odd integer: the family jumps")
emit("  from negative drift (a=3) to positive drift (a=5). This is an")
emit("  almost-all statement in any case; a single exceptional orbit at")
emit("  a=3 is untouched.")
# pole picture
def cycle_value_alpha(word, alpha):
    P, Q, D = Fraction(1), Fraction(0), 1
    for a in word:
        P *= alpha; Q = alpha * Q + D; D *= 2 ** a
    return Q / (D - P)
for word, name in [((1, 2), "-5 word (1,2)"), ((1, 1, 1, 2, 1, 1, 4), "-17 word")]:
    pole = 2 ** (sum(word) / len(word))
    emit(f"- **Computed:** {name}: cycle value x(alpha) = C(alpha)/(2^A-alpha^m)")
    emit(f"  has a pole at alpha = 2^(A/m) = {pole:.6f}; "
         f"x(2.9) = {float(cycle_value_alpha(word, Fraction(29,10))):.3f}, "
         f"x(3) = {cycle_value_alpha(word, Fraction(3))}, "
         f"x(3.1) = {float(cycle_value_alpha(word, Fraction(31,10))):.3f}.")
emit("  Sign of the cycle value flips across the pole — that is the entire")
emit("  'bifurcation': a rational-function pole in a parameter that is")
emit("  fixed at alpha = 3 in the problem, and integrality of x(alpha)")
emit("  holds only at isolated alpha. For c = -1 all values negate:")
emit("  the c-sign 'bifurcation' is the discrete negation conjugacy.")
emit("- Verdict: **break** inside the integer class. Next step: none unless")
emit("  a real extension plus a transfer theorem is specified.")
emit()

# ---------------------------------------------------------------- 38 alg topology
emit("## 38. Algebraic topology")
emit()
emit("Charitable formulations: homology of G_k as a 1-complex; homology of")
emit("its flag (clique) complex; homology/dynamical invariants of")
emit("(odd Z_2, T) and of the survival set S (journal: closed, perfect,")
emit("nowhere dense). Support: a homology class obstructing a cycle or")
emit("distinguishing signs. Break: flag complex is a cone (contractible),")
emit("graph homology is a count already known, and negation conjugacy")
emit("makes every topological-dynamical invariant sign-blind.")
emit("Undecided: homology with archimedean/arithmetic coefficients — that")
emit("is no longer pure algebraic topology and must be specified.")
emit()
rows = []
for k in range(2, 9):
    verts, edges, avals, und, loops, adj = underlying(k)
    n = len(verts)
    rows.append((k, n, len(und), len(und) - n + 1, len(edges) - n + 1))
emit("- **Computed + cited** (connected graph: beta_0 = 1, beta_1 = E-N+1,")
emit("  beta_{>1} = 0; directed circulation space dim = E_dir - N + 1):")
emit()
emit("  | k | N | E_undirected | beta_1 (graph) | circulation dim |")
emit("  |---|---|---|---|---|")
for r in rows:
    emit(f"  | {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]} |")
emit()
emit("  beta_1 is a function of (N, E) — counts in the journal since G_k")
emit("  was defined. It counts independent undirected cycles in a graph")
emit("  whose directed closed walks are exactly exponent words (journal):")
emit("  no new obstruction.")
# flag complex: universal vertex => cone; verify Betti mod prime k<=6
def rank_mod_mat(mat, ncols, p=1000003):
    mat = [row[:] for row in mat]; r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(mat)) if mat[i][c] % p), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], -1, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] % p:
                f = mat[i][c]
                mat[i] = [(x - f * y) % p for x, y in zip(mat[i], mat[r])]
        r += 1
        if r == len(mat):
            break
    return r
for k in range(2, 7):
    verts, edges, avals, und, loops, adj = underlying(k)
    n = len(verts)
    # two universal vertices
    assert sum(1 for v in range(n) if bin(adj[v]).count("1") == n - 1) >= 2
    adjset = [{u for u in range(n) if adj[v] >> u & 1} for v in range(n)]
    cliques = [[] for _ in range(n + 1)]
    def rec(clique, cands):
        cliques[len(clique)].append(tuple(clique))
        for v in list(cands):
            if clique and v <= clique[-1]:
                continue
            rec(clique + [v], [u for u in cands if u > v and u in adjset[v]])
    rec([], list(range(n)))
    ranks = {}
    for d in range(1, n):
        src, tgt = cliques[d + 1], cliques[d]
        if not src:
            ranks[d] = 0; continue
        tidx = {s: i for i, s in enumerate(tgt)}
        mat = [[0] * len(src) for _ in range(len(tgt))]
        for j, s in enumerate(src):
            for t in range(len(s)):
                mat[tidx[s[:t] + s[t + 1:]]][j] = (-1) ** t
        ranks[d] = rank_mod_mat(mat, len(src))
    betti = [len(cliques[d + 1]) - ranks.get(d, 0) - ranks.get(d + 1, 0)
             for d in range(n) if cliques[d + 1]]
    assert betti == [1] + [0] * (len(betti) - 1), (k, betti)
    emit(f"- **Computed:** k={k}: clique counts by size "
         f"{[len(c) for c in cliques[1:] if c]}, flag-complex Betti "
         f"(mod 1000003) {betti}.")
emit("- **Proved:** G_k has at least two universal vertices (r* and the")
emit("  a=k-1 vertex, whose successor coset is everything; more for small k;")
emit("  journal, re-verified k <= 6 above). The flag complex of a graph")
emit("  with a universal vertex is a cone over the flag complex of the")
emit("  rest, hence contractible: Betti (1,0,0,...) for every k. Filling")
emit("  in cliques kills exactly the beta_1 above — the answer depends on")
emit("  an arbitrary choice of complex, and both choices are sign-blind.")
emit("- **Proved/cited:** negation is a conjugacy (odd Z_2, T_+) ~= (odd Z_2,")
emit("  T_-) (master control), so homology of any construction functorial")
emit("  in the topological dynamical system (mapping torus, suspension,")
emit("  shift space) is identical for both signs, while positive cycles")
emit("  differ. The survival set S subset Z_2 (journal: closed/perfect/")
emit("  nowhere dense) is totally disconnected, so its singular homology")
emit("  is H_0 = free abelian on its points, H_{>0} = 0 (standard); the")
emit("  space alone, without the archimedean embedding of Z_{>0}, carries")
emit("  no cycle obstruction, and negation maps S_+ to S_-.")
emit("- Verdict: **break**. Next step: none for pure algebraic topology;")
emit("  an arithmetic-coefficient variant must say what archimedean data")
emit("  it adds and why that is not Diophantine approximation restated.")
emit()

# ---------------------------------------------------------------- 40 symplectic
emit("## 40. Symplectic geometry")
emit()
emit("Charitable formulations: (i) T itself as a symplectomorphism;")
emit("(ii) area-preserving skew-product embedding; (iii) Haar-measure")
emit("preservation as the p-adic analogue of Liouville. Support: a")
emit("symplectic invariant (no attracting cycle, Poincare recurrence,")
emit("capacity) applying to the actual integer dynamics and forbidding")
emit("escape/extra cycles. Break: T is 1-dimensional p-adic (no symplectic")
emit("form), the embedding exists for every map (tautology), and recurrence")
emit("is almost-everywhere, not all. Undecided: a specified symplectic")
emit("manifold containing Z_{>0} with a transfer theorem (none known here).")
emit()
emit("- **Proved:** a symplectic manifold is even-dimensional with a")
emit("  nondegenerate closed 2-form; odd Z_2 is 0-dimensional and totally")
emit("  disconnected — there is no tangent space and no 2-form for T to")
emit("  preserve. On the piecewise-affine real extension, a hypothetical")
emit("  positive cycle has slope 3^m/2^A < 1 (since x = C/(2^A-3^m) > 0")
emit("  and C > 0 force 2^A > 3^m): attracting in x. A symplectomorphism")
emit("  has no attracting periodic point (eigenvalues multiply to 1).")
emit("  Known cycles, slope = 3^m/2^A, fibre multiplier = inverse:")
emit()
emit("  | map | cycle | word | slope 3^m/2^A | fibre 2^A/3^m |")
emit("  |---|---|---|---|---|")
for name, cyc, word in [("3n+1", "1", (2,)), ("3n+1", "-1", (1,)),
                        ("3n+1", "-5,-7", (1, 2)),
                        ("3n+1", "-17...", (1, 1, 1, 2, 1, 1, 4)),
                        ("3n-1", "1", (1,)), ("3n-1", "5,7", (1, 2)),
                        ("3n-1", "17...", (1, 1, 1, 2, 1, 1, 4))]:
    slope = Fraction(3 ** len(word), 2 ** sum(word))
    emit(f"  | {name} | {cyc} | {word} | {slope} | {1/slope} |")
emit()
emit("- **Proved (formal computation):** the skew product")
emit("  F(x,y) = (f(x), y/f'(x)) preserves dx ^ dy for *every* C^1 map f")
emit("  (Jacobian diag(f', 1/f'), determinant 1); branchwise for Collatz")
emit("  f_a(x) = (3x+1)/2^a, slope 3/2^a. So an area-preserving embedding")
emit("  always exists and imposes **no constraint whatsoever** on f: the")
emit("  fibre coordinate is bookkeeping for the slope product 2^A/3^m,")
emit("  i.e. for the descent ratio already in the journal. Attracting")
emit("  x-cycles become saddles; nothing is forbidden.")
for k in range(2, 10):
    verts, edges, avals = G(k)
    n = len(verts)
    outdeg = Counter(a for a, _ in edges)
    colsum = [Fraction(0)] * n
    for a, b in edges:
        colsum[b] += Fraction(1, outdeg[a])
    assert all(c == 1 for c in colsum)
emit("- **Computed/proved:** the genuine measure statement is Haar")
emit("  preservation on odd Z_2 (column sums of P_k are exactly 1,")
emit("  k <= 9 verified; journal: unique absolutely continuous invariant")
emit("  measure). That is ergodic theory, not symplectic geometry:")
emit("  negation preserves Haar measure and conjugates the signs, and")
emit("  Poincare recurrence for a measure-preserving map (cited standard)")
emit("  is an almost-everywhere statement — a single exceptional positive")
emit("  integer orbit, the whole difficulty, is exactly what it cannot see.")
emit("- Verdict: **break**. Next step: none without a specified symplectic")
emit("  structure plus transfer theorem; the measure-preserving content is")
emit("  already in the journal's ergodic track.")
emit()
emit("## Summary")
emit()
emit("| # | direction | tested | proved | failed | verdict | next step |")
emit("|---|---|---|---|---|---|---|")
emit("| 23 | matroids | graphic / support / threshold / cycle-matrix | support & cycle-matrix = free, threshold = uniform | any restriction beyond sum/order-free data | break | formulate archimedean ground set or drop |")
emit("| 25 | structural Ramsey | contiguous descent block; subsequence homogeneity | 1^L realised both signs, no L forces descent block | subsequence data loses order/integrality | break | none standalone |")
emit("| 27 | matching | bipartite double cover of G_k | perfect matching all k (fractional + Birkhoff); no k-regular decomposition | matching cycles are 2-adic, sign-blind | break | weighted version = potential theory |")
emit("| 28 | graph coloring | chi/omega/alpha of G_k, k<=7 | k loops => G_k uncolorable | chi=k+1 computed k=3..6, sign-blind | break | prove chi>=k+1 as bookkeeping only |")
emit("| 32 | bifurcation | (a,c) sweep; real-alpha cycle equation | parameters discrete in class; pole at 2^(A/m) | no continuous path; drift threshold a=4 unattainable | break | real extension + transfer theorem, or drop |")
emit("| 38 | algebraic topology | graph/flag homology; (Z_2,T); survival set | flag complex is a cone, contractible; negation conjugacy | homology = counts or trivial, sign-blind | break | arithmetic coefficients must be specified |")
emit("| 40 | symplectic | T as symplectomorphism; skew embedding; Haar | embedding tautological for any f; Haar preserved | no 2-form on Z_2; recurrence is a.e. only | break | specified structure + transfer, or drop |")
emit()
emit("Common failure mode, proved once in the master control and then")
emit("instantiated seven ways: every candidate either erases order,")
emit("positivity, or integrality — the three things the conjecture is")
emit("about — or collapses to a count/sum already in the journal. Nothing")
emit("here distinguishes a hypothetical positive cycle / escaping orbit")
emit("from the known negative cycles and typical (almost-all) behaviour.")
emit("ALL CHECKS PASSED")

OUT.write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"wrote {OUT} ({len(lines)} lines)")
print("ALL CHECKS PASSED")
