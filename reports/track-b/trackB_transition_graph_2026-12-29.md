# Track B — transition graph on odd residues mod 2^k (29 Dec 2026)

Exploratory session, adversarial mechanism. No proof of Collatz and
no novelty claim: the objects are standard (support of the transfer
operator `P_k` from the journal; 2-adic periodic points), but the
exact structural statements below are proved here and checked exactly
by `experiments/track-b/trackB_transition_graph_2026-12-29.py` (all checks passed).

## 0. The definition matters (first breaking test)

`T(x) = (3x+1)/2^{v2(3x+1)}` is **not well defined on residues
mod 2^k**: lifts of one residue have different images mod 2^k.
Exactly: for `r != r*` (see below), `T(r + 2^k) - T(r) = 3*2^{k-a}`
with `a = v2(3r+1) >= 1`, never `0 mod 2^k`. For `r = r*` the two
lifts agree iff `k` is even. So `T(r) != T(r+2^k) (mod 2^k)` for
**all** odd residues if `k` is odd, and all but `r*` if `k` is even
(checked exactly, k <= 18; proved by the displayed formula).

Two graphs must not be confused:

- **Existential / support graph `G_k`** (the subject here):
  vertices = odd residues mod `2^k`, `N = 2^{k-1}` of them, `k >= 2`;
  edge `r -> s` iff some odd `x = r (mod 2^k)` has
  `T(x) = s (mod 2^k)`. This is the support of `P_k`.
- **Representative graph**: `r -> T(r) mod 2^k` for
  `r in {1,3,...,2^k-1}`. Deterministic, but an artefact of the
  choice of representatives. Its cycles are spurious (Section 6).

Notation: `r*` = unique odd residue with `3r* = -1 (mod 2^k)`.
For `r != r*`, `a(r) := v2(3r+1) < k` (it is lift-invariant);
bookkeeping convention `a(r*) := k`. Adjacency matrix `A`.

## 1. Edges, degrees (proved)

**Successor cosets.** If `r != r*` and `a = a(r)`, then
`Succ(r)` is exactly the coset of odd residues
`= (3r+1)/2^a (mod 2^{k-a})`, of size `2^a`.
`Succ(r*)` is all `N` odd residues.
Equivalently, for `r != r*`: `r -> s` iff
`3r + 1 = 2^a s (mod 2^k)` with `a = a(r)`.

*Proof.* Lift `x = r + 2^k t`: `v2(3x+1) = a` and
`T(x) = (3r+1)/2^a + 3*2^{k-a} t`; as `t` varies this runs over the
coset. For `r*`, given any odd `s`, choose odd `y = s (mod 2^k)`
with `2^k y = 1 (mod 3)` (CRT); then `x = (2^k y - 1)/3` is an odd
lift of `r*` with `v2(3x+1) = k` and `T(x) = y = s (mod 2^k)`. ∎

**Out-degree** is irregular: `2^a` with multiplicity `2^{k-a-1}`
for `1 <= a <= k-1`, plus `r*` with out-degree `N`. Exactly **two
universal vertices**: `r*` and the unique `a = k-1` vertex.
Edges total `kN`; average out-degree `k`.

**In-degree is exactly `k` at every vertex** (breaking test: the
guess "irregular like out-degree" fails). Predecessors of `s` are
exactly one of each exponent `a = 1,...,k-1`,
`r_a = (2^a s - 1)/3 mod 2^k`, plus `r*`.

*Proof.* `r != r*` with `a(r) = a` precedes `s` iff
`3r + 1 = 2^a s (mod 2^k)`, i.e. `r = r_a` uniquely; and this `r_a`
indeed has `v2(3r_a+1) = a` since `3r_a+1 = 2^a(s + multiple of
2^{k-a})` with odd bracket. Plus `r*`, which precedes everything. ∎

Corollaries: column sums of `A` are all `k` (`1^T A = k 1^T`);
exactly `k` self-loops (Section 4); distinct rows `N-1` (the two
universal rows coincide, all others distinct); distinct columns
`N/2` (column of `s` = column of `s + 2^{k-1}`, since predecessors
depend only on `s mod 2^{k-1}`); ordered mutual-edge pairs `= k^2`
(Section 4 with `m = 2`), so reciprocity is tiny against `kN` edges.

## 2. SCC, condensation, diameter (proved)

**`G_k` is one SCC; the condensation DAG is a single node.**
Period is 1 (a universal vertex has a self-loop). **Diameter is
exactly `k-1`.**

Key step: `A^{k-1}` has **constant rows** (entry depends only on the
start `r`, not the target `s`) and all entries are positive. Hence
every pair is joined by a walk of length exactly `k-1`.

*Proof via filtration.* Let `F_j` = functions on odd residues whose
sum over each residue class mod `2^j` is zero (`1 <= j <= k`;
`F_1` = mean-zero, `F_k = {0}`). Claim `A F_j <= F_{j+1}` for
`j < k`: for a class `c mod 2^{j+1}`,
`sum_{r = c} (Af)(r) = sum_s f(s) n_c(s)` where `n_c(s)` counts
predecessors of `s` in class `c`. By the predecessor formula,
`r_a mod 2^{j+1}` depends only on `s mod 2^{j+1-a}` (constant if
`a > j`), and `a >= 1`, so `n_c(s)` depends only on `s mod 2^j`;
grouping `s` by class mod `2^j`, each `f`-sum vanishes.
Iterating, `A^{k-1}` kills `F_1`. Writing `f = mean(f) + (f-mean)`,
`A^{k-1} f = mean(f) * A^{k-1} 1`, i.e.
`A^{k-1} = (A^{k-1} 1) 1^T / N`, row-constant; entries positive
since row sums (total walks) are positive. ∎

Diameter `>= k-1`: from `r = 2^k - 1` (the `-1` residue), vertices
reachable in `t <= k-2` steps all lie in the class
`-1 mod 2^{k-t}` (induction: such vertices have `a = 1` and their
successor cosets lie in `-1 mod 2^{k-t-1}`), so `1` is not reached
in `< k-1` steps; distance `(2^k-1) -> 1` is exactly `k-1`.
Breaking tests: "several SCCs / nontrivial condensation" — false;
"diameter exponential in k" — false, it is `k-1`; "self-loop at
every vertex" — false, exactly `k` of `N`.

Exact computation: 1 SCC for `k <= 12` (N up to 2048, 24576 edges);
diameter `k-1` by BFS for `k <= 10`.

**Consequence.** No function strictly decreases along all edges of
`G_k` (there is a closed walk of length `k-1` through every vertex),
and SCC condensation gives no Lyapunov/DAG progress whatsoever.
Any potential must use lift size or bits beyond `k` — consistent
with the journal's potential-function obstruction.

## 3. Spectrum, ranks, Jordan form (proved)

- `A^k = k A^{k-1}` (from row-constancy of `A^{k-1}` and column
  sums `k`). So eigenvalues lie in `{0, k}`.
- Algebraic multiplicity of `k` is 1: if `Af = kf` then
  `k^{k-1} f = A^{k-1} f = mean(f) A^{k-1} 1`; mean zero forces
  `f = 0`, else `f` is proportional to `A^{k-1} 1` (positive
  Perron vector; left Perron vector is `1`). The annihilating
  polynomial `lambda^{k-1}(lambda-k)` has a simple root at `k`, so
  algebraic = geometric = 1.
- **Characteristic polynomial `lambda^{N-1} (lambda - k)`**;
  spectrum `{k, 0, ..., 0}` — same resolution-artefact shape as
  `P_k`'s `{1, 0, ..., 0}` (indeed `A = D P_k`, `D` = out-degree
  diagonal). Perron value `k` = average degree, not max out-degree
  `N` (breaking test).
- **Minimal polynomial exactly `lambda^{k-1} (lambda - k)`**
  (`k >= 2`): `A^{k-2}(A - kI) != 0` since its
  `((2^k-1), 1)` entry is `(A^{k-1})_{-1,1} - k (A^{k-2})_{-1,1}
  = 1 - 0` (row-constant value at `-1` is total walks `2^{k-1}`
  divided by `N`, i.e. 1; and `(A^{k-2})_{-1,1} = 0` by Section 2).
  So the nilpotent part has Jordan blocks of size up to `k-1`,
  growing with resolution — there is no spectral gap in any
  infinite-dimensional limit, exactly as for `P_k`. Also
  `A^2 = kA` is **false** for `k >= 4` (breaking test: `A^2` has
  zero entries); spectrum alone hides the Jordan structure.
- **Ranks:** `rank(A^m) = 2^{k-1-m}` for `1 <= m <= k-1`
  (in particular `rank A = N/2`, nullity `N/2`).
  *Proof.* Transpose filtration: let `G_j` = functions depending
  only on the residue mod `2^j` (`dim = 2^{j-1}`). Claim
  `A^T G_j = G_{j-1}` for `2 <= j <= k`. Inclusion: 
  `(A^T f)(s) = sum over predecessors f(r)`; `r_a mod 2^j` depends
  only on `s mod 2^{j-a}` or is constant, so the sum depends only
  on `s mod 2^{j-1}`. Surjectivity: given `h in G_{j-1}`, set
  `f(r) = h((3r+1)/2 mod 2^{j-1})` for `r = 3 (mod 4)`, `f = 0`
  for `r = 1 (mod 4)`; the unique `a=1` predecessor of `s` is
  `= 3 (mod 4)` and all others are `= 1 (mod 4)`, so
  `A^T f = h`. Iterating, `image((A^T)^m) = G_{k-m}`. ∎
- **Jordan blocks for 0:** number of size `>= m` is
  `dim ker A^m - dim ker A^{m-1}`: `2^{k-2}` for `m = 1`,
  `2^{k-1-m}` for `2 <= m <= k-1`. E.g. `k = 5`: sizes
  `1,1,1,1,2,2,3,4` (plus the eigenvalue-5 block).
- Non-normality is extreme: operator norm `>= sqrt(N)` (apply `A`
  to the all-ones vector; value at `r*` is `N`), against spectral
  radius `k`.

*Computationally checked only (floating point, k <= 8):* eigenvalues
numerically `{k} + near-zero` (second largest `|eig|` up to
`7.0e-3` at `k=8`, Jordan ill-conditioning — not evidence, the
proof above is the evidence). Singular-value squares match the
multiset `{3N-2} u {(2^t-2) with multiplicity 2^{k-1-t},
t = 2..k-1} u {0}^{N/2}` to `2.3e-13` at `k = 8`. This pattern is
**observed, not proved** here (a Haar-filtration proof is the
obvious next step if wanted; it would not change any conclusion).

## 4. Closed walks = exponent sequences (proved)

**Closed walks of length `m` in `G_k` biject with exponent
sequences `(a_0,...,a_{m-1}) in {1,...,k}^m`. Hence
`trace(A^m) = k^m` for all `m >= 1`, and exactly `k` self-loops.**

*Proof.* A closed walk assigns `a_i = a(r_i)` (with `a(r*) = k`);
edge congruence `3r_i + 1 = 2^{a_i} r_{i+1} (mod 2^k)` holds in
both cases (for `r*` both sides are `0 mod 2^k`). Conversely,
given `(a_i)`, the system `2^{a_i} r_{i+1} - 3 r_i = 1 (mod 2^k)`
has a unique solution: the homogeneous system gives
`(2^A - 3^m) r_i = 0 (mod 2^k)` with `2^A - 3^m` odd, so
`r_i = 0`; injective on a finite module, hence bijective. The
solution has all `r_i` odd (mod 2), and is a closed walk with the
prescribed exponents: if `a_i < k`, the congruence with `r_{i+1}`
odd forces `v2(3r_i+1) = a_i` and the edge; if `a_i = k` it forces
`r_i = r*`. ∎

Exact-period closed walks up to rotation: `(1/m) sum_{d|m} mu(d)
k^{m/d}` (aperiodic necklaces in the exponent alphabet). These are
**not** simple cycles: vertices can repeat, e.g. mod 8 the closed
walk `1 -> 3 -> 1 -> 1` (exponents `3,1,3`). Breaking test:
"closed-walk count counts cycles" — false twice over (repeats, and
Section 5).

Self-loops classified: exponent `a` gives rational fixed point
`x = 1/(2^a - 3)`: `a=1: x=-1`; `a=2: x=1` (the only positive
integer); `a>=3: x=1/5, 1/13, ...` (positive rationals, 2-adic
integers, not integers).

## 5. The exact gap: residue graph vs integer map

What a residue cycle **does** imply:

- *Finite paths are realisable.* Any finite path in `G_k` is
  followed, residue by residue and exponent by exponent (with
  exponent exactly `k` at `r*` steps), by a genuine positive-integer
  orbit segment. Construction: choose the final value `Y_m` in its
  residue class mod `2^k` and in the unique class mod `3^m` making
  all backward divisions `Y_i = (2^{a_i} Y_{i+1} - 1)/3` integral
  (CRT); edge congruences then force `Y_i = r_i (mod 2^k)`.
  Checked exactly on 30 random paths (`k=6`, length 12). So finite
  paths are not spurious — but the realising start is a large lift,
  not the representative.
- *Periodic residue walks are 2-adic cycles.* An exponent sequence
  of period `m` gives a unique 2-adic periodic point
  `x = C/(2^A - 3^m)` (`C` the affine constant from the journal),
  whose residues mod `2^k` are the closed walk, for every `k`
  (with exponents capped at `k` in the `G_k` bookkeeping).
- *Integer cycles project down.* A true integer cycle gives a
  closed walk in every `G_k`, same `m`, same exponents.

What it does **not** imply:

- *Not an integer cycle.* Repetition forever is the obstruction:
  the self-loop at `7 mod 8` is followed `t` times by
  `x = 2^{t+3}-1` and then exits to `3 mod 8`; the eternal follower
  is `x = -1`. In general `x = C/(2^A - 3^m)` is a positive integer
  iff `2^A > 3^m` **and** `2^A - 3^m | C` — divisibility/size data
  that `G_k` provably forgets (it sees only `x mod 2^k`, and
  `2^A - 3^m` is a 2-adic unit, always invertible mod `2^k`).
  Negative cycles project too: `-5 <-> -7` is the residue cycle
  `3 -> 1 -> 3 mod 8`. Of the `k^m` closed walks of length `m`,
  at most a handful can come from positive integer cycles; the rest
  are negative/rational/2-adic.
- *Not boundedness, not descent, not basin separation.* One SCC
  with diameter `k-1` means every residue reaches every other in
  `<= k-1` existential steps — including residues of a hypothetical
  nontrivial cycle or divergent orbit, which would sit in the same
  SCC as `1`. `G_k` cannot distinguish them at any finite `k`;
  the inverse limit is `T` on odd 2-adics, where periodic points
  are dense in the exponent-sequence sense and Haar measure is
  invariant (journal, track C explore). Positive integers are dense
  in odd `Z_2`, so no finite-`k` graph invariant isolates them.
- *Spectral data counts 2-adic cycles, not integer ones:*
  `trace(A^m) = k^m` is a count of exponent sequences. The
  spectrum `{k,0,...,0}` with Jordan blocks up to size `k-1` is
  the same resolution artefact as `P_k`'s `{1,0,...,0}`.

In one line: `G_k` is an exact finite shadow of the 2-adic map;
everything it proves is about exponent sequences and congruences,
and the Collatz content (positivity + integrality of
`C/(2^A-3^m)`, i.e. size) is exactly what the shadow erases.

## 6. Representative graph: spurious cycles (exact computation)

Functional graph `r -> T(r) mod 2^k`, `k = 2..18`. SCCs are its
cycles with in-trees; condensation is a DAG of trees feeding cycles.

- Only cycle `{1}` for `k <= 9` — **and this breaks**: 
  `k=10`: extra cycle of length 26,
  `(47,71,107,161,121,91,137,103,155,233,175,263,395,593,445,167,
  251,377,283,425,319,479,719,55,83,125)`, basin 187 of 512
  (basin of 1: 325). The fold is at `719 -> T=1079 = 55 mod 1024`;
  the integer orbit of 47 does not cycle.
  `k=11`: extra cycle length 25, basin 363 of 1024.
  `k=12`: extra cycles lengths 7 and 6, basins 14 and 11 of 2048
  (folds `3563 -> 5345 = 1249 mod 4096`, `3311 -> 4967 = 871`).
- Only `{1}` again for `k = 13..18` (exact computation; **no
  pattern claim** — the `k<=9` run already broke once, so
  `13..18` is evidence of nothing beyond itself).

Breaking tests: "representative cycles = integer cycles" — false
at `k=10`; "no spurious cycles up to 9, so none ever" — false;
"spurious cycles persist/grow with k" — false at `k=13..18`.

## 7. Summary table (exact)

| k | N | edges kN | indeg | self-loops | SCCs | diam | rank A | trace A^m |
|---|----|----------|-------|-----------|------|------|--------|-----------|
| 2 | 2 | 4 | 2 | 2 | 1 | 1 | 1 | 2^m |
| 3 | 4 | 12 | 3 | 3 | 1 | 2 | 2 | 3^m |
| 4 | 8 | 32 | 4 | 4 | 1 | 3 | 4 | 4^m |
| 5 | 16 | 80 | 5 | 5 | 1 | 4 | 8 | 5^m |
| 8 | 128 | 1024 | 8 | 8 | 1 | 7 | 64 | 8^m |
| 12 | 2048 | 24576 | 12 | 12 | 1 | (11 proved) | 1024 | 12^m |

## 8. Labels and next step

- **Proved here:** successor cosets; degree structure (indeg `= k`,
  out-dist, two universal vertices); one SCC, period 1, diameter
  `k-1`; `A^{k-1}` row-constant, `A^k = kA^{k-1}`; spectrum,
  characteristic/minimal polynomial, ranks of `A^m`, Jordan block
  sizes; closed-walk/exponent bijection, `trace(A^m) = k^m`;
  finite-path realisability; lift-dependence pattern.
- **Computationally checked exactly:** all of the above for
  `k <= 8`–`12` as itemised; representative-graph cycles/basins
  `k <= 18`; rank mod prime `k <= 8`.
- **Observed, not proved:** singular-value multiset formula
  (floating point, `k <= 8`).
- **Failed/broke:** nontrivial SCC condensation; indegree
  irregularity; `A^2 = kA`; Perron = max degree; self-loop
  everywhere; residue cycle => integer cycle; representative
  cycles => integer cycles; absence of spurious cycles beyond
  `k=9`; persistence of spurious cycles beyond `k=12`.
- **Next step:** this direction is now closed as a proof lever —
  the graph is provably one SCC with `k^m` closed walks, so it
  cannot separate basins or rule out cycles/divergence. Remaining
  optional items are cosmetic/formal: prove the singular-value
  multiset via Haar filtration, or formalise predecessor formula +
  indegree + row-constancy in Lean. Real leverage would need
  size/integrality input (`C/(2^A-3^m)` divisibility), which is
  the cycle-equation track, not the residue graph.
