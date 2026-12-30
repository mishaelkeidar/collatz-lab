# Track B — untried directions 23, 25, 27, 28, 32, 38, 40 (30 Dec 2026)

Quota at session start 59% (< 80% guard, per task). No proof of
Collatz, no novelty claim. Each direction: charitable formulation,
support / break / undecided criteria stated first, exact result,
adversarial control (3n-1 and almost-all vs all). Tiers: **proved**
(here, on paper), **computed** (exact, finite range stated),
**cited** (standard theorem used as hypothesis), **heuristic**
(empirical / iid model). Script: `experiments/track-b/trackB_untried16_2026-12-30.py`
(assertions throughout; this file is its output).

## Master control (proved): sign-blindness of the residue/dynamical shadow

Negation conjugates the two signs on odd integers and on odd Z_2:
T_+(-x) = -T_-(x) with the same exponent v2(3x-1) (checked exactly
for odd |x| < 1000; the identity is one line of algebra). Hence
r -> -r mod 2^k is an isomorphism G_k^+ ~= G_k^- (checked k <= 8),
every exponent word is realisable in both signs (cylinder, journal;
re-verified below), and any invariant of the abstract graph G_k, of
the exponent shift, or of the topological dynamical system
(odd Z_2, T) is identical for 3n+1 and 3n-1 — while their positive
cycles differ: 3n-1 has 1, (5,7), (17,25,37,55,41,61,91); these are
exactly the negatives of the 3n+1 cycles -1, (-5,-7), -17... (journal).
Positivity/integrality is archimedean data that these shadows erase.
Each test below therefore has to beat this control, not just exist.

## 23. Matroids

Charitable formulations: (i) graphic matroid of G_k; (ii) family of
realisable exponent-support sets; (iii) descent-threshold family;
(iv) linear matroid of the cycle-equation matrix.
Support: a matroid invariant restricting exponent words beyond their
sum, or separating 3n+1 positive cycles from 3n-1. Break: the natural
candidates collapse to free/uniform/graphic and are sign-blind.
Undecided: a matroid whose ground set encodes lift size/positivity
(none formulated; that would likely be potential/Diophantine data).

- **Proved/computed:** every exponent word in {1,2,3}^5 is
  realisable in both signs (cylinder representative constructed and
  verified, 486 words), so the support family
  {i : a_i >= 2} is all 32 subsets of [5]: the **free matroid**
  U_{m,m}. No dependence, no restriction. In general this is the
  journal's 'no forbidden exponent word', restated.
- **Computed:** descent-threshold family on [10] with a_i in {1,2},
  independent iff sum a_i <= 15 iff |S| <= 5: matroid axioms
  verified over all 638 independent sets — it is the
  **uniform matroid** U_{5,10}. It sees only |S| (i.e. the sum
  A), never positions/order, and is identical for 3n-1. (The reverse
  threshold sum > m log2(3) is upward-closed, empty set excluded:
  not a matroid at all.)
- **Computed + cited** (graphic matroid is standard): underlying
  simple graph of G_k is connected; loops (never independent) deleted.

  | k | N | E_undirected | loops | graphic rank N-1 | nullity E-N+1 |
  |---|---|---|---|---|---|
  | 2 | 2 | 1 | 2 | 1 | 0 |
  | 3 | 4 | 6 | 3 | 3 | 3 |
  | 4 | 8 | 22 | 4 | 7 | 15 |
  | 5 | 16 | 65 | 5 | 15 | 50 |
  | 6 | 32 | 171 | 6 | 31 | 140 |
  | 7 | 64 | 420 | 7 | 63 | 357 |

  Bases are spanning trees of a sign-blind graph (master control):
  rank/nullity are functions of counts already in the journal.
- **Proved/computed:** cycle matrix (2^{a_i} x_{i+1} - 3 x_i) has
  |det| = |2^A - 3^m| != 0 always (unique factorisation; verified
  exactly on sample words incl. (1,1,2,2) and the -17 word), so its
  columns are independent over Q for every word: again the **free
  matroid**. Rank drops mod p iff p | 2^A - 3^m (e.g. word (1,1,2,2):
  det = 17, rank 3 mod 17, rank 4 mod 5) — that is exactly the
  known Diophantine divisibility Delta | C, repackaged, sign-blind
  (Delta depends only on A, m).
- Verdict: **break** for all four charitable candidates. Next step:
  none as a standalone direction; a matroid encoding archimedean
  size would first have to be formulated and shown not to be the
  potential/Diophantine machinery in disguise.

## 25. Structural Ramsey theory

Charitable formulation: some finite length L forces, in every long
orbit segment, a structured sub-block (contiguous, mean exponent
> log2 3, length >= 2) giving descent; or a Ramsey-homogeneous
subsequence carrying a dynamical conclusion.
Support: such an L, or an order-independent conclusion from a
homogeneous subsequence. Break: arbitrarily long realisable words
with no descent block, and permutations with identical subsequence/
multiset data but different cycle integrality. Undecided: Ramsey
structure that preserves adjacency/order — that is word combinatorics,
where the journal already has 'no forbidden word'.

- **Proved/computed:** word 1^50 is realised in both signs
  (x = 2^51-1 for 3n+1, x = 2^51+1 for 3n-1; first 50 exponents
  verified all 1; same for every L by the cylinder). Every contiguous
  sub-block has mean exponent 1 < log2 3: **no finite L forces a
  descent block**. This is a single exceptional orbit segment, so
  almost-all/iid statements cannot repair it.
- **Computed:** alternating word (1,2)^25 also realised in both
  signs: longest homogeneous contiguous run is 1, mean 1.5 < log2 3.
  Contiguous Ramsey forcing fails in both directions.
- **Computed:** subsequence/multiset data cannot carry the conclusion.
  Permutations of (1,1,2,2) (same m, A, multiset, same homogeneous
  subsequences) have cycle values x = C/(2^A-3^m):
    (1, 1, 2, 2): x = -73/17
    (1, 2, 1, 2): x = -5
    (1, 2, 2, 1): x = -101/17
    (2, 1, 1, 2): x = -103/17
    (2, 1, 2, 1): x = -7
    (2, 2, 1, 1): x = -143/17
  Two rotations give the integer cycle -5/-7; the other orders give
  denominator 17, non-integer. Order (which Ramsey extraction
  discards) is exactly what C and integrality depend on. For 3n-1
  all values negate (5, 7 vs 101/17 etc.).
- **Heuristic/empirical:** 3n+1 orbit, 4096-bit start: 2000 exponents, count(a=1)=981, longest run of 1s=10, mean a=2.051.
- **Heuristic/empirical:** 3n-1 orbit, same start: 2000 exponents, count(a=1)=984, longest run of 1s=11, mean a=2.027.
- **Heuristic/empirical:** iid geometric P(a=j)=2^-j: 2000 exponents, count(a=1)=998, longest run of 1s=9, mean a=2.011.
  No excess structure vs iid at this scale; and per the journal the
  finite-horizon exponent law is exactly iid in density, so any
  Ramsey pattern found in typical orbits is already in the null model.
- Verdict: **break** (contiguous version false for every L;
  subsequence version true by pigeonhole but dynamically insufficient).
  Next step: none standalone.

## 27. Matching theory

Charitable formulation: bipartite double cover of G_k (left = source
residues, right = target residues); a perfect matching is a residue
permutation/cycle cover realisable edge-by-edge; Hall deficiency
would obstruct it. Support: Hall deficiency, or a matching forced
to be a genuine integer cycle/descent. Break: perfect matching
always exists, is sign-blind, and its cycles are 2-adic, not
positive-integer. Undecided: cost-weighted matching with lift sizes
(that is assignment/potential theory, not pure matching).

- **Proved (modulo cited Birkhoff-von Neumann) + computed k <= 9:**
  weights w(r->s) = 1/outdeg(r) are doubly stochastic: row sums 1 by
  construction; column sum over predecessors of s is
  sum_{a=1}^{k-1} 2^{-a} + 1/N = 1 exactly (one predecessor of each
  exponent a<k, plus r*; journal predecessor formula). Hence a
  fractional, therefore integral, **perfect matching exists for all k**
  (explicit matchings computed and verified for k <= 9, both signs
  by the isomorphism). No Hall obstruction exists.
- **Computed:** one perfect matching at k=5 has permutation cycles
    residues [1, 25, 11, 17, 13, 5, 3, 21], exponent word (2, 2, 1, 2, 3, 4, 1, 5), 2-adic cycle value x = 21235/208403
    residues [7, 27, 9], exponent word (1, 1, 2), 2-adic cycle value x = -19/11
    residues [15, 23, 19, 29, 31], exponent word (1, 1, 1, 3, 1), 2-adic cycle value x = -259/115
  None is a positive integer cycle: a cycle cover of residues is a
  collection of closed walks, i.e. 2-adic cycles x=C/(2^A-3^m),
  exactly what G_k already knew. Different edges use incompatible
  lifts; no single orbit/descent is produced. Under negation the
  same matching exists for 3n-1, whose extra positive cycles are
  invisible here.
- **Proved:** decomposition of all edges into k perfect matchings
  (the regular-bipartite hope) is impossible for k > 2: left degrees
  range from 2 (a=1 vertices) to N (universal vertices), not k,
  although every right degree is k. Koenig edge-chromatic number of
  the double cover is N, forced by the universal vertices — trivial.
- Verdict: **break**. Next step: none for pure matching; weighted
  versions must specify lift-size costs and then face the journal's
  potential-function obstructions.

## 28. Graph coloring

Charitable formulation: proper coloring of (underlying undirected)
G_k; color classes are residue sets with no realisable transition
inside them, so an orbit changes color every step. Support: bounded/
small chromatic number as k grows, or a coloring separating cycle
residues. Break: loops make G_k itself uncolorable; chi of the
loop-deleted graph grows (computed) and is sign-blind. Undecided:
asymptotic growth rate of chi (finite computation only).

- **Proved:** G_k has exactly k self-loops (journal; re-verified), so
  G_k as-is has **no proper coloring at all** — deleting loops deletes
  precisely the length-1 residue cycles. The actual functional graph
  likewise has the loop 1 -> 1 (and -1 -> -1).
- **Computed exactly** (DSATUR branch-and-bound for chi, Tomita
  branch-and-bound for omega/alpha; loop-deleted simple graph):

  | k | N | E | loops | omega | alpha | chi |
  |---|---|---|---|---|---|---|
  | 2 | 2 | 1 | 2 | 2 | 1 | 2 |
  | 3 | 4 | 6 | 3 | 4 | 1 | 4 |
  | 4 | 8 | 22 | 4 | 5 | 3 | 5 |
  | 5 | 16 | 65 | 5 | 5 | 5 | 6 |
  | 6 | 32 | 171 | 6 | 6 | 12 | 7 |
  | 7 | 64 | 420 | 7 | 6 | 24 | not computed |

  chi = k+1 for k = 3..6 (observed pattern, **not proved**; chi > omega
  for k = 5, 6, so cliques do not explain it). alpha/N at k=7 is
  24/64: large independent sets exist, so a color
  class can have positive density — density/almost-all information,
  not an all-orbits restriction.
- **Heuristic control:** random graph G(32,171) (same N, E as k=6),
  best greedy coloring over 200 random orders uses 6 colors
  (upper bound only) vs exact chi = 7 for G_6: chi growth is not
  obviously special structure. And by the isomorphism chi(G_k^+) =
  chi(G_k^-) exactly, while positive cycles differ.
- Verdict: **break** as a Collatz lever (loops; growing, sign-blind
  chi). Next step: proving chi >= k+1 for all k would close the
  finite-coloring hope cleanly, but cannot distinguish the signs,
  so it is bookkeeping, not progress on the conjecture.

## 32. Bifurcation theory

Charitable formulations: (i) integer family T_{a,c}(x) =
(a x + c)/2^{v2(a x + c)}, a, c odd; (ii) real-parameter cycle
equation for a fixed exponent word. Support: a continuous parameter
path inside integer maps with a bifurcation at/near (3,+1) separating
cycle existence. Break: parameter space inside the class is discrete;
the drift threshold is a = 4, unattainable; the real-parameter
'bifurcation' is a pole of a rational function, at fixed a = 3 there
is nothing to tune. Undecided: real extensions of Collatz (different
problem; would need a transfer theorem back to integers).

- **Computed** (odd starts <= 999, cap 10^7, 300 steps; 'exceeds cap'
  is a finite classification, not proved escape):

  | a | c | outcomes | cycles found (with #starts) |
  |---|---|---|---|
  | 1 | +1 | {'cycle': 500} | [1]:500 |
  | 1 | -1 | {'hits 0': 500} |  |
  | 3 | +1 | {'cycle': 500} | [1]:500 |
  | 3 | -1 | {'cycle': 500} | [17, 25, 37, 41, 55, 61, 91]:180; [1]:165; [5, 7]:155 |
  | 5 | +1 | {'cycle': 56, 'exceeds cap': 444} | [1, 3]:25; [13, 33, 83]:24; [17, 27, 43]:7 |
  | 5 | -1 | {'cycle': 60, 'exceeds cap': 440} | [1]:60 |
  | 7 | +1 | {'cycle': 8, 'exceeds cap': 492} | [1]:8 |
  | 7 | -1 | {'exceeds cap': 500} |  |

- **Proved:** inside the class, parameters are discrete: the
  primitive integer family has (a, c) in Z^2 (in the nondegenerate
  parity case a, c both odd, so v2(a x + c) >= 1 for odd x; mixed
  parity gives v2 = 0 and pure growth). Integer parameters admit
  no continuous path, hence no bifurcation diagram, inside the class.
- **Heuristic (iid/density model, journal):** E[log multiplier] =
  log a - E[exponent] log 2 = log(a/4), since E[exponent] = 2 under
    a=1: log(a/4) = -1.3863
    a=3: log(a/4) = -0.2877
    a=5: log(a/4) = +0.2231
    a=7: log(a/4) = +0.5596
  The drift threshold a = 4 is not an odd integer: the family jumps
  from negative drift (a=3) to positive drift (a=5). This is an
  almost-all statement in any case; a single exceptional orbit at
  a=3 is untouched.
- **Computed:** -5 word (1,2): cycle value x(alpha) = C(alpha)/(2^A-alpha^m)
  has a pole at alpha = 2^(A/m) = 2.828427; x(2.9) = -11.951, x(3) = -5, x(3.1) = -3.168.
- **Computed:** -17 word: cycle value x(alpha) = C(alpha)/(2^A-alpha^m)
  has a pole at alpha = 2^(A/m) = 2.971989; x(2.9) = 6.395, x(3) = -17, x(3.1) = -3.842.
  Sign of the cycle value flips across the pole — that is the entire
  'bifurcation': a rational-function pole in a parameter that is
  fixed at alpha = 3 in the problem, and integrality of x(alpha)
  holds only at isolated alpha. For c = -1 all values negate:
  the c-sign 'bifurcation' is the discrete negation conjugacy.
- Verdict: **break** inside the integer class. Next step: none unless
  a real extension plus a transfer theorem is specified.

## 38. Algebraic topology

Charitable formulations: homology of G_k as a 1-complex; homology of
its flag (clique) complex; homology/dynamical invariants of
(odd Z_2, T) and of the survival set S (journal: closed, perfect,
nowhere dense). Support: a homology class obstructing a cycle or
distinguishing signs. Break: flag complex is a cone (contractible),
graph homology is a count already known, and negation conjugacy
makes every topological-dynamical invariant sign-blind.
Undecided: homology with archimedean/arithmetic coefficients — that
is no longer pure algebraic topology and must be specified.

- **Computed + cited** (connected graph: beta_0 = 1, beta_1 = E-N+1,
  beta_{>1} = 0; directed circulation space dim = E_dir - N + 1):

  | k | N | E_undirected | beta_1 (graph) | circulation dim |
  |---|---|---|---|---|
  | 2 | 2 | 1 | 0 | 3 |
  | 3 | 4 | 6 | 3 | 9 |
  | 4 | 8 | 22 | 15 | 25 |
  | 5 | 16 | 65 | 50 | 65 |
  | 6 | 32 | 171 | 140 | 161 |
  | 7 | 64 | 420 | 357 | 385 |
  | 8 | 128 | 988 | 861 | 897 |

  beta_1 is a function of (N, E) — counts in the journal since G_k
  was defined. It counts independent undirected cycles in a graph
  whose directed closed walks are exactly exponent words (journal):
  no new obstruction.
- **Computed:** k=2: clique counts by size [2, 1], flag-complex Betti (mod 1000003) [1, 0].
- **Computed:** k=3: clique counts by size [4, 6, 4, 1], flag-complex Betti (mod 1000003) [1, 0, 0, 0].
- **Computed:** k=4: clique counts by size [8, 22, 28, 17, 4], flag-complex Betti (mod 1000003) [1, 0, 0, 0, 0].
- **Computed:** k=5: clique counts by size [16, 65, 106, 76, 20], flag-complex Betti (mod 1000003) [1, 0, 0, 0, 0].
- **Computed:** k=6: clique counts by size [32, 171, 321, 262, 91, 10], flag-complex Betti (mod 1000003) [1, 0, 0, 0, 0, 0].
- **Proved:** G_k has at least two universal vertices (r* and the
  a=k-1 vertex, whose successor coset is everything; more for small k;
  journal, re-verified k <= 6 above). The flag complex of a graph
  with a universal vertex is a cone over the flag complex of the
  rest, hence contractible: Betti (1,0,0,...) for every k. Filling
  in cliques kills exactly the beta_1 above — the answer depends on
  an arbitrary choice of complex, and both choices are sign-blind.
- **Proved/cited:** negation is a conjugacy (odd Z_2, T_+) ~= (odd Z_2,
  T_-) (master control), so homology of any construction functorial
  in the topological dynamical system (mapping torus, suspension,
  shift space) is identical for both signs, while positive cycles
  differ. The survival set S subset Z_2 (journal: closed/perfect/
  nowhere dense) is totally disconnected, so its singular homology
  is H_0 = free abelian on its points, H_{>0} = 0 (standard); the
  space alone, without the archimedean embedding of Z_{>0}, carries
  no cycle obstruction, and negation maps S_+ to S_-.
- Verdict: **break**. Next step: none for pure algebraic topology;
  an arithmetic-coefficient variant must say what archimedean data
  it adds and why that is not Diophantine approximation restated.

## 40. Symplectic geometry

Charitable formulations: (i) T itself as a symplectomorphism;
(ii) area-preserving skew-product embedding; (iii) Haar-measure
preservation as the p-adic analogue of Liouville. Support: a
symplectic invariant (no attracting cycle, Poincare recurrence,
capacity) applying to the actual integer dynamics and forbidding
escape/extra cycles. Break: T is 1-dimensional p-adic (no symplectic
form), the embedding exists for every map (tautology), and recurrence
is almost-everywhere, not all. Undecided: a specified symplectic
manifold containing Z_{>0} with a transfer theorem (none known here).

- **Proved:** a symplectic manifold is even-dimensional with a
  nondegenerate closed 2-form; odd Z_2 is 0-dimensional and totally
  disconnected — there is no tangent space and no 2-form for T to
  preserve. On the piecewise-affine real extension, a hypothetical
  positive cycle has slope 3^m/2^A < 1 (since x = C/(2^A-3^m) > 0
  and C > 0 force 2^A > 3^m): attracting in x. A symplectomorphism
  has no attracting periodic point (eigenvalues multiply to 1).
  Known cycles, slope = 3^m/2^A, fibre multiplier = inverse:

  | map | cycle | word | slope 3^m/2^A | fibre 2^A/3^m |
  |---|---|---|---|---|
  | 3n+1 | 1 | (2,) | 3/4 | 4/3 |
  | 3n+1 | -1 | (1,) | 3/2 | 2/3 |
  | 3n+1 | -5,-7 | (1, 2) | 9/8 | 8/9 |
  | 3n+1 | -17... | (1, 1, 1, 2, 1, 1, 4) | 2187/2048 | 2048/2187 |
  | 3n-1 | 1 | (1,) | 3/2 | 2/3 |
  | 3n-1 | 5,7 | (1, 2) | 9/8 | 8/9 |
  | 3n-1 | 17... | (1, 1, 1, 2, 1, 1, 4) | 2187/2048 | 2048/2187 |

- **Proved (formal computation):** the skew product
  F(x,y) = (f(x), y/f'(x)) preserves dx ^ dy for *every* C^1 map f
  (Jacobian diag(f', 1/f'), determinant 1); branchwise for Collatz
  f_a(x) = (3x+1)/2^a, slope 3/2^a. So an area-preserving embedding
  always exists and imposes **no constraint whatsoever** on f: the
  fibre coordinate is bookkeeping for the slope product 2^A/3^m,
  i.e. for the descent ratio already in the journal. Attracting
  x-cycles become saddles; nothing is forbidden.
- **Computed/proved:** the genuine measure statement is Haar
  preservation on odd Z_2 (column sums of P_k are exactly 1,
  k <= 9 verified; journal: unique absolutely continuous invariant
  measure). That is ergodic theory, not symplectic geometry:
  negation preserves Haar measure and conjugates the signs, and
  Poincare recurrence for a measure-preserving map (cited standard)
  is an almost-everywhere statement — a single exceptional positive
  integer orbit, the whole difficulty, is exactly what it cannot see.
- Verdict: **break**. Next step: none without a specified symplectic
  structure plus transfer theorem; the measure-preserving content is
  already in the journal's ergodic track.

## Summary

| # | direction | tested | proved | failed | verdict | next step |
|---|---|---|---|---|---|---|
| 23 | matroids | graphic / support / threshold / cycle-matrix | support & cycle-matrix = free, threshold = uniform | any restriction beyond sum/order-free data | break | formulate archimedean ground set or drop |
| 25 | structural Ramsey | contiguous descent block; subsequence homogeneity | 1^L realised both signs, no L forces descent block | subsequence data loses order/integrality | break | none standalone |
| 27 | matching | bipartite double cover of G_k | perfect matching all k (fractional + Birkhoff); no k-regular decomposition | matching cycles are 2-adic, sign-blind | break | weighted version = potential theory |
| 28 | graph coloring | chi/omega/alpha of G_k, k<=7 | k loops => G_k uncolorable | chi=k+1 computed k=3..6, sign-blind | break | prove chi>=k+1 as bookkeeping only |
| 32 | bifurcation | (a,c) sweep; real-alpha cycle equation | parameters discrete in class; pole at 2^(A/m) | no continuous path; drift threshold a=4 unattainable | break | real extension + transfer theorem, or drop |
| 38 | algebraic topology | graph/flag homology; (Z_2,T); survival set | flag complex is a cone, contractible; negation conjugacy | homology = counts or trivial, sign-blind | break | arithmetic coefficients must be specified |
| 40 | symplectic | T as symplectomorphism; skew embedding; Haar | embedding tautological for any f; Haar preserved | no 2-form on Z_2; recurrence is a.e. only | break | specified structure + transfer, or drop |

Common failure mode, proved once in the master control and then
instantiated seven ways: every candidate either erases order,
positivity, or integrality — the three things the conjecture is
about — or collapses to a count/sum already in the journal. Nothing
here distinguishes a hypothetical positive cycle / escaping orbit
from the known negative cycles and typical (almost-all) behaviour.
ALL CHECKS PASSED
