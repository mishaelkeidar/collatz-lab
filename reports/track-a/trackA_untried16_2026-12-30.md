# Track A — untried directions 7, 8, 12, 14, 15, 17 (30 Dec 2026 morning)

Quota given as 59% (<80% guard). No proof, no novelty claim.
Script: `experiments/track-a/trackA_untried16_2026-12-30.py` (exact Fraction/sympy; one numeric
exp/log check labelled). `proof_notes.md` / triage not edited.

## Common setup and where the sign actually lives

`s=+1`: `T(x)=(3x+1)/2^{v2(3x+1)}`; control `s=-1`: `(3x-1)/2^{v2(3x-1)}`, `x` odd.
For a word `a=(a_1,…,a_m)`, `A=Σa_i`, branch composition

```
w_{a,s}(x) = (3^m x + sC)/2^A,   C = Σ_{j=0}^{m-1} 3^{m-1-j} 2^{a_1+…+a_j} > 0
fixed point x* = sC/Δ,  Δ = 2^A − 3^m,  multiplier λ = 3^m/2^A.
```

Verified from journal + recomputed: every word is realised for **both** signs
in exactly one odd residue class mod `2^{A+1}` (script: 340 words, `m≤4`,
`a_i≤4`, both signs); `s=-1` has positive cycles `1`, `5→7→5`,
`17→25→37→55→41→61→91→17`; `s=+1` has the mirrored negative cycles.
**Decision rule used throughout:** a formulation *supports* the direction only
if some invariant of it differs between `s=+1` (no known nontrivial positive
cycle) and `s=-1` (positive cycles exist), or between a genuine cycle word
and a non-cycle word, in a way not already equivalent to `sign(Δ)`, `Δ|C`,
or exponent-consistency. It *breaks* (as a standalone route) if the invariant
is provably identical on a genuine-cycle control and a non-cycle/`s=+1` case.
Anything only about densities/typical orbits is "almost-all", not "all".

---

## 7. Integral equations

**Most charitable formulation.** (i) Perron–Frobenius/Fredholm equation
`f = Pf` (or resolvent `(I−zP)^{-1}`) for an invariant density of the
exponent/transfer kernel; (ii) renewal (Volterra) equation for the
stopping-time tail from the exponent kernel; (iii) strongest version: exact
branch transfer operator on `R`/`Z_2`, sign included in branch locations.

**Criteria.** Support: spectrum/resolvent of the kernel differs by sign, or
uniqueness in the solution space excludes an extra cycle atom. Break:
identical kernel/spectrum for both signs, and/or cycle atoms live outside
the space where uniqueness could hold.

**Test + proof.**
- Exponent kernel: rows are the iid law `P(next=j)=2^{-j}` (journal: cylinder
  measure `2^{-A}`, both signs). Finite section `N=8` + tail state: exact
  rank 1, eigenvalues `{1, 0×8}`, row sums 1 (computed). In general a rank-1
  stochastic kernel has spectrum `{1,0,…}` — the journal's resolution
  artifact, now also for the integral-equation form. Renewal kernel is the
  same object, hence sign-blind: it applies verbatim to `3n−1`.
- Exact-branch version escapes sign-blindness but not **atom-blindness**:
  a cycle is an invariant *singular* measure `δ_cycle`, not an `L^1`
  density. Fredholm alternative on `L^1` decides only the absolutely
  continuous part. Enlarging to measures, `μ=P*μ` has the explicit solutions
  `δ_1, δ_{5,7}, δ_{17,…}` for `s=-1` and `δ_{-1}, δ_{-5,-7}, δ_{-17,…}`
  (plus `δ_1`) for `s=+1` (computed above), so uniqueness fails on both
  sides and non-uniqueness distinguishes nothing.

**Verdict:** closed as a standalone route to "no positive cycle / no escape".
**Next step:** only the already-known weighted-transfer/pressure version for
tail/dimension (almost-all), which is direction 1/34/35, not new.

## 8. Complex analysis

**Most charitable formulation.** (i) Holomorphic branch dynamics
`w_{a,s}` on `C`, stability/argument principle/Rouché locating fixed points;
(ii) Artin–Mazur zeta / generating functions of periodic points;
(iii) singularity analysis of tail generating functions.

**Criteria.** Support: attracting/argument-principle data separates genuine
positive cycles from non-cycles, or zeta poles differ by sign. Break:
explicit attracting non-cycles and repelling genuine cycles; identical zeta.

**Test + proof.**
- `w_{a,s}` is affine with real coefficients, `λ=3^m/2^A>0` real; unique
  fixed point `x*=sC/Δ ∈ Q` (Δ≠0 by unique factorisation). Complex dynamics
  therefore sees exactly `λ<1 ⟺ A/m>log_2 3 ⟺ Δ>0` — the known sign
  inequality, nothing about `Δ|C`. Enumeration `m≤6, a_i≤4` (computed,
  exact): for `s=+1`, 5326 attracting words have positive **non-integer**
  `x*` (e.g. `a=(3,)`: `x*=1/5`; `a=(1,3)`: `x*=5/7`) vs 6 consistent
  integer cases (repetitions of trivial); mirrored counts for `s=-1`.
  Genuine `s=-1` cycle word `(1,2)` is **repelling** (`λ=9/8`, `x*=5`).
  So attracting ⇏ cycle and cycle ⇏ attracting: stability is the wrong
  predicate, in both directions.
- Truncated zeta (words `a_i≤K`, periodic points in `Z_2`, where `Δ` odd is
  invertible): exactly `K^m` distinct fixed points for each sign
  (computed `K=2,3`, `m≤4`; in general distinct because the exponent word is
  recoverable from the point). Hence `ζ_K(z)=exp(Σ(Kz)^m/m)=1/(1−Kz)`,
  pole `z=1/K`, **identical for both signs** (proved by word count).
  Untruncated, infinitely many words per period ⇒ zeta not even defined.
- Tail generating-function singularities encode the iid/density tail
  (almost-all), sign-blind by §7.

**Verdict:** closed standalone; the only live complex-analytic use is
singularity analysis for tail peaks (direction 1's missing Fourier bound),
an almost-all statement. **Next step:** none within 8 itself.

## 12. Free groups

**Most charitable formulation.** Group generated by branch maps
`f_a(x)=(3x+s)/2^a` (or inverse branches) in `Aff(Q)`; ping-pong freeness,
word metric, relations ⟺ cycles.

**Criteria.** Support: group free on ≥2 generators with a relation/fixed-point
correspondence separating signs. Break: explicit nontrivial relation, or
cycle word ≠ identity.

**Test + proof.**
- `Aff_1(Q)` is metabelian: multiplier homomorphism to `Q*` with abelian
  translation kernel; every subgroup is solvable, a free group on ≥2
  generators is not. Explicitly (computed, exact, both signs):
  `[f_1,f_2]=(1, s/4)`, `[f_1,f_3]=(1, 3s/8)` are translations, and
  `[[f_1,f_2],[f_1,f_3]] = id` — a nontrivial word equal to identity.
  Ping-pong freeness is **false**, not merely unproved.
- A cycle is a fixed point, not a relation: `s=-1` word `(1,2)` gives
  `w=(9/8, −5/8) ≠ id` yet `w(5)=5` (computed). Conversely `w_a=id` would
  need `λ=1` and `C=0`, impossible for every word/sign.
- The *semigroup* is free (distinct words give distinct maps: `λ` fixes
  `(m,A)`, `C` recovers the word — journal), which is exactly "no forbidden
  pattern" and works **against** excluding cycles/escape.

**Verdict:** closed; freeness is false for the group and harmful for the
semigroup. **Next step:** none.

## 14. Lie algebras

**Most charitable formulation.** Embed branches in the Lie group
`Aff(R)=R⋊R_{>0}`, use `aff(1)` structure (brackets, Killing form, Casimir,
adjoint spectrum), or a flow/vector field whose time-1 map is a branch, or
continuous symmetries of the dynamics.

**Criteria.** Support: a Lie-algebraic invariant differs by sign or detects
integrality/parity. Break: algebra and invariants identical for both signs;
integer-preserving flows trivial.

**Test + proof.**
- Basis `e_1=[[1,0],[0,0]]` (dilation), `e_2=[[0,1],[0,0]]` (translation):
  `[e_1,e_2]=e_2`; Killing matrix `[[1,0],[0,0]]`, det `0` (computed) —
  solvable, not semisimple, no Casimir lever. Structure constants do not
  contain `s` at all.
- Every branch has a log: `log[[λ,b],[0,1]] = [[log λ, b·logλ/(λ−1)],[0,0]]`
  (`λ>0`; numeric exp∘log check in script). So `exp` is onto the `λ>0`
  component for both signs; `s` enters only through `b=sC/2^A`, i.e. through
  the fixed point `x*` — repackaging `x*=sC/Δ`, not a new invariant.
  The interpolating flow `exp(t·log w)` sends integers to non-integers for
  `0<t<1`, where `v2` and parity are undefined.
- Continuous symmetry obstruction (proved): if `Φ_t:Z→Z` is continuous in
  `t` with `Φ_0=id`, then `t↦Φ_t(n)` is continuous integer-valued, hence
  constant: any Lie-group action preserving the integer dynamics is
  infinitesimally trivial. A flow on `R`/`Z_2` not preserving `Z` cannot by
  itself decide an integer cycle.

**Verdict:** closed standalone. **Next step:** none; Lyapunov exponent
`E log λ` is the known drift (almost-all).

## 15. Galois theory

**Most charitable formulation.** Splitting field / Galois group of the cycle
equation, of periodic-point polynomials, or arboreal Galois action on the
inverse tree; cyclotomic action on residue classes mod `2^k`.

**Criteria.** Support: genuine cycles have different field degree/Galois
group from non-cycles or from the other sign. Break: everything rational,
group trivial, on both sides.

**Test + proof.**
- Cycle equation `x·Δ = sC` is **linear over Q**; `x*=sC/Δ∈Q`, minimal
  polynomial degree 1, Galois group trivial — for every word and sign
  (proved; computed `m≤5, a_i≤3`: 363 words/sign, consistent-integer and
  non-integer cases all degree 1, counts mirrored exactly: 14 vs 349).
  Adjoining `√λ` gives degree ≤2 both signs. The actual obstruction,
  `Δ|C` plus exponent-consistency, is divisibility in `Z`, invisible to
  field degree: `x*=5` (`s=-1`, cycle) and `x*=1/5` (`a=(3,)`, `s=+1`,
  non-cycle) are equally rational.
- Inverse tree: preimages `(2^a y−s)/3` are rational when integral; the
  arboreal splitting field of exact branches is `Q`. Cyclotomic
  `(Z/2^k)^×` action permutes residue classes = the residue formulation
  already in the journal (reformulation).
- A Galois theory of a *surrogate* polynomial (Collatz is not one polynomial:
  branch choice depends on `v2`) would first need a transfer theorem to
  integer dynamics; that transfer is the whole problem, not a lemma.

**Verdict:** closed for exact branches; surrogate version undecided but
blocked on transfer, with no concrete candidate. **Next step:** none unless
a surrogate + transfer statement is proposed explicitly.

## 17. Differential Galois theory

**Most charitable formulation.** ODE whose time-1 map is a branch/word map
(flow embedding), Picard–Vessiot group as obstruction; or differential
equation for a generating function of orbits/tail.

**Criteria.** Support: PV group differs between a genuine positive cycle
and the `s=+1` control, or obstructs a cycle. Break: gauge-equivalent ODEs
with opposite verdicts.

**Test + proof.** Take the single word `a=(1,2)`, `λ=9/8` both signs.
ODE `y' = log(9/8)·(y−x*)`, solution `y(t)=x*+(y_0−x*)(9/8)^t`, time-1 map
exactly `w_{a,s}` (verified symbolically in script). Gauge shift `z=y−x*`
gives `z'=log(9/8)z` for **both** signs: same PV group `G_m` (standard
cited fact for exponential extensions). Yet `s=-1`: `x*=5`, genuine positive
cycle `5→7→5`; `s=+1`: `x*=−5`, negative cycle. Differential Galois sees
`λ` only; the sign/integrality sits in `x*`, which gauge equivalence
removes by design. Additionally the embedding is non-canonical
(`log λ + 2πik` branches give different ODEs, same time-1 map), and
`log(9/8)∉Q`, so there is no canonical rational-coefficient ODE to start
from. Generating-function ODEs from the exponent kernel are sign-blind (§7).

**Verdict:** closed standalone. **Next step:** none.

---

## Summary table

| # | Tested (exact) | Proved | Failed / obstruction | Verdict | Next |
|---|---|---|---|---|---|
| 7 | rank/eigenvalues of kernel; cylinder counts; cycle atoms | sign-blind kernel; atom-blindness of `L^1` Fredholm | uniqueness fails in measures, both signs | closed standalone | weighted transfer = known almost-all |
| 8 | 5460 words/sign stability census; zeta counts `K=2,3` | `ζ_K=1/(1−Kz)` both signs; stability ⟺ `sign Δ` | attracting non-cycles (5326), repelling genuine cycle | closed standalone | tail singularity analysis only |
| 12 | commutators exact, both signs | `Aff(Q)` metabelian; `[[f1,f2],[f1,f3]]=id`; cycle word ≠ id | freeness false; semigroup free = no forbidden word | closed | none |
| 14 | bracket, Killing det 0, log/exp | algebra `s`-independent; integer-preserving flow trivial | `s` only in fixed point = repackaging | closed | none |
| 15 | 363 words/sign, all degree 1 | cycle eq linear over Q, Gal trivial; inverse tree rational | `Δ|C` invisible to field degree | closed (exact); surrogate blocked on transfer | only with explicit surrogate+transfer |
| 17 | symbolic ODE/time-1 map, word `(1,2)` | gauge equivalence both signs, PV `G_m` (cited) | same PV group, opposite cycle verdicts | closed | none |

Common pattern (proved, not opinion): each direction, in its most charitable
exact form, sees only one of {exponent-word law, multiplier `λ`, ambient
affine structure} — all sign-blind or equivalent to `sign(Δ)` — while the
cycle question lives in `Δ|C` + exponent-consistency + positivity of `x*`,
and escape lives in a single exceptional orbit invisible to density/atom
methods. None distinguishes `3n+1` from `3n−1` or almost-all from all.
