# Track A — cyclic matrix system and rotation (29 Dec 2026)

Question (מישאל's proposal): write a hypothetical positive odd cycle of
the accelerated map as a cyclic linear/matrix system, study its
determinant and cyclic rotations of the exponent vector, and look for a
global constraint or infinite descent. His caveat stands: this is an
algebraic reformulation. Conclusion below: rotation adds **no** new
constraint in the logical sense (Theorem 2), and determinant/spectrum/
Smith form see only `(m, A)`. One useful consequence is isolated and
formalized: all coordinates share one reduced denominator (Theorem 3).

Indices mod `m ≥ 1`, exponents `a_i ≥ 1`, `A = Σa_i`,
`Δ := 2^A − 3^m`. System: `−3x_i + 2^{a_i}x_{i+1} = 1`, i.e.
`M_a x = 1` with `M_a = −3I + DP`, `D = diag(2^{a_i})`,
`(Px)_i = x_{i+1}`.

## Theorem 1 (proved on paper): determinant, spectrum, exact solution

- `det M_a = (−1)^{m−1}Δ ≠ 0`; characteristic polynomial
  `det(tI − M_a) = (t+3)^m − 2^A`.
  Proof: permutation expansion. For `m ≥ 2` a permutation `π` with
  `π(i) ∈ {i, i+1}` for all `i` is the identity (if some `π(i)=i`,
  propagate backwards) or the full cyclic shift (sign `(−1)^{m−1}`).
  `m = 1` is direct: `M = [2^{a_0} − 3]`. `Δ ≠ 0` by parity
  (`A ≥ 1`) — indeed for any `A ≥ 0`, `m ≥ 1`.
- Eigenvalues over ℂ: `−3 + 2^{A/m}ζ`, `ζ^m = 1`, all distinct.
  Hence determinant, spectrum, and (minpoly of `DP` has degree `m`,
  since `(DP)^k e_0`, `k < m`, have distinct supports) rational
  canonical form depend **only on `(m, A)`**, not on the order of `a`.
- Inverse entries (composition of the affine steps, or verify
  multiplication):
  `(M_a^{−1})_{r,r+t} = 3^{m−1−t} 2^{a_r+…+a_{r+t−1}} / Δ`,
  `0 ≤ t < m`. So the unique rational solution, which exists for
  **every** exponent vector with no compatibility condition, is
  `x_r = C_r/Δ`,
  `C_r = Σ_{j=0}^{m−1} 3^{m−1−j} 2^{a_r+…+a_{r+j−1}} > 0`.
- Adjugate entries are `±3^{m−1−t}2^{prefix}`; their gcd is 1
  (entries `3^{m−1}` and a power of 2 both occur). By determinant
  divisors, Smith form is `diag(1,…,1,|Δ|)`, cokernel `ℤ/|Δ|`,
  again depending only on `(m,A)`. All order-dependence lives in
  `C_r mod Δ`, i.e. the adjugate relative to the RHS `1`.

## Theorem 2 (proved; core formalized in Lean): rotation is relabelling

Let `(Ra)_i = a_{i+1}`, `(Sv)_i = v_{i+1}`. Then
`S M_a = M_{Ra} S`, i.e. `M_{Ra} = S M_a S^{−1}` with `S` a permutation
matrix (unimodular), and `S1 = 1`. Therefore:

- `sol(Ra) = S sol(a)`: rotated solutions are exactly the original
  cycle elements cyclically permuted; `C(Ra)_i = C_{i+1}`.
- `m, A, Δ, det`, spectrum, Smith form are rotation-invariant.
- The feasible set `{(a,x) : M_a x = 1, a_i ≥ 1, x positive integral}`
  is invariant under the diagonal rotation `(a,x) ↦ (Ra,Sx)`, because
  positivity/integrality/oddness/exact-exponent `a_i = v_2(3x_i+1)` are
  properties of the cyclic sequence of triples `(x_i,a_i,x_{i+1})`,
  which rotation permutes. Quotient by rotation = cycles up to
  starting point.
- Hence imposing the rotated system adds **zero equations**: any
  constraint derived using all rotations (sum/product/min over `r`)
  was already a consequence of the original `m` equations. Such
  aggregates can be useful lemmas (Theorem 3, product formula, min
  bound) but are not new hypotheses. Normalizations like `x_0 = min`
  choose a representative; they do not restrict cycles.
- No descent from rotation: `R^m = id`, so no potential `Φ` can
  strictly decrease under `R` on the feasible set (iterate `m` times).
  A descent must use an operation leaving the rotation orbit
  (changing `(m,A)`, merging steps into a generalized block system
  `2^A x' = 3^k x + c`, …); the matrix/rotation structure supplies
  none.

## Theorem 3 (proved; formalized in Lean): one denominator for all coordinates

Recurrence `2^{a_r} C_{r+1} = 3C_r + Δ` (peel first/last term of
`C_r`, or compose steps). Since `gcd(Δ,6) = 1` for `A,m ≥ 1`,
`gcd(C_r, Δ)` is independent of `r`. Consequences:

- Every `x_r = C_r/Δ` has the same denominator in lowest terms,
  `|Δ|/gcd(C_0,Δ)`; `x_0 ∈ ℤ ⟺ all x_r ∈ ℤ`.
- `sign x_r = sign Δ` for all `r` (`C_r > 0`): no mixed-sign
  rational solution.
- Collapse of conditions: for `a_i ≥ 1`, a positive integral cycle
  with these exponents exists iff `Δ > 0` and `Δ | C_0`. Then all
  `x_r` are positive integers; oddness is automatic (if `x_{i−1}`
  were even, `2^{a_{i−1}}x_i = 3x_{i−1}+1` is even = odd), and
  exactness `a_i = v_2(3x_i+1)` is automatic since `x_{i+1}` is odd
  and nonzero. Primitivity is *not* enforced (repeated periods
  allowed, see below).

## Adversarial tests (exact rational arithmetic; script alongside)

Exhaustive `a_i ∈ 1..4`, `m ≤ 5` (1364 vectors): determinant formula,
solution formula, rotation, recurrence, gcd/denominator invariance,
sign — all hold. Named cases:

| case | a | Δ | C | x | det |
|---|---|---|---|---|---|
| trivial | (2) | 1 | (1) | (1) | 1 |
| −1 cycle | (1) | −1 | (1) | (−1) | −1 |
| −5 cycle | (1,2) | −1 | (5,7) | (−5,−7) | 1 |
| −17 cycle | (1,1,1,2,1,1,4) | −139 | C₀=2363 | (−17,−25,−37,−55,−41,−61,−91) | −139 |
| rational | (3) | 5 | (1) | (1/5) | 5 |
| rational | (1,3) | 7 | (5,11) | (5/7,11/7) | −7 |
| repeated trivial | (2,2) | 7 | (7,7) | (1,1) | −7 |

- Negative cycles satisfy integrality, oddness, exact exponents,
  rotation, `det ≠ 0`; only positivity (`Δ > 0`) fails. No
  rotation/determinant argument can exclude them without using
  positivity essentially — and positivity is exactly `Δ > 0`.
- Positive rational solutions always exist; integrality
  (`Δ | C_0`) is the sole obstruction in e.g. `a=(1,3)`.
- Non-rotation permutation `(3,2,1,1)` vs `(3,1,2,1)`: same
  `(m,A,Δ,det) = (4,7,47,−47)`, same spectrum, same Smith form
  `diag(1,1,1,47)` (sympy), different solutions
  `(259,103,89,157)/47` vs `(211,85,151,125)/47`. Spectral/det/Smith
  data erase order; only `C_r mod Δ` sees it.
- Averaging/symmetrization is false: −5 cycle mean `−6`, but the
  constant-exponent system `a ≡ A/m = 3/2` gives
  `1/(2^{3/2}−3) ≈ −5.828`. The averaged tuple does not solve the
  averaged system; circulant replacement changes the problem.
- Spectral radius `> 1` gives no contradiction: the affine fixed
  point exists uniquely regardless; iterating fixed `M_a` is not
  Collatz iteration (`a` depends on `x`).

## Lean formalization

New file `collatz-lean/CollatzLean/Rotation.lean` (imported in root;
`lake build` passes, 4679 jobs; only standard axioms, no `sorry`):
`cycleC_cons`, `cycleC_rotate_one` (recurrence),
`accelPrefix_shift_periodic` (`A` rotation-invariant),
`cycle_equation_at` (cycle equation at every starting point, same
`A`), `coprime_natAbs_two_pow_sub_three_pow`,
`gcd_eq_of_rotate_recurrence`, `gcd_cycleC_shift_periodic`
(Theorem 3), sanity check on the −5 exponents.
Not formalized: determinant/characteristic polynomial/Smith form
(paper proof above; general-`m` `Matrix.det` permutation argument
did not close cleanly enough to attempt in this session).

## Classification and next step

Proved: Theorems 1–3. Computationally checked: exhaustive small
vectors + named cases (sanity only). Failed: any new global
constraint or descent from rotation/determinant/spectrum — provably
impossible from rotation alone (Theorem 2), and `(m,A)`-only for
spectral data (Theorem 1). Next step if pursuing this route: the
only remaining content is the congruence `C_0 ≡ 0 (mod Δ)` coupled
with `a_i = v_2(3x_i+1)` — i.e. the known cycle equation plus
Diophantine approximation of `log2 3` (Farey bound already in the
journal), or a genuinely different operation on exponent vectors
(block merging), not rotation. Rotation's legitimate uses:
normalization (start at `x_min`) and Theorem 3's one-coordinate
integrality check.
