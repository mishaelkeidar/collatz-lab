/-
Track A, 29 December 2026 (extra session 11): formalization of
Hercher's segment bound (Theorem 14, via Lemma 9 / Lemma 11 /
Corollary 13 of arXiv:2201.00406) in the abstract form prepared in
`trackA_2026-12-29_1400.md`, §5.

The abstract theorem below mentions no Collatz dynamics at all.  It
takes sequences `n k ell : ℕ → ℕ` (block minima, numbers of odd
steps, numbers of even steps), a sequence `T : ℕ → ℝ` (block
reciprocal sums), and a positive real `X0` (the verification bound),
subject to the explicit hypotheses (H0)–(H6) of the paper proof:

- (H0) `1 ≤ k i` and `1 ≤ ell i`;
- (H1) `X0 < n i`;
- (H2) `T i < 3 / n i`;
- (H3) `T i ≤ (3 - 3 * (2/3) ^ k i) / n i`;
- (H4) `ell i = 1 → (1/2) * (3/2) ^ k i * n i ≤ n (i+1)`;
- (H5) `2 ≤ ell i → 2 * X0 ≤ n i`;
- (H6) `k i = 3 → ell i = 1 → 2 ≤ ell (i+1) → (32/27) * X0 < n i`.

Conclusion (`hercher_segment_bound`): for every starting index `s`
and every segment length `m₁`,
`∑ j ∈ Finset.range m₁, T (s + j) < ((97 * m₁ + 73) / 54) / X0`.

How the hypotheses are discharged for an actual nontrivial cycle
(paper proof, §1–§2 and §5 of the track file; NOT formalized here):
(H0) is the block definition; (H1), (H5), (H6) come from the cited
verification that every positive integer `≤ X0` reaches the trivial
cycle, via Hercher's Lemma 9 (the merging predecessor `(n i - 1)/2`
must exceed `X0` when `ell i ≥ 2`) and the affine identity
`16 * n (i+1) = 27 * n i + 19` in the tight case `k i = 3`,
`ell i = 1`; (H2), (H3) are the geometric reciprocal-sum bound
inside a block; (H4) is the growth `n (i+1) ≥ (1/2) * (3/2) ^ k i *
n i` when `ell i = 1`.  The `2^71` verification itself and the
Simons–de Weger inputs remain cited hypotheses elsewhere in the
chain; nothing here is an axiom, and this is not a proof of the
Collatz conjecture.

Proof structure, following the paper proof: the pair bound (T2)
`hercher_pair_lt`, Lemma 11 (`hercher_lemma11`, average `35/18`),
Corollary 13 (`hercher_corollary13`, average `97/54` over a block,
pair, or triple; the constant is `(3 + 3 * (2/3)^4) / 2`), and
Theorem 14 by strong induction on the segment length, peeling off
the first chunk of length 1, 2, or 3 (base cases `m₁ = 0, 1, 2`
handled directly, the last via Lemma 11).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HercherSegment

variable {X0 : ℝ} {n k ell : ℕ → ℕ} {T : ℕ → ℝ}
variable (hX0 : 0 < X0)
variable (hk : ∀ i, 1 ≤ k i) (hell : ∀ i, 1 ≤ ell i)
variable (hH1 : ∀ i, X0 < (n i : ℝ))
variable (hH2 : ∀ i, T i < 3 / (n i : ℝ))
variable (hH3 : ∀ i, T i ≤ (3 - 3 * (2 / 3 : ℝ) ^ (k i)) / (n i : ℝ))
variable (hH4 : ∀ i, ell i = 1 →
  (1 / 2) * (3 / 2 : ℝ) ^ (k i) * (n i : ℝ) ≤ (n (i + 1) : ℝ))
variable (hH5 : ∀ i, 2 ≤ ell i → 2 * X0 ≤ (n i : ℝ))
variable (hH6 : ∀ i, k i = 3 → ell i = 1 → 2 ≤ ell (i + 1) →
  (32 / 27) * X0 < (n i : ℝ))

/- Block minima exceed `X0 > 0`, hence are positive. -/
include hX0 hH1 in
lemma n_pos (i : ℕ) : 0 < (n i : ℝ) := hX0.trans (hH1 i)

/- `c / n i < c / X0` for `c > 0`, from (H1). -/
include hX0 hH1 in
lemma div_n_lt_div_X0 {c : ℝ} (hc : 0 < c) (i : ℕ) :
    c / (n i : ℝ) < c / X0 :=
  div_lt_div_of_pos_left hc hX0 (hH1 i)

/- Monotonicity of `· / n i` in the numerator. -/
include hX0 hH1 in
lemma div_n_le_div_n {a b : ℝ} (h : a ≤ b) (i : ℕ) :
    a / (n i : ℝ) ≤ b / (n i : ℝ) :=
  (div_le_div_iff_of_pos_right (n_pos hX0 hH1 i)).mpr h

/- `a / n i < b / X0` whenever `a ≤ b` and `b > 0`, from (H1). -/
include hX0 hH1 in
lemma div_n_lt_div_X0_of_le {a b : ℝ} (hb : 0 < b) (h : a ≤ b) (i : ℕ) :
    a / (n i : ℝ) < b / X0 :=
  (div_n_le_div_n hX0 hH1 h i).trans_lt (div_n_lt_div_X0 hX0 hH1 hb i)

/- (H2) combined with (H1): every block satisfies `T i < 3 / X0`. -/
include hX0 hH1 hH2 in
lemma T_lt_three_div_X0 (i : ℕ) : T i < 3 / X0 :=
  (hH2 i).trans (div_n_lt_div_X0 hX0 hH1 (by norm_num) i)

/- If `k i ≤ 2` then `T i ≤ (5/3) / n i`, from (H3) at `k i = 1, 2`. -/
include hX0 hk hH1 hH3 in
lemma T_le_of_k_le_two {i : ℕ} (hi : k i ≤ 2) :
    T i ≤ (5 / 3) / (n i : ℝ) := by
  have h := hH3 i
  have hki : k i = 1 ∨ k i = 2 := by have := hk i; omega
  rcases hki with h' | h' <;> rw [h'] at h <;>
    exact h.trans (div_n_le_div_n hX0 hH1 (by norm_num) i)

/- If `k i = 3` then `T i ≤ (19/9) / n i`, from (H3). -/
include hX0 hH1 hH3 in
lemma T_le_of_k_eq_three {i : ℕ} (hi : k i = 3) :
    T i ≤ (19 / 9) / (n i : ℝ) := by
  have h := hH3 i
  rw [hi] at h
  exact h.trans (div_n_le_div_n hX0 hH1 (by norm_num) i)

/- If `ell i ≥ 2` then `T i < (3/2) / X0`, from (H2) and (H5). -/
include hX0 hH2 hH5 in
lemma T_lt_of_ell_ge_two {i : ℕ} (hi : 2 ≤ ell i) :
    T i < (3 / 2) / X0 := by
  have h1 : (3 : ℝ) / (n i : ℝ) ≤ 3 / (2 * X0) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (hH5 i hi)
  have h2 : (3 : ℝ) / (2 * X0) = (3 / 2) / X0 := (div_div 3 2 X0).symm
  exact (hH2 i).trans_le (h2 ▸ h1)

/- The pair bound (T2) of the paper proof: if `ell i = 1` then
`T i + T (i+1) < (3 + 3 * (2/3) ^ k i) / n i`, from (H2), (H3), (H4). -/
include hX0 hH1 hH2 hH3 hH4 in
lemma hercher_pair_lt {i : ℕ} (hi : ell i = 1) :
    T i + T (i + 1) < (3 + 3 * (2 / 3 : ℝ) ^ (k i)) / (n i : ℝ) := by
  have hn : 0 < (n i : ℝ) := n_pos hX0 hH1 i
  have hpow : (0 : ℝ) < (3 / 2) ^ (k i) := by positivity
  have hnext : (3 : ℝ) / (n (i + 1) : ℝ) ≤
      6 * (2 / 3 : ℝ) ^ (k i) / (n i : ℝ) := by
    have h1 : (3 : ℝ) / (n (i + 1) : ℝ) ≤
        3 / ((1 / 2) * (3 / 2 : ℝ) ^ (k i) * (n i : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (hH4 i hi)
    have h2 : (3 : ℝ) / ((1 / 2) * (3 / 2 : ℝ) ^ (k i) * (n i : ℝ)) =
        6 * (2 / 3 : ℝ) ^ (k i) / (n i : ℝ) := by
      have hinv : (2 / 3 : ℝ) ^ (k i) = ((3 / 2 : ℝ) ^ (k i))⁻¹ := by
        rw [← inv_pow]
        norm_num
      rw [hinv]
      field_simp
      ring
    exact h2 ▸ h1
  have hsum := add_lt_add_of_le_of_lt (hH3 i) ((hH2 (i + 1)).trans_le hnext)
  refine hsum.trans_eq ?_
  rw [← add_div]
  congr 1
  ring

/- `(2/3) ^ k i ≤ (2/3) ^ a` when `a ≤ k i`. -/
lemma pow_two_thirds_le {a i : ℕ} (h : a ≤ k i) :
    (2 / 3 : ℝ) ^ (k i) ≤ (2 / 3 : ℝ) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/- Hercher's Lemma 11: average `35 / 18` over a block or a pair. -/
include hX0 hk hell hH1 hH2 hH3 hH4 hH5 in
lemma hercher_lemma11 (i : ℕ) :
    T i < (35 / 18) / X0 ∨ T i + T (i + 1) < 2 * (35 / 18) / X0 := by
  by_cases hk2 : k i ≤ 2
  · left
    exact (T_le_of_k_le_two hX0 hk hH1 hH3 hk2).trans_lt
      (div_n_lt_div_X0_of_le hX0 hH1 (by norm_num) (by norm_num) i)
  by_cases hell2 : 2 ≤ ell i
  · left
    exact (T_lt_of_ell_ge_two hX0 hH2 hH5 hell2).trans
      ((div_lt_div_iff_of_pos_right hX0).mpr (by norm_num))
  · right
    have hell1 : ell i = 1 := by have := hell i; omega
    have hk3 : 3 ≤ k i := by omega
    have hp : (2 / 3 : ℝ) ^ (k i) ≤ 8 / 27 := by
      have := pow_two_thirds_le hk3
      norm_num at this
      exact this
    have hcoeff : 3 + 3 * (2 / 3 : ℝ) ^ (k i) ≤ 35 / 9 := by linarith
    have h := (hercher_pair_lt hX0 hH1 hH2 hH3 hH4 hell1).trans
      (div_n_lt_div_X0_of_le hX0 hH1 (by norm_num) hcoeff i)
    refine h.trans_eq ?_
    ring

/- If `k i = 3` and `ell i = 1` then `(27/16) * n i ≤ n (i+1)`,
from (H4). -/
include hH4 in
lemma n_next_ge_of_k_eq_three {i : ℕ} (hk3 : k i = 3) (hell1 : ell i = 1) :
    (27 / 16) * (n i : ℝ) ≤ (n (i + 1) : ℝ) := by
  have h := hH4 i hell1
  rw [hk3] at h
  norm_num at h
  linarith

/- Reciprocal bound across a `k i = 3`, `ell i = 1` block:
`c / n (i+1) ≤ (c * 16 / 27) / n i` for `c ≥ 0`. -/
include hX0 hH1 hH4 in
lemma div_n_next_le {i : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hk3 : k i = 3) (hell1 : ell i = 1) :
    c / (n (i + 1) : ℝ) ≤ (c * 16 / 27) / (n i : ℝ) := by
  have hn : 0 < (n i : ℝ) := n_pos hX0 hH1 i
  have h1 : c / (n (i + 1) : ℝ) ≤ c / ((27 / 16) * (n i : ℝ)) :=
    div_le_div_of_nonneg_left hc (by positivity)
      (n_next_ge_of_k_eq_three hH4 hk3 hell1)
  have h2 : c / ((27 / 16) * (n i : ℝ)) = (c * 16 / 27) / (n i : ℝ) := by
    field_simp
  exact h2 ▸ h1

/- Hercher's Corollary 13: average `97 / 54` over a block, a pair,
or a triple.  The tight case is `k i = 3`, `ell i = 1`,
`ell (i+1) ≥ 2`, which uses (H6). -/
include hX0 hk hell hH1 hH2 hH3 hH4 hH5 hH6 in
lemma hercher_corollary13 (i : ℕ) :
    T i < (97 / 54) / X0 ∨
    T i + T (i + 1) < 2 * (97 / 54) / X0 ∨
    T i + T (i + 1) + T (i + 2) < 3 * (97 / 54) / X0 := by
  by_cases hk2 : k i ≤ 2
  · left
    exact (T_le_of_k_le_two hX0 hk hH1 hH3 hk2).trans_lt
      (div_n_lt_div_X0_of_le hX0 hH1 (by norm_num) (by norm_num) i)
  by_cases hell2 : 2 ≤ ell i
  · left
    exact (T_lt_of_ell_ge_two hX0 hH2 hH5 hell2).trans
      ((div_lt_div_iff_of_pos_right hX0).mpr (by norm_num))
  have hell1 : ell i = 1 := by have := hell i; omega
  by_cases hk4 : 4 ≤ k i
  · right; left
    have hp : (2 / 3 : ℝ) ^ (k i) ≤ 16 / 81 := by
      have := pow_two_thirds_le hk4
      norm_num at this
      exact this
    have hcoeff : 3 + 3 * (2 / 3 : ℝ) ^ (k i) ≤ 97 / 27 := by linarith
    have h := (hercher_pair_lt hX0 hH1 hH2 hH3 hH4 hell1).trans
      (div_n_lt_div_X0_of_le hX0 hH1 (by norm_num) hcoeff i)
    refine h.trans_eq ?_
    ring
  have hk3 : k i = 3 := by omega
  by_cases hellnext : 2 ≤ ell (i + 1)
  · -- The tight case: (H6) gives `(32/27) * X0 < n i`.
    left
    have h6 := hH6 i hk3 hell1 hellnext
    have h1 : (19 / 9 : ℝ) / (n i : ℝ) < (19 / 9) / ((32 / 27) * X0) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) h6
    have h2 : (19 / 9 : ℝ) / ((32 / 27) * X0) = (57 / 32) / X0 := by
      field_simp
      ring
    exact (T_le_of_k_eq_three hX0 hH1 hH3 hk3).trans_lt
      ((h2 ▸ h1).trans ((div_lt_div_iff_of_pos_right hX0).mpr (by norm_num)))
  have hellnext1 : ell (i + 1) = 1 := by have := hell (i + 1); omega
  by_cases hknext2 : k (i + 1) ≤ 2
  · -- Pair: `T i ≤ (19/9) / n i`, `T (i+1) ≤ (80/81) / n i`.
    right; left
    have hTi := T_le_of_k_eq_three hX0 hH1 hH3 hk3
    have hTnext : T (i + 1) ≤ (80 / 81) / (n i : ℝ) := by
      have h1 := T_le_of_k_le_two hX0 hk hH1 hH3 hknext2
      have h2 := div_n_next_le hX0 hH1 hH4 (c := 5 / 3) (by norm_num)
        hk3 hell1
      refine h1.trans (h2.trans_eq ?_)
      congr 1
      norm_num
    have hsum : T i + T (i + 1) ≤ (251 / 81) / (n i : ℝ) := by
      have h := add_le_add hTi hTnext
      refine h.trans_eq ?_
      rw [← add_div]
      congr 1
      norm_num
    have h := hsum.trans_lt
      (div_n_lt_div_X0 hX0 hH1 (by norm_num) i)
    refine h.trans ?_
    have hlt : (251 / 81 : ℝ) / X0 < (291 / 81) / X0 :=
      (div_lt_div_iff_of_pos_right hX0).mpr (by norm_num)
    refine hlt.trans_eq ?_
    ring
  · -- Triple: pair bound at `i + 1` with `k (i+1) ≥ 3`.
    right; right
    have hknext3 : 3 ≤ k (i + 1) := by omega
    have hTi := T_le_of_k_eq_three hX0 hH1 hH3 hk3
    have hpair : T (i + 1) + T (i + 1 + 1) ≤ (560 / 243) / (n i : ℝ) := by
      have hp : (2 / 3 : ℝ) ^ (k (i + 1)) ≤ 8 / 27 := by
        have := pow_two_thirds_le hknext3
        norm_num at this
        exact this
      have hcoeff : 3 + 3 * (2 / 3 : ℝ) ^ (k (i + 1)) ≤ 35 / 9 := by
        linarith
      have h1 := (hercher_pair_lt hX0 hH1 hH2 hH3 hH4 hellnext1).trans_le
        (div_n_le_div_n hX0 hH1 hcoeff (i + 1))
      have h2 := div_n_next_le hX0 hH1 hH4 (c := 35 / 9) (by norm_num)
        hk3 hell1
      refine (h1.trans_le (h2.trans_eq ?_)).le
      congr 1
      norm_num
    have hsum : T i + T (i + 1) + T (i + 2) ≤
        (1073 / 243) / (n i : ℝ) := by
      have h : T i + (T (i + 1) + T (i + 1 + 1)) ≤
          (19 / 9) / (n i : ℝ) + (560 / 243) / (n i : ℝ) :=
        add_le_add hTi hpair
      have heq : (19 / 9 : ℝ) / (n i : ℝ) + (560 / 243) / (n i : ℝ) =
          (1073 / 243) / (n i : ℝ) := by
        rw [← add_div]
        congr 1
        norm_num
      have hi2 : i + 1 + 1 = i + 2 := rfl
      rw [hi2] at h
      linarith [h, heq.le]
    have h := hsum.trans_lt
      (div_n_lt_div_X0 hX0 hH1 (by norm_num) i)
    refine h.trans ?_
    have hlt : (1073 / 243 : ℝ) / X0 < (97 / 18) / X0 :=
      (div_lt_div_iff_of_pos_right hX0).mpr (by norm_num)
    refine hlt.trans_eq ?_
    ring

/- Peeling the first term off a segment sum. -/
lemma sum_segment_succ (s m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), T (s + j) =
      T s + ∑ j ∈ Finset.range m, T (s + 1 + j) := by
  rw [Finset.sum_range_succ']
  simp only [add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

/- Hercher's Theorem 14, abstract form: every segment of `m₁`
consecutive blocks satisfies
`∑ j ∈ Finset.range m₁, T (s + j) < ((97 * m₁ + 73) / 54) / X0`,
under hypotheses (H0)–(H6) above.  Strong induction on `m₁`,
generalizing the starting index `s`; for `m₁ ≥ 3` peel off the
first chunk of length 1, 2, or 3 given by Corollary 13. -/
include hX0 hk hell hH1 hH2 hH3 hH4 hH5 hH6 in
theorem hercher_segment_bound (m₁ s : ℕ) :
    ∑ j ∈ Finset.range m₁, T (s + j) <
      ((97 * (m₁ : ℝ) + 73) / 54) / X0 := by
  induction m₁ using Nat.strong_induction_on generalizing s with
  | _ m₁ ih =>
    by_cases hm : m₁ < 3
    · interval_cases m₁
      · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
        positivity
      · simp only [Finset.range_one, Finset.sum_singleton, add_zero,
          Nat.cast_one]
        have h := T_lt_three_div_X0 hX0 hH1 hH2 s
        refine h.trans ?_
        have hlt : (3 : ℝ) / X0 < (170 / 54) / X0 :=
          (div_lt_div_iff_of_pos_right hX0).mpr (by norm_num)
        refine hlt.trans_eq ?_
        ring
      · have hsum : ∑ j ∈ Finset.range 2, T (s + j) = T s + T (s + 1) := by
          rw [sum_segment_succ]
          simp
        rw [hsum]
        have htarget : ((97 * ((2 : ℕ) : ℝ) + 73) / 54) / X0 =
            (267 / 54) / X0 := by
          norm_num
        rw [htarget]
        rcases hercher_lemma11 hX0 hk hell hH1 hH2 hH3 hH4 hH5 s with
          h | h
        · have h2 := T_lt_three_div_X0 hX0 hH1 hH2 (s + 1)
          have hsum2 := add_lt_add h h2
          refine hsum2.trans_eq ?_
          rw [← add_div]
          congr 1
          norm_num
        · refine h.trans ?_
          have hlt : 2 * (35 / 18 : ℝ) / X0 < (267 / 54) / X0 := by
            have : 2 * (35 / 18 : ℝ) / X0 = (210 / 54) / X0 := by ring
            rw [this]
            exact (div_lt_div_iff_of_pos_right hX0).mpr (by norm_num)
          exact hlt
    · obtain ⟨m, rfl⟩ : ∃ m, m₁ = m + 3 := ⟨m₁ - 3, by omega⟩
      have hsplit1 : ∑ j ∈ Finset.range (m + 3), T (s + j) =
          T s + ∑ j ∈ Finset.range (m + 2), T (s + 1 + j) :=
        sum_segment_succ s (m + 2)
      have hsplit2 : ∑ j ∈ Finset.range (m + 3), T (s + j) =
          (T s + T (s + 1)) + ∑ j ∈ Finset.range (m + 1), T (s + 2 + j) := by
        rw [hsplit1, sum_segment_succ (s + 1) (m + 1)]
        ring
      have hsplit3 : ∑ j ∈ Finset.range (m + 3), T (s + j) =
          (T s + T (s + 1) + T (s + 2)) +
            ∑ j ∈ Finset.range m, T (s + 3 + j) := by
        rw [hsplit2, sum_segment_succ (s + 2) m]
        ring
      rcases hercher_corollary13 hX0 hk hell hH1 hH2 hH3 hH4 hH5 hH6 s with
        h | h | h
      · rw [hsplit1]
        have hrest := ih (m + 2) (by omega) (s + 1)
        have hsum := add_lt_add h hrest
        refine hsum.trans_eq ?_
        push_cast
        ring
      · rw [hsplit2]
        have hrest := ih (m + 1) (by omega) (s + 2)
        have hsum := add_lt_add h hrest
        refine hsum.trans_eq ?_
        push_cast
        ring
      · rw [hsplit3]
        have hrest := ih m (by omega) (s + 3)
        have hsum := add_lt_add h hrest
        refine hsum.trans_eq ?_
        push_cast
        ring

end HercherSegment

#print axioms HercherSegment.hercher_segment_bound
#print axioms HercherSegment.hercher_corollary13
#print axioms HercherSegment.hercher_lemma11
#print axioms HercherSegment.hercher_pair_lt
