/-
Track C, 30 December 2026 (08:00 scheduled session): the bridge from
`cycle_blocks_exist` (`CycleBlocks.lean`) to the abstract segment
bound `HercherSegment.hercher_segment_bound` (`SegmentBound.lean`),
following directions 3, 11, 39, 50 of מישאל's priority list
(20, 46, 21, 14, 3, 11, 39, 50) in
`~/workspace/collatz/next_session_queue.md`.

What is proved here, with no `sorry` and only the standard axioms:

* Direction 3 (data-structure conversion): `extSeq m f i = f (i % m)`
  extends the finite block data (`i < m`, next index `(i + 1) % m`)
  to sequences on all of `ℕ`, as `hercher_segment_bound` requires.
  The key alignment is `extSeq_succ : extSeq m f (i + 1)
  = f ((i % m + 1) % m)`, matching the cyclic next-block index of
  `cycle_blocks_exist`.  `ell` is not exposed by
  `cycle_blocks_exist`, so it is *defined* from the dynamics:
  `ell i = accelExp (accel^[k i - 1] (n i)) - 1` (terminating
  exponent minus one, Hercher's `ℓ`).
* Direction 11 (one lemma per hypothesis):
  - (H3) `block_reciprocal_le_sharp`: the sharp geometric bound
    `∑ t < k, 1 / accel^[t] n ≤ (3 - 3 * (2/3)^k) / n`, strengthening
    `block_reciprocal_le` (`≤ 3 / n`);
  - (H2) `block_reciprocal_lt`: strict `∑ t < k, 1 / accel^[t] n
    < 3 / n`, from (H3);
  - (H4) `block_growth_of_ell_eq_one`: if the terminating exponent
    is `2` (`ell = 1`) then `(1/2) * (3/2)^k * n ≤ accel^[k] n`;
  - maximality `exists_odd_a_of_terminating`: `2^k ∣ n + 1` plus
    terminating exponent `≥ 2` forces `n + 1 = 2^k * a` with `a`
    odd (otherwise the run would extend past the peak);
  - (H0) is `1 ≤ k i` from the blocks and `1 ≤ ell i` from the
    terminating exponent `≥ 2`; (H5)/(H6) are wired through
    `hercher_H5_of_predecessor_gt` / `hercher_H6_of_predecessor_gt`
    and `affine_identity_k_eq_three` (`HercherLemma9.lean`).
* Direction 39 (shared simp layer): `extSeq_apply`, `extSeq_of_lt`,
  `extSeq_add_period` are `@[simp]` normalization lemmas; every
  hypothesis goal below is reduced by `simp only [extSeq_apply]`
  plus `extSeq_succ` to a statement at `i % m` or `(i % m + 1) % m`.
* Direction 50 (end-to-end bridge):
  `segment_bound_of_blocks` assembles (H0)–(H6) from block data and
  applies `hercher_segment_bound`; `segment_bound_of_cycle`
  composes it with `cycle_blocks_exist` to bound every segment of
  block reciprocal sums of an actual cycle, and in particular
  `∑ j < K, 1 / x j < ((97 * m + 73) / 54) / X0` where `m` is the
  number of blocks (`m_loc`).

To make this possible, `cycle_blocks_exist` was strengthened in the
same session to expose four properties its proof already had: the
run inside each block, the terminating exponent `≥ 2`, the definition
of `T i` as the block reciprocal sum, and `n i = x j` for some `j`.

What is NOT proved here — the two remaining external inputs, stated
explicitly as hypotheses of `segment_bound_of_cycle`:

* `hmin : ∀ j, X0 < x j` — every value of the cycle exceeds `X0`.
  On paper: the cited verification (every positive integer `≤ X0`,
  here `X0 = 2^71`, reaches the trivial cycle) plus nontriviality of
  the cycle.  Neither is formalized.
* `hpred : ∀ y k, (∃ j, y = x j) → 1 ≤ k → 2^k ∣ y + 1 →
  3 ≤ accelExp (accel^[k - 1] y) → X0 + 1 ≤ ((y - 1) / 2 : ℝ)` —
  the merging predecessor of a block minimum with `ell ≥ 2` exceeds
  `X0` (the `+1` is the integer form: for `X0 = 2^71` this is
  `X0 < (y - 1) / 2`).  On paper: Hercher's Lemma 9 (formalized in
  `HercherLemma9.lean`: the predecessor's orbit merges into the
  cycle) plus the same cited verification plus nontriviality.  The
  merge-into-a-periodic-orbit step and the verification are not
  formalized; this hypothesis packages exactly that gap, and it is
  the only place (H5)/(H6) get their content.

So the segment bound is now wired to an actual cycle modulo exactly
`hmin` and `hpred`.  This is not a proof of the Collatz conjecture
and says nothing about divergent orbits.

Imports: specific modules only, never all of Mathlib.
-/

import CollatzLean.CycleBlocks
import CollatzLean.HercherLemma9
import CollatzLean.SegmentBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CollatzFormal

open Finset

/-! ## Direction 3 + 39: periodic extension of finite block data,
with its simp normalization layer -/

/-- Extend finite block data `f` (meaningful for indices `< m`) to a
sequence on all of `ℕ` by periodicity. -/
def extSeq {α : Type*} (m : ℕ) (f : ℕ → α) (i : ℕ) : α := f (i % m)

@[simp]
theorem extSeq_apply {α : Type*} (m : ℕ) (f : ℕ → α) (i : ℕ) :
    extSeq m f i = f (i % m) := rfl

/-- On the original range the extension agrees with `f`. -/
@[simp]
theorem extSeq_of_lt {α : Type*} {m : ℕ} (f : ℕ → α) {i : ℕ}
    (h : i < m) : extSeq m f i = f i := by
  simp [extSeq, Nat.mod_eq_of_lt h]

/-- The extension is `m`-periodic. -/
@[simp]
theorem extSeq_add_period {α : Type*} (m : ℕ) (f : ℕ → α) (i : ℕ) :
    extSeq m f (i + m) = extSeq m f i := by
  simp [extSeq, Nat.add_mod_right]

/-- Index alignment: the successor in the extended sequence is the
cyclic successor `(i % m + 1) % m` used by `cycle_blocks_exist`. -/
theorem extSeq_succ {α : Type*} (m : ℕ) (f : ℕ → α) (i : ℕ) :
    extSeq m f (i + 1) = f ((i % m + 1) % m) := by
  simp only [extSeq_apply]
  congr 1
  exact (Nat.mod_modEq i m).symm.add_right 1

/-! ## Direction 11: one lemma per hypothesis -/

/-- (H3), sharp form: the reciprocal sum of a block with run length
`k - 1` is at most `(3 - 3 * (2/3)^k) / n`.  Strengthens
`block_reciprocal_le`; the term bound is the same geometric estimate,
summed exactly instead of bounding the geometric sum by `3`. -/
theorem block_reciprocal_le_sharp {n k : ℕ} (hnodd : n % 2 = 1)
    (hnpos : 0 < n) (hk : 1 ≤ k)
    (hrun : ∀ t < k - 1, accelExp (accel^[t] n) = 1) :
    (∑ t ∈ range k, 1 / ((accel^[t] n : ℕ) : ℝ))
      ≤ (3 - 3 * (2 / 3 : ℝ) ^ k) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hterm : ∀ t ∈ range k,
      1 / ((accel^[t] n : ℕ) : ℝ) ≤ (2 / 3 : ℝ) ^ t / n := by
    intro t ht
    rw [mem_range] at ht
    set y := accel^[t] n with hy
    have hyoddpos := accel_iterate_odd_pos hnodd hnpos t
    have hyR : (0 : ℝ) < y := by exact_mod_cast hyoddpos.2
    have hclosed := accel_run_closed_form hnodd hnpos t
      (fun i hi => hrun i (by omega))
    have hclosedR : (2 : ℝ) ^ t * ((y : ℝ) + 1)
        = (3 : ℝ) ^ t * ((n : ℝ) + 1) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hclosed
      push_cast at h
      linarith [h]
    have h2t : (0 : ℝ) < 2 ^ t := by positivity
    have hy_eq : (y : ℝ) + 1 = (3 / 2 : ℝ) ^ t * ((n : ℝ) + 1) := by
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff h2t.ne',
        mul_comm ((y : ℝ) + 1)]
      exact hclosedR
    have hA : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hyge : (3 / 2 : ℝ) ^ t * n ≤ y := by
      nlinarith [hy_eq, hA, hnR]
    have hprod : (2 / 3 : ℝ) ^ t * (3 / 2 : ℝ) ^ t = 1 := by
      rw [← mul_pow]
      norm_num
    have hcross : (n : ℝ) ≤ (2 / 3 : ℝ) ^ t * y := by
      calc (n : ℝ) = ((2 / 3 : ℝ) ^ t * (3 / 2 : ℝ) ^ t) * n := by
            rw [hprod, one_mul]
        _ = (2 / 3 : ℝ) ^ t * ((3 / 2 : ℝ) ^ t * n) := by ring
        _ ≤ (2 / 3 : ℝ) ^ t * y :=
            mul_le_mul_of_nonneg_left hyge (by positivity)
    rw [div_le_div_iff₀ hyR hnR]
    simpa using hcross
  calc (∑ t ∈ range k, 1 / ((accel^[t] n : ℕ) : ℝ))
      ≤ ∑ t ∈ range k, (2 / 3 : ℝ) ^ t / n := sum_le_sum hterm
    _ = (∑ t ∈ range k, (2 / 3 : ℝ) ^ t) / n := by rw [sum_div]
    _ = (3 - 3 * (2 / 3 : ℝ) ^ k) / n := by
        congr 1
        rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
        field_simp
        ring

/-- (H2), strict form: the block reciprocal sum is `< 3 / n`,
from the sharp bound (H3) since `(2/3)^k > 0`. -/
theorem block_reciprocal_lt {n k : ℕ} (hnodd : n % 2 = 1)
    (hnpos : 0 < n) (hk : 1 ≤ k)
    (hrun : ∀ t < k - 1, accelExp (accel^[t] n) = 1) :
    (∑ t ∈ range k, 1 / ((accel^[t] n : ℕ) : ℝ)) < 3 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  refine (block_reciprocal_le_sharp hnodd hnpos hk hrun).trans_lt ?_
  rw [div_lt_div_iff_of_pos_right hnR]
  have hpow : (0 : ℝ) < (2 / 3) ^ k := by positivity
  linarith

/-- (H4): if the terminating exponent is exactly `2` (`ell = 1`),
the next block minimum `accel^[k] n` grows by at least
`(1/2) * (3/2)^k` over `n`. -/
theorem block_growth_of_ell_eq_one {n k : ℕ} (hnodd : n % 2 = 1)
    (hnpos : 0 < n) (hk : 1 ≤ k)
    (hrun : ∀ t < k - 1, accelExp (accel^[t] n) = 1)
    (hterm2 : accelExp (accel^[k - 1] n) = 2) :
    (1 / 2) * (3 / 2 : ℝ) ^ k * (n : ℝ) ≤ (accel^[k] n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  set y := accel^[k - 1] n with hy
  have hyoddpos := accel_iterate_odd_pos hnodd hnpos (k - 1)
  have hnext : accel^[k] n = accel y := by
    rw [show k = (k - 1) + 1 from by omega, Function.iterate_succ_apply']
  obtain ⟨-, -, -, hspec⟩ := accel_spec hyoddpos.1 hyoddpos.2
  rw [hterm2] at hspec
  have haccelR : (4 : ℝ) * (accel y : ℝ) = 3 * (y : ℝ) + 1 := by
    have h : ((2 ^ 2 * accel y : ℕ) : ℝ) = ((3 * y + 1 : ℕ) : ℝ) := by
      exact_mod_cast hspec
    push_cast at h
    linarith
  -- Peak lower bound `y ≥ (3/2)^(k-1) * n` from the closed form.
  have hclosed := accel_run_closed_form hnodd hnpos (k - 1) hrun
  have hclosedR : (2 : ℝ) ^ (k - 1) * ((y : ℝ) + 1)
      = (3 : ℝ) ^ (k - 1) * ((n : ℝ) + 1) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hclosed
    push_cast at h
    linarith [h]
  have h2t : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  have hy_eq : (y : ℝ) + 1
      = (3 / 2 : ℝ) ^ (k - 1) * ((n : ℝ) + 1) := by
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff h2t.ne',
      mul_comm ((y : ℝ) + 1)]
    exact hclosedR
  have hA : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
  have hyge : (3 / 2 : ℝ) ^ (k - 1) * n ≤ y := by
    nlinarith [hy_eq, hA, hnR]
  have hpow : (3 / 2 : ℝ) ^ k = (3 / 2) * (3 / 2) ^ (k - 1) := by
    have h := pow_succ' (3 / 2 : ℝ) (k - 1)
    rwa [show k - 1 + 1 = k from by omega] at h
  rw [hnext, hpow]
  nlinarith [hyge, haccelR, hnR]

/-- Maximality: `2^k ∣ n + 1` with terminating exponent `≥ 2` forces
`n + 1 = 2^k * a` with `a` odd.  (If `a` were even, the run would
extend one step past the peak, making the terminating exponent `1`.)
This is the `a` odd input of `hercher_peak_setup` /
`affine_identity_k_eq_three`. -/
theorem exists_odd_a_of_terminating {n k : ℕ} (hnodd : n % 2 = 1)
    (hnpos : 0 < n) (hk : 1 ≤ k) (hdvd : 2 ^ k ∣ n + 1)
    (hterm : 2 ≤ accelExp (accel^[k - 1] n)) :
    ∃ a, a % 2 = 1 ∧ n + 1 = 2 ^ k * a := by
  obtain ⟨a, ha⟩ := hdvd
  refine ⟨a, ?_, ha⟩
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha2 with h0 | h1
  · exfalso
    obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    have hdvd' : 2 ^ (k + 1) ∣ n + 1 := by
      refine ⟨a', ?_⟩
      rw [ha, ha', pow_succ]
      ring
    have hrun := (accel_run_iff_dvd k n hnodd hnpos).mpr hdvd'
    have hpeak := hrun (k - 1) (by omega)
    omega
  · exact h1

/-! ## Direction 50: the end-to-end bridge -/

/-- Assemble (H0)–(H6) from finite block data and apply
`hercher_segment_bound`.  The block data are exactly the conclusions
of `cycle_blocks_exist` (including the properties exposed in this
session), plus the two external inputs `hH1` (block minima exceed
`X0`) and `hpred` (merging predecessor of an `ell ≥ 2` block minimum
exceeds `X0`, in integer form `X0 + 1 ≤ predecessor`).  Here
`ell i := accelExp (accel^[k i - 1] (n i)) - 1`. -/
theorem segment_bound_of_blocks {m : ℕ} {n k : ℕ → ℕ} {T : ℕ → ℝ}
    {X0 : ℝ} (hm : 0 < m) (hX0 : 0 < X0)
    (hnpos : ∀ i < m, 0 < n i)
    (hnodd : ∀ i < m, (n i) % 2 = 1)
    (hk1 : ∀ i < m, 1 ≤ k i)
    (hrun : ∀ i < m, ∀ t < k i - 1, accelExp (accel^[t] (n i)) = 1)
    (hterm : ∀ i < m, 2 ≤ accelExp (accel^[k i - 1] (n i)))
    (hdvd : ∀ i < m, 2 ^ (k i) ∣ n i + 1)
    (hTdef : ∀ i < m, T i
      = ∑ t ∈ range (k i), 1 / ((accel^[t] (n i) : ℕ) : ℝ))
    (hnext : ∀ i < m, n ((i + 1) % m) = accel^[k i] (n i))
    (hH1 : ∀ i < m, X0 < (n i : ℝ))
    (hpred : ∀ i < m, 2 ≤ accelExp (accel^[k i - 1] (n i)) - 1 →
      X0 + 1 ≤ (((n i - 1) / 2 : ℕ) : ℝ))
    (m₁ s : ℕ) :
    ∑ j ∈ range m₁, extSeq m T (s + j)
      < ((97 * (m₁ : ℝ) + 73) / 54) / X0 := by
  refine HercherSegment.hercher_segment_bound (X0 := X0)
    (n := extSeq m n) (k := extSeq m k)
    (ell := fun i => accelExp (accel^[extSeq m k i - 1]
      (extSeq m n i)) - 1)
    (T := extSeq m T) hX0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ m₁ s
  · -- (H0), k part
    intro i
    simp only [extSeq_apply]
    exact hk1 (i % m) (Nat.mod_lt i hm)
  · -- (H0), ell part: terminating exponent ≥ 2
    intro i
    simp only [extSeq_apply]
    have h := hterm (i % m) (Nat.mod_lt i hm)
    omega
  · -- (H1)
    intro i
    simp only [extSeq_apply]
    exact hH1 (i % m) (Nat.mod_lt i hm)
  · -- (H2)
    intro i
    simp only [extSeq_apply]
    have hi := Nat.mod_lt i hm
    rw [hTdef (i % m) hi]
    exact block_reciprocal_lt (hnodd _ hi) (hnpos _ hi) (hk1 _ hi)
      (hrun _ hi)
  · -- (H3)
    intro i
    simp only [extSeq_apply]
    have hi := Nat.mod_lt i hm
    rw [hTdef (i % m) hi]
    exact block_reciprocal_le_sharp (hnodd _ hi) (hnpos _ hi)
      (hk1 _ hi) (hrun _ hi)
  · -- (H4)
    intro i hell1
    simp only [extSeq_apply] at hell1 ⊢
    have hi := Nat.mod_lt i hm
    have hterm2 : accelExp (accel^[k (i % m) - 1] (n (i % m))) = 2 := by
      have h := hterm (i % m) hi
      omega
    rw [show (i + 1) % m = (i % m + 1) % m from
      (Nat.mod_modEq i m).symm.add_right 1, hnext (i % m) hi]
    exact block_growth_of_ell_eq_one (hnodd _ hi) (hnpos _ hi)
      (hk1 _ hi) (hrun _ hi) hterm2
  · -- (H5)
    intro i hell2
    simp only [extSeq_apply] at hell2 ⊢
    have hi := Nat.mod_lt i hm
    have hp := hpred (i % m) hi hell2
    exact hercher_H5_of_predecessor_gt (hnodd _ hi) (by linarith)
  · -- (H6)
    intro i hk3 hell1 hellnext2
    simp only [extSeq_apply] at hk3 hell1 ⊢
    have hi := Nat.mod_lt i hm
    have hterm2 : accelExp (accel^[k (i % m) - 1] (n (i % m))) = 2 := by
      have h := hterm (i % m) hi
      omega
    -- The predecessor bound at the next block.
    have hj : (i % m + 1) % m < m := Nat.mod_lt _ hm
    have hellnext2' : 2 ≤ accelExp
        (accel^[k ((i % m + 1) % m) - 1] (n ((i % m + 1) % m))) - 1 := by
      have h := hellnext2
      simp only [extSeq_succ] at h
      exact h
    have hp := hpred ((i % m + 1) % m) hj hellnext2'
    -- Affine identity at the tight block.
    obtain ⟨a, haodd, ha⟩ := exists_odd_a_of_terminating
      (hnodd _ hi) (hnpos _ hi) (hk1 _ hi) (hdvd _ hi) (hterm _ hi)
    rw [hk3] at ha
    have ha8 : n (i % m) + 1 = 8 * a := by
      have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
      rw [h8] at ha
      exact ha
    have hpeak2 : accelExp (accel^[2] (n (i % m))) = 2 := by
      rw [hk3] at hterm2
      norm_num at hterm2
      exact hterm2
    obtain ⟨haff, -⟩ := affine_identity_k_eq_three ha8 haodd hpeak2
    have hnext3 : n ((i % m + 1) % m) = accel^[3] (n (i % m)) := by
      rw [hnext (i % m) hi, hk3]
    rw [← hnext3] at haff
    exact hercher_H6_of_predecessor_gt (hnodd _ hj) haff hp

/-- End-to-end: an actual accelerated-map cycle, composed with
`cycle_blocks_exist`, satisfies Hercher's segment bound for its block
reciprocal sums, modulo exactly the two external inputs `hmin` and
`hpred` (see the file header).  In particular the full reciprocal
sum over one period is `< ((97 * m + 73) / 54) / X0`, where
`m = #{j < K | 2 ≤ accelExp (x j)}` is `m_loc`. -/
theorem segment_bound_of_cycle {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    {X0 : ℝ} (hX0 : 0 < X0)
    (hmin : ∀ j, X0 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      X0 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) :
    ∃ (m : ℕ) (T : ℕ → ℝ),
      0 < m
      ∧ m = (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      ∧ (∑ i ∈ range m, T i) = ∑ j ∈ range K, 1 / (x j : ℝ)
      ∧ (∀ m₁ s, ∑ j ∈ range m₁, extSeq m T (s + j)
          < ((97 * (m₁ : ℝ) + 73) / 54) / X0)
      ∧ (∑ j ∈ range K, 1 / (x j : ℝ))
          < ((97 * (m : ℝ) + 73) / 54) / X0 := by
  obtain ⟨m, n, k, T, hm_pos, hm_eq, hnpos, hnodd, hk1, _hT, hdvd,
    _hsum_k, hsum_T, _hgrowth, hnext, hrun, hterm, hTdef, hn_mem⟩ :=
    cycle_blocks_exist hK x hxodd hxpos hstep hperiod
  have hseg : ∀ m₁ s, ∑ j ∈ range m₁, extSeq m T (s + j)
      < ((97 * (m₁ : ℝ) + 73) / 54) / X0 := by
    intro m₁ s
    refine segment_bound_of_blocks hm_pos hX0 hnpos hnodd hk1 hrun
      hterm hdvd hTdef hnext ?_ ?_ m₁ s
    · intro i hi
      obtain ⟨j, hj⟩ := hn_mem i hi
      rw [hj]
      exact hmin j
    · intro i hi hell2
      refine hpred (n i) (k i) (hn_mem i hi) (hk1 i hi) (hdvd i hi) ?_
      omega
  refine ⟨m, T, hm_pos, hm_eq, hsum_T, hseg, ?_⟩
  have hfull := hseg m 0
  have hsum_ext : (∑ j ∈ range m, extSeq m T (0 + j))
      = ∑ j ∈ range K, 1 / (x j : ℝ) := by
    rw [← hsum_T]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [zero_add]
    exact extSeq_of_lt T hj
  rw [hsum_ext] at hfull
  exact hfull

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.block_reciprocal_le_sharp
#print axioms CollatzFormal.block_reciprocal_lt
#print axioms CollatzFormal.block_growth_of_ell_eq_one
#print axioms CollatzFormal.exists_odd_a_of_terminating
#print axioms CollatzFormal.segment_bound_of_blocks
#print axioms CollatzFormal.segment_bound_of_cycle
