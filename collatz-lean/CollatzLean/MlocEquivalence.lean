/-
Track B, 30 December 2026 (night): equivalence of the internal
`m_loc` (number of run-ending accelerated steps in one period) with
the literature `m` (number of local minima in one period, Hercher
Definition 5 / Simons--de Weger §1.2, as documented in
`reports/track-a/trackA_unified_audit_2026-12-30.md` §3).

Literature map (Hercher Definition 1): `C n = n / 2` for even `n`,
`C n = (3 * n + 1) / 2` for odd `n`.  A local minimum of a `C`-cycle
is an (odd) term whose predecessor and successor in the cycle are
both larger; equivalently (proved below, pointwise) an odd term
whose `C`-predecessor is even, since the successor of an odd term
is always larger, an even predecessor `p` of `n` satisfies
`p = 2 * n > n`, and an odd predecessor `p` satisfies
`(3 * p + 1) / 2 = n`, i.e. `3 * p + 1 = 2 * n`, so `p < n`.

For an accelerated cycle `x` of period `K` (odd positive terms,
`x (i + 1) = accel (x i)`), position `j < K` is a local-minimum
position iff the `C`-predecessor of `x j` is even, iff the previous
accelerated step was run-ending: between `x (j-1)` and `x j` there
are `accelExp (x (j-1))` steps of `C`, of which all but the first
are even divisions; the immediate predecessor of `x j` is even
iff `accelExp (x (j-1)) ≥ 2`, and is `x (j-1)` itself (odd) iff
`accelExp (x (j-1)) = 1`.  The pointwise parity facts behind this
are proved below (`hercherC_odd_iff_accelExp_eq_one`,
`hercherC_even_iff_two_le_accelExp`); the count equality is the
cyclic shift `j ↦ j + 1 (mod K)` from run-ending positions to
local-minimum positions.

Edge cases: the trivial cycle `x ≡ 1`, `K = 1` has `m_loc = 1`
and one local minimum (`1`, predecessor `2`, successor `2` in the
`C`-cycle `{1, 2}`); Hercher excludes it by definition
(non-trivial, `n > 2`), Simons--de Weger call it the trivial
1-cycle.  `m_loc = 0` is impossible for a positive accelerated
cycle (proved below by summing `2 * x (j+1) = 3 * x j + 1` over a
period if every exponent were `1`).

What this module does NOT do: it does not construct the expanded
`C`-orbit (period `K + L`) from the accelerated orbit as a Lean
object; the identification of local-minimum positions above is
the position-level form of Hercher Definition 5/6, and the
expansion argument is written out on paper in
`reports/track-b/trackB_mloc_equivalence_2026-12-30_night.md`.
No novelty claim; conditional results elsewhere stay conditional.
-/

import CollatzLean.Connection
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CollatzFormal

open Finset

/-- Hercher's map `C` (Definition 1): halve evens, `(3n+1)/2` on odds. -/
def hercherC (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem hercherC_of_odd {n : ℕ} (hn : n % 2 = 1) :
    hercherC n = (3 * n + 1) / 2 := by
  unfold hercherC
  rw [ite_eq_right (by omega : ¬ n % 2 = 0)]

theorem hercherC_of_even {n : ℕ} (hn : n % 2 = 0) :
    hercherC n = n / 2 := by
  unfold hercherC
  rw [ite_eq_left hn]

/-- The successor of an odd positive term under `C` is larger. -/
theorem hercherC_odd_gt {n : ℕ} (hn : n % 2 = 1) (_hpos : 0 < n) :
    n < hercherC n := by
  rw [hercherC_of_odd hn]
  omega

/-- An even `C`-predecessor of `n` is `2 * n`, hence larger (`n > 0`). -/
theorem even_pred_eq_two_mul {p n : ℕ} (hp : p % 2 = 0)
    (h : hercherC p = n) : p = 2 * n := by
  rw [hercherC_of_even hp] at h
  omega

/-- An odd `C`-predecessor of `n` is smaller than `n`. -/
theorem odd_pred_lt {p n : ℕ} (hp : p % 2 = 1) (_hpos : 0 < p)
    (h : hercherC p = n) : p < n := by
  rw [hercherC_of_odd hp] at h
  omega

/-- Pointwise local-minimum characterization: an odd positive term
`n` with `C`-predecessor `p` (`hercherC p = n`, `p > 0`) is a local
minimum (both neighbours larger) iff `p` is even.  The successor
condition is automatic by `hercherC_odd_gt`. -/
theorem local_min_iff_even_pred {p n : ℕ} (hn : n % 2 = 1)
    (hnpos : 0 < n) (hppos : 0 < p) (h : hercherC p = n) :
    (n < p ∧ n < hercherC n) ↔ p % 2 = 0 := by
  constructor
  · intro hmin
    by_contra hodd
    have hp : p % 2 = 1 := by omega
    exact absurd (odd_pred_lt hp hppos h) (by omega)
  · intro hp
    refine ⟨?_, hercherC_odd_gt hn hnpos⟩
    have := even_pred_eq_two_mul hp h
    omega

/-- For odd positive `x`: `C x` is odd iff the accelerated step at
`x` has exponent `1` (the odd run continues). -/
theorem hercherC_odd_iff_accelExp_eq_one {x : ℕ} (hx : x % 2 = 1)
    (hpos : 0 < x) :
    (hercherC x) % 2 = 1 ↔ accelExp x = 1 := by
  obtain ⟨ha1, hodd, -, hT⟩ := accel_spec hx hpos
  have hC : 2 * hercherC x = 3 * x + 1 := by
    rw [hercherC_of_odd hx]; omega
  constructor
  · intro hCodd
    by_contra hne
    have ha2 : 2 ≤ accelExp x := by omega
    obtain ⟨b, hb⟩ : ∃ b, accelExp x = b + 2 := ⟨accelExp x - 2, by omega⟩
    have hT' : 4 * (2 ^ b * accel x) = 3 * x + 1 := by
      rw [← hT, hb, pow_add]; ring
    -- 2 * hercherC x = 4 * (2^b * accel x), so hercherC x is even
    have hev : hercherC x = 2 * (2 ^ b * accel x) := by omega
    omega
  · intro ha
    rw [ha] at hT
    simp at hT
    have : hercherC x = accel x := by omega
    rw [this]; exact hodd

/-- For odd positive `x`: `C x` is even iff the accelerated step at
`x` is run-ending (`accelExp x ≥ 2`); then `C x` is the peak and
the following `accelExp x - 1 ≥ 1` steps of `C` are even divisions
ending at the next local minimum `accel x`. -/
theorem hercherC_even_iff_two_le_accelExp {x : ℕ} (hx : x % 2 = 1)
    (hpos : 0 < x) :
    (hercherC x) % 2 = 0 ↔ 2 ≤ accelExp x := by
  have ha1 := (accel_spec hx hpos).1
  have h := hercherC_odd_iff_accelExp_eq_one hx hpos
  constructor <;> intro hh <;> omega

/-- Internal count `m_loc`: run-ending positions in one period.
This is exactly the filter expression used in the headline
theorems (e.g. `Composition93.lean`); named here only for the
equivalence statement. -/
noncomputable def mLoc (K : ℕ) (x : ℕ → ℕ) : ℕ :=
  (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card

/-- Local-minimum positions in one period of an accelerated cycle:
position `j` whose `C`-predecessor is even, i.e. whose previous
accelerated step (cyclically) was run-ending.  By
`local_min_iff_even_pred` these are exactly the local minima of
the expanded `C`-cycle, at the odd positions. -/
noncomputable def localMinCount (K : ℕ) (x : ℕ → ℕ) : ℕ :=
  (filter (fun j => 2 ≤ accelExp (x ((j + K - 1) % K))) (range K)).card

/-- Main equivalence: the number of local minima in one period
equals `m_loc`, by the cyclic shift from a run-ending position to
the following position.  Holds for every `K ≥ 1` and every `x`
(the dynamics is only needed to interpret the positions, via the
pointwise lemmas above). -/
theorem localMinCount_eq_mLoc {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ) :
    localMinCount K x = mLoc K x := by
  unfold localMinCount mLoc
  apply Finset.card_bij (fun j _ => (j + K - 1) % K)
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    exact ⟨Nat.mod_lt _ (by omega), hj.2⟩
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [mem_filter, mem_range] at hj₁ hj₂
    -- (j + K - 1) % K determines j for j < K: add 1 mod K.
    have key : ∀ j : ℕ, j < K → ((j + K - 1) % K + 1) % K = j := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have h1 : (0 + K - 1) % K = K - 1 := by
          rw [show 0 + K - 1 = K - 1 by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1, show K - 1 + 1 = K by omega, Nat.mod_self]
      · have h1 : (j + K - 1) % K = j - 1 := by
          rw [show j + K - 1 = (j - 1) + K by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : j - 1 + 1 = j := by omega
        rw [this, Nat.mod_eq_of_lt hj]
    have := congrArg (fun t => (t + 1) % K) h
    rw [key j₁ hj₁.1, key j₂ hj₂.1] at this
    exact this
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    refine ⟨(i + 1) % K, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have h1 : ((i + 1) % K + K - 1) % K = i := by
        rcases Nat.lt_or_ge (i + 1) K with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]
          rw [show i + 1 + K - 1 = i + K by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hi.1
        · have hiK : i + 1 = K := by omega
          rw [hiK, Nat.mod_self, show 0 + K - 1 = K - 1 by omega,
            Nat.mod_eq_of_lt (show K - 1 < K by omega)]
          omega
      rw [h1]; exact hi.2
    · -- ((i+1) % K + K - 1) % K = i, same computation
      rcases Nat.lt_or_ge (i + 1) K with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
        rw [show i + 1 + K - 1 = i + K by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hi.1
      · have hiK : i + 1 = K := by omega
        rw [hiK, Nat.mod_self, show 0 + K - 1 = K - 1 by omega,
          Nat.mod_eq_of_lt (show K - 1 < K by omega)]
        omega

/-- `m_loc = 0` is impossible for a positive accelerated cycle:
if every exponent were `1`, summing `2 * x (j+1) = 3 * x j + 1`
over a period gives `0 = ∑ (x j + 1) > 0`. -/
theorem mLoc_pos_of_cycle {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i) :
    1 ≤ mLoc K x := by
  by_contra h
  have h0 : mLoc K x = 0 := by omega
  unfold mLoc at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  -- every exponent is 1
  have hexp : ∀ j < K, accelExp (x j) = 1 := by
    intro j hj
    have hnot : ¬ 2 ≤ accelExp (x j) := h0 (mem_range.mpr hj)
    have ha1 := (accel_spec (hxodd j) (hxpos j)).1
    omega
  -- step equation at each j < K
  have hstep_eq : ∀ j < K, 2 * x (j + 1) = 3 * x j + 1 := by
    intro j hj
    obtain ⟨-, -, -, hT⟩ := accel_spec (hxodd j) (hxpos j)
    rw [hexp j hj] at hT
    simp at hT
    rw [hstep j]
    omega
  -- sum over the period; LHS telescopes by periodicity
  have hsum : ∑ j ∈ range K, (2 * x (j + 1)) =
      ∑ j ∈ range K, (3 * x j + 1) :=
    Finset.sum_congr rfl (fun j hj => hstep_eq j (mem_range.mp hj))
  have hper : x K = x 0 := by
    have h := hperiod 0; simpa using h
  have hshift : ∑ j ∈ range K, x (j + 1) = ∑ j ∈ range K, x j := by
    have h1 := Finset.sum_range_succ' (fun j => x j) K
    have h2 := Finset.sum_range_succ (fun j => x j) K
    omega
  have hpos_sum : 0 < ∑ j ∈ range K, (x j + 1) := by
    apply sum_pos
    · intro j _; have := hxpos j; omega
    · exact ⟨0, mem_range.mpr hK⟩
  -- combine: 2 * S = 3 * S + K with S = ∑ x j, K ≥ 1: contradiction
  rw [← Finset.mul_sum] at hsum
  rw [hshift] at hsum
  have hsplit : ∑ j ∈ range K, (3 * x j + 1) =
      3 * (∑ j ∈ range K, x j) + K := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  rw [hsplit] at hsum
  omega

/-- Trivial cycle: `x ≡ 1`, `K = 1` has `m_loc = 1` (and hence one
local minimum, matching the trivial 1-cycle; Hercher excludes it
by the non-triviality clause of Definition 5). -/
theorem mLoc_trivial : mLoc 1 (fun _ => 1) = 1 := by
  unfold mLoc
  have h : accelExp 1 = 2 := by
    exact (accel_unique (x := 1) (a := 2) (y := 1) (by decide)
      (by decide) (by decide) (by decide)).1.symm
  simp [h]

theorem localMinCount_trivial : localMinCount 1 (fun _ => 1) = 1 := by
  rw [localMinCount_eq_mLoc (by norm_num), mLoc_trivial]

end CollatzFormal

#print axioms CollatzFormal.local_min_iff_even_pred
#print axioms CollatzFormal.hercherC_even_iff_two_le_accelExp
#print axioms CollatzFormal.localMinCount_eq_mLoc
#print axioms CollatzFormal.mLoc_pos_of_cycle
#print axioms CollatzFormal.mLoc_trivial
