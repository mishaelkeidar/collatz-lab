/-
Track C adversarial audit scratch file (30 Dec 2026). NOT part of the
library; imports the built Bridge module. Run from collatz-lean/:
  lake env lean ../audit_bridge_2026-12-30/Audit.lean
-/
import CollatzLean.Bridge
import Mathlib.Tactic.Linarith

open Finset
open CollatzFormal

-- Exact signatures under audit.
#check @CollatzFormal.segment_bound_of_cycle
#check @CollatzFormal.segment_bound_of_blocks
#check @HercherSegment.hercher_segment_bound
#check @CollatzFormal.cycle_blocks_exist

-- Axiom audit: expect only propext / Classical.choice / Quot.sound.
#print axioms CollatzFormal.segment_bound_of_cycle
#print axioms CollatzFormal.segment_bound_of_blocks
#print axioms CollatzFormal.block_reciprocal_le_sharp
#print axioms CollatzFormal.block_reciprocal_lt
#print axioms CollatzFormal.block_growth_of_ell_eq_one
#print axioms CollatzFormal.exists_odd_a_of_terminating
#print axioms CollatzFormal.extSeq_succ
#print axioms HercherSegment.hercher_segment_bound
#print axioms HercherSegment.hercher_corollary13
#print axioms CollatzFormal.cycle_blocks_exist
#print axioms CollatzFormal.hercher_H5_of_predecessor_gt
#print axioms CollatzFormal.hercher_H6_of_predecessor_gt
#print axioms CollatzFormal.affine_identity_k_eq_three
#print axioms CollatzFormal.accel_iterate_merge_predecessor

/-- Control 1a: at the trivial cycle, `hpred` is vacuous for EVERY
`X0` (the only `k` with `2^k ∣ 1+1`, `k ≥ 1`, is `k = 1`, and
`accelExp 1 = 2 < 3`). So `hpred` does not block the trivial cycle;
`hmin` is the unique blocker at large `X0`. -/
theorem audit_trivial_hpred_vacuous (X0 : ℝ) :
    ∀ (y k : ℕ), (∃ j : ℕ, y = (fun _ : ℕ => (1 : ℕ)) j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      X0 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ) := by
  intro y k hy hk hdvd hexp
  obtain ⟨j, hj⟩ := hy
  have hy1 : y = 1 := hj
  subst hy1
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have h4 : (4 : ℕ) ∣ 2 ^ k := by
      have h := pow_dvd_pow 2 hk2
      norm_num at h ⊢
      exact h
    have : (4 : ℕ) ∣ 1 + 1 := dvd_trans h4 hdvd
    omega
  subst hk1
  simp [accelExp_one] at hexp

/-- Control 1b: `hmin` fails at the trivial cycle for every `X0 ≥ 1`,
in particular at the intended `X0 = 2^71`. -/
theorem audit_trivial_hmin_fails {X0 : ℝ} (hX0 : 1 ≤ X0) :
    ¬ ∀ j : ℕ, X0 < (((fun _ : ℕ => (1 : ℕ)) j : ℕ) : ℝ) := by
  intro h
  have h0 := h 0
  simp at h0
  linarith

/-- Control 1c: with `X0 = 1/2` every hypothesis of
`segment_bound_of_cycle` holds at the trivial cycle, so the theorem
is not vacuous; the conclusion is the true bound `1 < 170/27`. -/
theorem audit_trivial_applies :
    ∃ (m : ℕ) (T : ℕ → ℝ),
      0 < m ∧ m = 1 ∧
      (∑ j ∈ range 1, 1 / (((fun _ : ℕ => (1 : ℕ)) j : ℕ) : ℝ))
        < ((97 * (m : ℝ) + 73) / 54) / (1 / 2) := by
  obtain ⟨m, T, hm_pos, hm_eq, -, -, hfull⟩ :=
    segment_bound_of_cycle (K := 1) (x := fun _ : ℕ => (1 : ℕ)) (X0 := 1 / 2)
      le_rfl (fun _ => by decide) (fun _ => by decide)
      (fun _ => accel_one.symm) (fun _ => rfl) (by norm_num)
      (fun _ => by norm_num)
      (audit_trivial_hpred_vacuous (1 / 2))
  refine ⟨m, T, hm_pos, ?_, hfull⟩
  rw [hm_eq]
  exact trivial_cycle_one_block

/-- Control 2a: `accel 5 = 1 ≠ 7` and `accelExp 5 = 4`, so the
`3n-1` cycle `[5, 7]` violates `hstep` at the first step, and
`y = 5, k = 1` is a genuine `hpred` trigger with predecessor `2`
(`hpred` fails for it at any `X0 > 1`, even though `hmin` holds
for `X0 < 5`). -/
theorem audit_accel_five : accelExp 5 = 4 ∧ accel 5 = 1 :=
  ⟨(accel_unique (x := 5) (a := 4) (y := 1)
      (by decide) (by decide) (by decide) (by decide)).1.symm,
   (accel_unique (x := 5) (a := 4) (y := 1)
      (by decide) (by decide) (by decide) (by decide)).2.symm⟩

/-- Control 2b: `accel 17 = 13 ≠ 25`, so the `3n-1` cycle starting
`17 → 25` violates `hstep` at the first step. -/
theorem audit_accel_seventeen : accelExp 17 = 2 ∧ accel 17 = 13 :=
  ⟨(accel_unique (x := 17) (a := 2) (y := 13)
      (by decide) (by decide) (by decide) (by decide)).1.symm,
   (accel_unique (x := 17) (a := 2) (y := 13)
      (by decide) (by decide) (by decide) (by decide)).2.symm⟩

/-- Control 2c: literal `hpred` at `X0 = 4` is FALSE for any sequence
`x` with `x 0 = 5` (trigger `y = 5, k = 1`: `2 ∣ 6`,
`accelExp 5 = 4 ≥ 3`, but `4 + 1 ≰ ((5-1)/2 : ℕ) = 2`). -/
theorem audit_hpred_fails_at_five {x : ℕ → ℕ} (hx0 : x 0 = 5) :
    ¬ ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
        3 ≤ accelExp (accel^[k - 1] y) →
        (4 : ℝ) + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ) := by
  intro h
  have h5 := h 5 1 ⟨0, hx0.symm⟩ le_rfl (by decide) (by
    simp [audit_accel_five.1])
  norm_num at h5
