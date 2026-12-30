/-
Track B, 30 December 2026: block transition, `T`-window interval,
saturation thresholds, and assembly of the `K = q` exclusion /
`m_loc ≥ 93` chain (see `KqChecker.lean` header for the full
statement and the exact cited / unformalized inputs).
-/
import CollatzLean.KqChecker
import CollatzLean.KqDfsCert
import CollatzLean.CycleBlocks
import CollatzLean.CycleSBound
import CollatzLean.Extra5ChainsA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 100000

/-! ## 7. Exact block transition from the dynamics -/

/-- Exact block transition: a block starting at local minimum `b`
of length `k ≥ 1` (run of `k - 1` exponent-`1` steps, then a
terminating step of exponent `≥ 2`, and `2 ^ k ∣ b + 1`) ends at
the next local minimum `b' = accel^[k] b`, and with
`ℓ = accelExp (peak) - 1 ≥ 1`:
`2 ^ (k + ℓ) * b' = 3 ^ k * b + (3 ^ k - 2 ^ k)`, `b'` odd
positive, and `¬ 2 ^ (k + 1) ∣ b + 1` (so `k = v₂ (b + 1)`). -/
theorem block_transition {b k : ℕ} (hbodd : b % 2 = 1) (hbpos : 0 < b)
    (hkpos : 1 ≤ k) (_hdvd : 2 ^ k ∣ b + 1)
    (hrun : ∀ t < k - 1, accelExp (accel^[t] b) = 1)
    (hterm : 2 ≤ accelExp (accel^[k - 1] b)) :
    ∃ ell, 1 ≤ ell ∧ ¬ 2 ^ (k + 1) ∣ b + 1
      ∧ 2 ^ (k + ell) * accel^[k] b = 3 ^ k * b + (3 ^ k - 2 ^ k)
      ∧ (accel^[k] b) % 2 = 1 ∧ 0 < accel^[k] b := by
  set peak := accel^[k - 1] b with hpeak
  obtain ⟨hpeak_odd, hpeak_pos⟩ := accel_iterate_odd_pos hbodd hbpos (k - 1)
  obtain ⟨-, hnext_odd, hnext_pos, hstep_eq⟩ :=
    accel_spec hpeak_odd hpeak_pos
  have hnext_eq : accel^[k] b = accel peak := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [Function.iterate_succ_apply']
  set ell := accelExp peak - 1 with hell
  have hell_pos : 1 ≤ ell := by omega
  have hexp_eq : accelExp peak = ell + 1 := by omega
  have hclosed : 2 ^ (k - 1) * (peak + 1) = 3 ^ (k - 1) * (b + 1) :=
    accel_run_closed_form hbodd hbpos (k - 1) hrun
  have hndvd : ¬ 2 ^ (k + 1) ∣ b + 1 := by
    intro hdvd2
    obtain ⟨t, ht⟩ := hdvd2
    have hpow : (2 : ℕ) ^ (k + 1) = 4 * 2 ^ (k - 1) := by
      have h1 : (2 : ℕ) ^ ((k - 1) + 2) = 4 * 2 ^ (k - 1) := by
        rw [pow_add]; norm_num; ring
      have h2 : k + 1 = (k - 1) + 2 := by omega
      rw [h2]; exact h1
    have hpeak1 : peak + 1 = 4 * (3 ^ (k - 1) * t) := by
      apply Nat.eq_of_mul_eq_mul_left
        (show 0 < 2 ^ (k - 1) by positivity)
      calc 2 ^ (k - 1) * (peak + 1) = 3 ^ (k - 1) * (b + 1) := hclosed
        _ = 3 ^ (k - 1) * (2 ^ (k + 1) * t) := by rw [ht]
        _ = 2 ^ (k - 1) * (4 * (3 ^ (k - 1) * t)) := by
            rw [hpow]; ring
    have hpeak_mod4 : peak % 4 = 3 := by omega
    have hexp1 : accelExp peak = 1 :=
      (accelExp_eq_one_iff hpeak_odd hpeak_pos).mpr hpeak_mod4
    omega
  have h32 : (2 : ℕ) ^ k ≤ 3 ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have heq : 2 ^ (k + ell) * accel^[k] b
      = 3 ^ k * b + (3 ^ k - 2 ^ k) := by
    have hmain : 2 ^ (k + ell) * accel^[k] b + 2 ^ k
        = 3 ^ k * (b + 1) := by
      have hpow2k : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
        have h1 : (2 : ℕ) ^ ((k - 1) + 1) = 2 * 2 ^ (k - 1) := by
          rw [pow_succ']
        have h2 : k = (k - 1) + 1 := by omega
        rw [h2]; exact h1
      have hpow3k : (3 : ℕ) ^ k = 3 * 3 ^ (k - 1) := by
        have h1 : (3 : ℕ) ^ ((k - 1) + 1) = 3 * 3 ^ (k - 1) := by
          rw [pow_succ']
        have h2 : k = (k - 1) + 1 := by omega
        rw [h2]; exact h1
      calc 2 ^ (k + ell) * accel^[k] b + 2 ^ k
          = 2 ^ (k - 1) * (2 ^ (ell + 1) * accel peak)
            + 2 * 2 ^ (k - 1) := by
            rw [hnext_eq, hpow2k,
              show k + ell = (k - 1) + (ell + 1) from by omega, pow_add]
            ring
        _ = 2 ^ (k - 1) * (3 * peak + 1) + 2 * 2 ^ (k - 1) := by
            rw [← hexp_eq, hstep_eq]
        _ = 3 * (2 ^ (k - 1) * (peak + 1)) := by ring
        _ = 3 * (3 ^ (k - 1) * (b + 1)) := by rw [hclosed]
        _ = 3 ^ k * (b + 1) := by rw [hpow3k]; ring
    have hexpand : 3 ^ k * (b + 1) = 3 ^ k * b + 3 ^ k := by ring
    omega
  exact ⟨ell, hell_pos, hndvd, heq, hnext_eq ▸ hnext_odd,
    hnext_eq ▸ hnext_pos⟩

/-! ## 8. Block reciprocal bounds and the `T`-window interval -/

/-- Exact reciprocal bounds for one block:
`f (k) / (b + 1) < T ≤ f (k) / b` where
`T = ∑ t < k, 1 / accel^[t] b` and `f (k) = 3 * (1 - (2/3) ^ k)`. -/
theorem block_T_bounds {b k : ℕ} (hbodd : b % 2 = 1) (hbpos : 0 < b)
    (hkpos : 1 ≤ k)
    (hrun : ∀ t < k - 1, accelExp (accel^[t] b) = 1) :
    (3 * (1 - (2 / 3 : ℝ) ^ k)) / ((b : ℝ) + 1)
        < ∑ t ∈ range k, 1 / ((accel^[t] b : ℕ) : ℝ)
      ∧ (∑ t ∈ range k, 1 / ((accel^[t] b : ℕ) : ℝ))
        ≤ (3 * (1 - (2 / 3 : ℝ) ^ k)) / (b : ℝ) := by
  have hgeom : ∑ t ∈ range k, (2 / 3 : ℝ) ^ t
      = 3 * (1 - (2 / 3 : ℝ) ^ k) := by
    rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
    field_simp
    ring
  have hterm : ∀ t < k,
      (2 / 3 : ℝ) ^ t / ((b : ℝ) + 1)
          < 1 / ((accel^[t] b : ℕ) : ℝ)
        ∧ 1 / ((accel^[t] b : ℕ) : ℝ) ≤ (2 / 3 : ℝ) ^ t / (b : ℝ) := by
    intro t ht
    obtain ⟨hodd, hpos⟩ := accel_iterate_odd_pos hbodd hbpos t
    have hclosed_nat : 2 ^ t * (accel^[t] b + 1) = 3 ^ t * (b + 1) :=
      accel_run_closed_form hbodd hbpos t
        (fun i hi => hrun i (by omega))
    have hclosed : ((accel^[t] b : ℕ) : ℝ) + 1
        = (3 / 2 : ℝ) ^ t * ((b : ℝ) + 1) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) hclosed_nat
      push_cast at h
      rw [div_pow]
      field_simp
      linarith [h]
    have hprod : (2 / 3 : ℝ) ^ t * (3 / 2 : ℝ) ^ t = 1 := by
      rw [← mul_pow]
      norm_num
    have hA : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ t :=
      one_le_pow₀ (by norm_num)
    have haccel_pos : (0 : ℝ) < ((accel^[t] b : ℕ) : ℝ) := by
      exact_mod_cast hpos
    constructor
    · rw [div_lt_div_iff₀ (by positivity) haccel_pos]
      calc (2 / 3 : ℝ) ^ t * ((accel^[t] b : ℕ) : ℝ)
          < (2 / 3 : ℝ) ^ t * ((3 / 2 : ℝ) ^ t * ((b : ℝ) + 1)) := by
            apply mul_lt_mul_of_pos_left _ (by positivity)
            linarith [hclosed]
        _ = ((b : ℝ) + 1) := by
            calc (2 / 3 : ℝ) ^ t * ((3 / 2 : ℝ) ^ t * ((b : ℝ) + 1))
                = ((2 / 3 : ℝ) ^ t * (3 / 2 : ℝ) ^ t) * ((b : ℝ) + 1) := by
                  ring
              _ = (b : ℝ) + 1 := by rw [hprod]; ring
        _ = 1 * ((b : ℝ) + 1) := by ring
    · rw [div_le_div_iff₀ haccel_pos (by exact_mod_cast hbpos)]
      calc (1 : ℝ) * (b : ℝ) = (b : ℝ) := by ring
        _ = ((2 / 3 : ℝ) ^ t * (3 / 2 : ℝ) ^ t) * (b : ℝ) := by
            rw [hprod]; ring
        _ = (2 / 3 : ℝ) ^ t * ((3 / 2 : ℝ) ^ t * (b : ℝ)) := by ring
        _ ≤ (2 / 3 : ℝ) ^ t * ((accel^[t] b : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [hclosed, hA]
  constructor
  · calc (3 * (1 - (2 / 3 : ℝ) ^ k)) / ((b : ℝ) + 1)
        = ∑ t ∈ range k, (2 / 3 : ℝ) ^ t / ((b : ℝ) + 1) := by
          rw [← hgeom, Finset.sum_div]
      _ < ∑ t ∈ range k, 1 / ((accel^[t] b : ℕ) : ℝ) := by
          apply Finset.sum_lt_sum
          · intro t ht
            exact (hterm t (Finset.mem_range.mp ht)).1.le
          · exact ⟨0, Finset.mem_range.mpr hkpos,
              (hterm 0 hkpos).1⟩
  · calc (∑ t ∈ range k, 1 / ((accel^[t] b : ℕ) : ℝ))
        ≤ ∑ t ∈ range k, (2 / 3 : ℝ) ^ t / (b : ℝ) := by
          apply Finset.sum_le_sum
          intro t ht
          exact (hterm t (Finset.mem_range.mp ht)).2
      _ = (3 * (1 - (2 / 3 : ℝ) ^ k)) / (b : ℝ) := by
          rw [← hgeom, Finset.sum_div]


/-- From the `T`-window (explicit hypothesis; paper derivation
modulo the cited `X₀ = 2 ^ 71` is not formalized here) and the
block reciprocal bounds, the integer interval
`kqLoB k ≤ b ≤ kqHiB k` consumed by the checker. -/
theorem loB_hiB_of_Twindow {b k : ℕ} {T : ℝ} (hbpos : 0 < b)
    (hkpos : 1 ≤ k)
    (hTb : (3 * (1 - (2 / 3 : ℝ) ^ k)) / ((b : ℝ) + 1) < T
      ∧ T ≤ (3 * (1 - (2 / 3 : ℝ) ^ k)) / (b : ℝ))
    (hTwin : 48839 / 100000 / (2 : ℝ) ^ 71 ≤ T
      ∧ T ≤ 63049 / 100000 / (2 : ℝ) ^ 71) :
    kqLoB k ≤ b ∧ b ≤ kqHiB k := by
  set f : ℝ := 3 * (1 - (2 / 3 : ℝ) ^ k) with hf
  have hf_ge : (1 : ℝ) ≤ f := by
    have h1 : (2 / 3 : ℝ) ^ k ≤ 2 / 3 := by
      calc (2 / 3 : ℝ) ^ k ≤ (2 / 3 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hkpos
        _ = 2 / 3 := by norm_num
    rw [hf]; linarith
  have hf_le : f ≤ 3 := by
    have h1 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ k := by positivity
    rw [hf]; linarith
  have hf_pos : (0 : ℝ) < f := by linarith
  -- `f * 3 ^ k = 3 * (3 ^ k - 2 ^ k)` over the reals.
  have hf_eq : f * (3 : ℝ) ^ k = 3 * ((3 : ℝ) ^ k - (2 : ℝ) ^ k) := by
    rw [hf, div_pow]
    field_simp
  have hX0 : (0 : ℝ) < (2 : ℝ) ^ 71 := by positivity
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
  -- Key real inequalities.
  have hkey_lo : f * (100000 * (2 : ℝ) ^ 71) < 63049 * ((b : ℝ) + 1) := by
    have h1 : f / ((b : ℝ) + 1) < 63049 / 100000 / (2 : ℝ) ^ 71 :=
      lt_of_lt_of_le hTb.1 hTwin.2
    rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    linarith [h1]
  have hkey_hi : 48839 * (b : ℝ) ≤ f * (100000 * (2 : ℝ) ^ 71) := by
    have h1 : 48839 / 100000 / (2 : ℝ) ^ 71 ≤ f / (b : ℝ) :=
      le_trans hTwin.1 hTb.2
    rw [div_div, div_le_div_iff₀ (by positivity) hbR] at h1
    linarith [h1]
  constructor
  · -- `kqLoB k = max kqGlo (term) ≤ b`
    apply max_le
    · -- `kqGlo ≤ b` from `1 / (b + 1) < T ≤ 63049 / 100000 / 2 ^ 71`
      have h1 : (1 : ℝ) / ((b : ℝ) + 1) < 63049 / 100000 / (2 : ℝ) ^ 71 := by
        calc (1 : ℝ) / ((b : ℝ) + 1) ≤ f / ((b : ℝ) + 1) := by
              apply div_le_div_of_nonneg_right hf_ge (by positivity)
          _ < T := hTb.1
          _ ≤ 63049 / 100000 / (2 : ℝ) ^ 71 := hTwin.2
      rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)] at h1
      have hGlo : (kqGlo : ℝ) * 63049 ≤ 100000 * (2 : ℝ) ^ 71 := by
        unfold kqGlo; norm_num
      have h2 : (kqGlo : ℝ) < (b : ℝ) + 1 := by nlinarith [h1, hGlo]
      have h3 : kqGlo < b + 1 := by exact_mod_cast h2
      omega
    · -- `term < b + 1` by exact division
      have hden_pos : 0 < 63049 * 3 ^ k := by positivity
      apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul hden_pos]
      -- Cast the real key inequality, multiplied by `3 ^ k`.
      have hreal : ((3 ^ k - 2 ^ k : ℕ) : ℝ)
            * 708354972430446782054400000
          < ((b + 1 : ℕ) : ℝ) * ((63049 * 3 ^ k : ℕ) : ℝ) := by
        have h32 : (2 : ℕ) ^ k ≤ 3 ^ k :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have hcast : ((3 ^ k - 2 ^ k : ℕ) : ℝ)
            = (3 : ℝ) ^ k - (2 : ℝ) ^ k := by
          rw [Nat.cast_sub h32]; push_cast; ring
        rw [hcast]
        push_cast
        have hC : (708354972430446782054400000 : ℝ)
            = 300000 * (2 : ℝ) ^ 71 := by norm_num
        rw [hC]
        have hmul := mul_lt_mul_of_pos_right hkey_lo
          (show (0 : ℝ) < (3 : ℝ) ^ k by positivity)
        nlinarith [hmul, hf_eq]
      exact_mod_cast hreal
  · -- `b ≤ kqHiB k = min kqGhi (term)`
    apply le_min
    · -- `b ≤ kqGhi` from `48839 / 100000 / 2 ^ 71 ≤ T ≤ 3 / b`
      have h1 : 48839 / 100000 / (2 : ℝ) ^ 71 ≤ 3 / (b : ℝ) := by
        calc 48839 / 100000 / (2 : ℝ) ^ 71 ≤ T := hTwin.1
          _ ≤ f / (b : ℝ) := hTb.2
          _ ≤ 3 / (b : ℝ) :=
              div_le_div_of_nonneg_right hf_le hbR.le
      rw [div_div, div_le_div_iff₀ (by positivity) hbR] at h1
      have hGhi : 300000 * (2 : ℝ) ^ 71 ≤ (kqGhi : ℝ) * 48839 := by
        unfold kqGhi; norm_num
      have h2 : (b : ℝ) ≤ kqGhi := by nlinarith [h1, hGhi]
      exact_mod_cast h2
    · -- `b ≤ term` by exact division
      have hden_pos : 0 < 48839 * 3 ^ k := by positivity
      rw [Nat.le_div_iff_mul_le hden_pos]
      have hreal : ((b : ℕ) : ℝ) * ((48839 * 3 ^ k : ℕ) : ℝ)
          ≤ ((3 ^ k - 2 ^ k : ℕ) : ℝ)
            * 708354972430446782054400000 := by
        have h32 : (2 : ℕ) ^ k ≤ 3 ^ k :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) k
        have hcast : ((3 ^ k - 2 ^ k : ℕ) : ℝ)
            = (3 : ℝ) ^ k - (2 : ℝ) ^ k := by
          rw [Nat.cast_sub h32]; push_cast; ring
        rw [hcast]
        push_cast
        have hC : (708354972430446782054400000 : ℝ)
            = 300000 * (2 : ℝ) ^ 71 := by norm_num
        rw [hC]
        have hmul := mul_le_mul_of_nonneg_right hkey_hi
          (show (0 : ℝ) ≤ (3 : ℝ) ^ k by positivity)
        nlinarith [hmul, hf_eq]
      exact_mod_cast hreal


/-! ## 9. Saturation thresholds from the counting lemma -/

/-- Exact rational saturation checks at `m_loc = 92`, `K = q`:
`(377/5) * G₂ ≤ q` and `(239/2) * G₃ ≤ q`, where
`G_r = countingGR (317/200) 92 r`.  These are the decimal brackets
`377/5 = 75.4 < 𝒯₂ ≈ 75.437`, `239/2 = 119.5 < 𝒯₃ ≈ 119.567`. -/
theorem saturation_check1 :
    (377 / 5 : ℝ) * countingGR (317 / 200) 92 2 ≤ plateauK0 := by
  have hq : (377 / 5 : ℚ) * countingG (317 / 200) 92 2 ≤ plateauK0 := by
    unfold countingG
    rw [geomPhi_eq (by norm_num : (317 / 200 : ℚ) ≠ 1)]
    norm_num [plateauK0]
  have hr : ((377 / 5 * countingG (317 / 200) 92 2 : ℚ) : ℝ)
      ≤ ((plateauK0 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hr
  rw [cast_countingGR]
  exact hr

theorem saturation_check2 :
    (239 / 2 : ℝ) * countingGR (317 / 200) 92 3 ≤ plateauK0 := by
  have hq : (239 / 2 : ℚ) * countingG (317 / 200) 92 3 ≤ plateauK0 := by
    unfold countingG
    rw [geomPhi_eq (by norm_num : (317 / 200 : ℚ) ≠ 1)]
    norm_num [plateauK0]
  have hr : ((239 / 2 * countingG (317 / 200) 92 3 : ℚ) : ℝ)
      ≤ ((plateauK0 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hr
  rw [cast_countingGR]
  exact hr

/-- Counting: at `m_loc = 92`, `K = q`, fewer than `r` blocks can
have `log₂ (n i + 1) < e` whenever `e * G_r ≤ q`.  (Same argument
as `hcount_x` in `S_le_sBound91_of_blocks`.) -/
theorem counting_card_lt {n k : ℕ → ℕ}
    (hdvd : ∀ i < 92, 2 ^ (k i) ∣ n i + 1)
    (hsum_k : ∑ i ∈ range 92, k i = plateauK0)
    (hgrowth : ∀ i < 92, Real.logb 2 ((n ((i + 1) % 92) : ℝ) + 1)
      ≤ 317 / 200 * Real.logb 2 ((n i : ℝ) + 1))
    {e : ℝ} {r : ℕ} (hr : 1 ≤ r) (hr92 : r ≤ 92)
    (he : e * countingGR (317 / 200) 92 r ≤ plateauK0) :
    (Finset.univ.filter
      (fun i : Fin 92 => Real.logb 2 ((n i.val : ℝ) + 1) < e)).card < r := by
  set x : Fin 92 → ℝ := fun i => Real.logb 2 ((n i.val : ℝ) + 1) with hx
  have hx_nonneg : ∀ i, 0 ≤ x i := by
    intro i
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ n i.val := by positivity
    linarith
  have hKsum : (plateauK0 : ℝ) ≤ ∑ i, x i := by
    have h := sum_run_length_le_sum_logb (fun i : Fin 92 => n i.val)
      (fun i : Fin 92 => k i.val) (fun i => hdvd i.val i.isLt)
    rw [Fin.sum_univ_eq_sum_range k 92, hsum_k] at h
    exact h
  have hgrowthF : ∀ i : Fin 92, x (i + 1) ≤ 317 / 200 * x i := by
    intro i
    have hval : (i + 1).val = (i.val + 1) % 92 := by
      simp [Fin.add_def]
    show Real.logb 2 ((n (i + 1).val : ℝ) + 1)
      ≤ 317 / 200 * Real.logb 2 ((n i.val : ℝ) + 1)
    rw [hval]
    exact hgrowth i.val i.isLt
  by_contra hcon
  push Not at hcon
  have hB : (Finset.univ.filter
      (fun i : Fin 92 => Real.logb 2 ((n i.val : ℝ) + 1) < e)).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨b, hbB, hbmax⟩ := Finset.exists_max_image
    (Finset.univ.filter
      (fun i : Fin 92 => Real.logb 2 ((n i.val : ℝ) + 1) < e)) x hB
  rw [Finset.mem_filter] at hbB
  have hsmall : r ≤ (Finset.univ.filter (fun i => x i ≤ x b)).card := by
    apply le_trans hcon
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hbmax i (Finset.mem_filter.mpr hi)⟩
  have hbound := cyclic_counting_le (D := 317 / 200) (s := x b)
    (by norm_num) (hx_nonneg b) r 92 hr hr92 x hgrowthF hsmall
  have hG : 0 < countingGR (317 / 200) 92 r :=
    countingGR_pos (by norm_num) hr
  have hlt : x b * countingGR (317 / 200) 92 r
      < e * countingGR (317 / 200) 92 r :=
    mul_lt_mul_of_pos_right hbB.2 hG
  linarith [hbound, hlt, he, hKsum]

/-- `(b + 1) ^ 5 ≠ 2 ^ 377`: the 2-adic valuation of the left side
is a multiple of `5`, that of the right side is `377`. -/
theorem pow_five_ne (b : ℕ) : (b + 1) ^ 5 ≠ 2 ^ 377 := by
  intro hEq
  have h1 : ((b + 1) ^ 5).factorization 2
      = 5 * ((b + 1).factorization 2) := by
    simp [Nat.factorization_pow]
  have h2 : (2 ^ 377).factorization 2 = 377 :=
    Nat.factorization_pow_self Nat.prime_two
  rw [hEq, h2] at h1
  omega

theorem pow_two_ne (b : ℕ) : (b + 1) ^ 2 ≠ 2 ^ 239 := by
  intro hEq
  have h1 : ((b + 1) ^ 2).factorization 2
      = 2 * ((b + 1).factorization 2) := by
    simp [Nat.factorization_pow]
  have h2 : (2 ^ 239).factorization 2 = 239 :=
    Nat.factorization_pow_self Nat.prime_two
  rw [hEq, h2] at h1
  omega

/-- From `(b + 1) ^ 5 ≤ 2 ^ 377` (hence `<`, by `pow_five_ne`),
`log₂ (b + 1) < 377 / 5`. -/
theorem logb_lt_of_pow_five_le {b : ℕ} (h : (b + 1) ^ 5 ≤ 2 ^ 377) :
    Real.logb 2 ((b : ℝ) + 1) < 377 / 5 := by
  have hlt : (b + 1) ^ 5 < 2 ^ 377 :=
    lt_of_le_of_ne h (pow_five_ne b)
  have hltR : ((b : ℝ) + 1) ^ 5 < (2 : ℝ) ^ 377 := by
    have hcast : (((b + 1) ^ 5 : ℕ) : ℝ) < ((2 ^ 377 : ℕ) : ℝ) := by
      exact_mod_cast hlt
    push_cast at hcast
    linarith [hcast]
  have hlog : Real.logb 2 (((b : ℝ) + 1) ^ 5)
      < Real.logb 2 ((2 : ℝ) ^ 377) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hltR
  rw [Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  push_cast at hlog
  linarith

theorem logb_lt_of_pow_two_le {b : ℕ} (h : (b + 1) ^ 2 ≤ 2 ^ 239) :
    Real.logb 2 ((b : ℝ) + 1) < 239 / 2 := by
  have hlt : (b + 1) ^ 2 < 2 ^ 239 :=
    lt_of_le_of_ne h (pow_two_ne b)
  have hltR : ((b : ℝ) + 1) ^ 2 < (2 : ℝ) ^ 239 := by
    have hcast : (((b + 1) ^ 2 : ℕ) : ℝ) < ((2 ^ 239 : ℕ) : ℝ) := by
      exact_mod_cast hlt
    push_cast at hcast
    linarith [hcast]
  have hlog : Real.logb 2 (((b : ℝ) + 1) ^ 2)
      < Real.logb 2 ((2 : ℝ) ^ 239) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hltR
  rw [Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  push_cast at hlog
  linarith


/-! ## 10. Assembly: `K = q` excluded at `m_loc = 92`, and
`m_loc ≥ 93` modulo cited inputs -/

/-- Block data at `m_loc = 92` with `K = q` and the `T`-window at
a smallest block is contradictory.  The block hypotheses are
exactly the output of `cycle_blocks_exist` at `m = 92`; the
`T`-window is the explicit hypothesis discussed in the header
(paper derivation modulo the cited `X₀ = 2 ^ 71`, not formalized
here). -/
theorem m92_Kq_false_of_blocks {K : ℕ} {n k : ℕ → ℕ} {T : ℕ → ℝ}
    (hn_pos : ∀ i < 92, 0 < n i)
    (hn_odd : ∀ i < 92, (n i) % 2 = 1)
    (hk_pos : ∀ i < 92, 1 ≤ k i)
    (hdvd : ∀ i < 92, 2 ^ (k i) ∣ n i + 1)
    (hsum_k : ∑ i ∈ range 92, k i = K)
    (hgrowth : ∀ i < 92, Real.logb 2 ((n ((i + 1) % 92) : ℝ) + 1)
      ≤ 317 / 200 * Real.logb 2 ((n i : ℝ) + 1))
    (hnext : ∀ i < 92, n ((i + 1) % 92) = accel^[k i] (n i))
    (hrun : ∀ i < 92, ∀ t < k i - 1, accelExp (accel^[t] (n i)) = 1)
    (hterm : ∀ i < 92, 2 ≤ accelExp (accel^[k i - 1] (n i)))
    (hTdef : ∀ i < 92, T i
      = ∑ t ∈ range (k i), 1 / ((accel^[t] (n i) : ℕ) : ℝ))
    (hKq : K = plateauK0)
    (hTwin : ∃ i0, i0 < 92 ∧ (∀ i < 92, n i0 ≤ n i)
      ∧ 48839 / 100000 / (2 : ℝ) ^ 71 ≤ T i0
      ∧ T i0 ≤ 63049 / 100000 / (2 : ℝ) ^ 71) :
    False := by
  obtain ⟨i0, hi0, -, hTwin_lo, hTwin_hi⟩ := hTwin
  set i1 := (i0 + 1) % 92 with hi1_def
  set i2 := (i0 + 2) % 92 with hi2_def
  have hi1 : i1 < 92 := Nat.mod_lt _ (by norm_num)
  have hi2 : i2 < 92 := Nat.mod_lt _ (by norm_num)
  have hi1_succ : (i1 + 1) % 92 = i2 := by
    rw [hi1_def, hi2_def]; omega
  -- Block transitions at `i0` and `i1`.
  obtain ⟨ell0, -, hndvd0, heq0, hb1odd, hb1pos⟩ :=
    block_transition (hn_odd i0 hi0) (hn_pos i0 hi0) (hk_pos i0 hi0)
      (hdvd i0 hi0) (hrun i0 hi0) (hterm i0 hi0)
  rw [← hnext i0 hi0] at heq0 hb1odd hb1pos
  obtain ⟨ell1, -, hndvd1, heq1, hb2odd, hb2pos⟩ :=
    block_transition (hn_odd i1 hi1) (hn_pos i1 hi1) (hk_pos i1 hi1)
      (hdvd i1 hi1) (hrun i1 hi1) (hterm i1 hi1)
  rw [← hnext i1 hi1, hi1_succ] at heq1 hb2odd hb2pos
  -- `T`-window interval for `b₀ = n i0`.
  have hTb := block_T_bounds (hn_odd i0 hi0) (hn_pos i0 hi0)
    (hk_pos i0 hi0) (hrun i0 hi0)
  rw [← hTdef i0 hi0] at hTb
  obtain ⟨hloB, hhiB⟩ := loB_hiB_of_Twindow (hn_pos i0 hi0)
    (hk_pos i0 hi0) hTb ⟨hTwin_lo, hTwin_hi⟩
  -- `x₀ = log₂ (b₀ + 1) ≤ 74`, `x₁ ≤ (317/200) * 74 < 239 / 2`.
  have hb0_lt : n i0 < 2 ^ 74 := by
    have h1 : n i0 ≤ kqGhi := le_trans hhiB (kqHiB_le_ghi _)
    have h2 : kqGhi < 2 ^ 74 := by unfold kqGhi; decide +kernel
    omega
  have hx0 : Real.logb 2 ((n i0 : ℝ) + 1) ≤ 74 := by
    have h1 : (n i0 : ℝ) + 1 ≤ (2 : ℝ) ^ 74 := by
      have hcast : ((n i0 + 1 : ℕ) : ℝ) ≤ ((2 ^ 74 : ℕ) : ℝ) := by
        exact_mod_cast hb0_lt
      push_cast at hcast
      linarith [hcast]
    calc Real.logb 2 ((n i0 : ℝ) + 1)
        ≤ Real.logb 2 ((2 : ℝ) ^ 74) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = 74 := by
          rw [Real.logb_pow,
            Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          norm_num
  have hx1_growth : Real.logb 2 ((n i1 : ℝ) + 1) < 239 / 2 := by
    have hg := hgrowth i0 hi0
    rw [← hi1_def] at hg
    linarith [hg, hx0]
  -- Saturation thresholds for `b₁ = n i1`, `b₂ = n i2`.
  have hsum_q : ∑ i ∈ range 92, k i = plateauK0 := by
    rw [hsum_k, hKq]
  have hthr1_pow : 2 ^ 377 < (n i1 + 1) ^ 5 := by
    by_contra hcon
    push Not at hcon
    have hx1 : Real.logb 2 ((n i1 : ℝ) + 1) < 377 / 5 :=
      logb_lt_of_pow_five_le hcon
    have hcard := counting_card_lt hdvd hsum_q hgrowth
      (e := 377 / 5) (r := 2) (by norm_num) (by norm_num)
      saturation_check1
    have hsub : ({⟨i0, hi0⟩, ⟨i1, hi1⟩} : Finset (Fin 92))
        ⊆ Finset.univ.filter
          (fun i : Fin 92 => Real.logb 2 ((n i.val : ℝ) + 1) < 377 / 5) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_filter]
      rcases hq with rfl | rfl
      · exact ⟨Finset.mem_univ _, by linarith [hx0]⟩
      · exact ⟨Finset.mem_univ _, hx1⟩
    have hcard2 : 2 ≤ (Finset.univ.filter
        (fun i : Fin 92 =>
          Real.logb 2 ((n i.val : ℝ) + 1) < 377 / 5)).card := by
      calc 2 = ({⟨i0, hi0⟩, ⟨i1, hi1⟩} : Finset (Fin 92)).card := by
            rw [Finset.card_pair]
            intro hEq
            have : i0 = i1 := by
              have := congrArg Fin.val hEq
              simpa using this
            omega
        _ ≤ _ := Finset.card_le_card hsub
    omega
  have hthr2_pow : 2 ^ 239 < (n i2 + 1) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hx2 : Real.logb 2 ((n i2 : ℝ) + 1) < 239 / 2 :=
      logb_lt_of_pow_two_le hcon
    have hcard := counting_card_lt hdvd hsum_q hgrowth
      (e := 239 / 2) (r := 3) (by norm_num) (by norm_num)
      saturation_check2
    have hsub : ({⟨i0, hi0⟩, ⟨i1, hi1⟩, ⟨i2, hi2⟩} : Finset (Fin 92))
        ⊆ Finset.univ.filter
          (fun i : Fin 92 => Real.logb 2 ((n i.val : ℝ) + 1) < 239 / 2) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_filter]
      rcases hq with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, by linarith [hx0]⟩
      · exact ⟨Finset.mem_univ _, hx1_growth⟩
      · exact ⟨Finset.mem_univ _, hx2⟩
    have hcard3 : 3 ≤ (Finset.univ.filter
        (fun i : Fin 92 =>
          Real.logb 2 ((n i.val : ℝ) + 1) < 239 / 2)).card := by
      have hne01 : (⟨i0, hi0⟩ : Fin 92) ≠ ⟨i1, hi1⟩ := by
        intro hEq
        have : i0 = i1 := by
          have := congrArg Fin.val hEq
          simpa using this
        omega
      have hne02 : (⟨i0, hi0⟩ : Fin 92) ≠ ⟨i2, hi2⟩ := by
        intro hEq
        have : i0 = i2 := by
          have := congrArg Fin.val hEq
          simpa using this
        omega
      have hne12 : (⟨i1, hi1⟩ : Fin 92) ≠ ⟨i2, hi2⟩ := by
        intro hEq
        have : i1 = i2 := by
          have := congrArg Fin.val hEq
          simpa using this
        omega
      calc 3 = ({⟨i0, hi0⟩, ⟨i1, hi1⟩, ⟨i2, hi2⟩}
            : Finset (Fin 92)).card := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
            simp [hne01, hne02]
        _ ≤ _ := Finset.card_le_card hsub
    omega
  -- Linear threshold form.
  have hthr1 : kqC1 < n i1 + 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : (n i1 + 1) ^ 5 ≤ kqC1 ^ 5 :=
      pow_le_pow_left₀ (by omega) hcon 5
    have h2 := kqC1_pow_le
    omega
  have hthr2 : kqC2 < n i2 + 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : (n i2 + 1) ^ 2 ≤ kqC2 ^ 2 :=
      pow_le_pow_left₀ (by omega) hcon 2
    have h2 := kqC2_pow_le
    omega
  -- Assemble feasible data and apply the DFS.
  let d : KqData :=
    { b0 := n i0, b1 := n i1, b2 := n i2
      k0 := k i0, ell0 := ell0, k1 := k i1, ell1 := ell1
      hk0 := ⟨hdvd i0 hi0, hndvd0⟩
      heq0 := heq0
      hb1odd := hb1odd
      hb1pos := hb1pos
      hk1 := ⟨hdvd i1 hi1, hndvd1⟩
      heq1 := heq1
      hb2odd := hb2odd
      hb2pos := hb2pos
      hwin := ⟨hloB, hhiB⟩
      hthr1 := hthr1
      hthr2 := hthr2 }
  exact kqIter_sound d 40442 [(1, 1)] kqIter_true
    (by simp)
    ⟨(1, 1), by simp, by
      show n i0 % 2 ^ 1 = 1
      simpa using hn_odd i0 hi0⟩

/-- `93 ≤ m_loc` modulo exactly: (i) the cited inputs of
`m_loc_ge_92_of_cited_inputs` (Simons–de Weger opening and
upper-bound formula for `m_loc ≤ 91`, `hmin`/`hpred` at `2 ^ 71`);
(ii) `hKq92`: `m_loc = 92 → K = q` (paper, 29.12 20:00, modulo
the cited `X₀ = 2 ^ 71`, the cited upper bound, and the segment
bound; not formalized here); (iii) `hTwin92`: the `T`-window at a
smallest block when `m_loc = 92` (paper, modulo the cited `X₀`;
not formalized here).

`hTwin92` is stated only for block presentations tied to the
actual cycle `x`, matching the paper derivation (architecture
audit, 30.12.2026, finding 1): its antecedents include
`hn_mem : ∀ i < 92, ∃ j, n i = x j` (every block start is a cycle
value), `hsum_T : ∑ i ∈ range 92, T i = ∑ j ∈ range K, 1 / (x j)`
(the `S`-identity the paper's window derivation uses), and
`K = plateauK0` (the window is derived under `m_loc = 92` and
`K = q`).  An earlier version quantified over all presentations
satisfying the dynamical conditions alone, with no tie to `x`;
that was stronger than the paper input and could have made this
theorem inapplicable at `m_loc = 92` if some unrelated
presentation violated the window.  The presentation returned by
`cycle_blocks_exist` satisfies all three antecedents, so the
weakened hypothesis still suffices and the conclusion is
unchanged.  This is not a proof of the Collatz conjecture. -/
theorem m_loc_ge_93_of_cited {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hopening : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        ≤ 91 → 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        ≤ 91 → (K : ℝ)
        < 14784 / 10000
          * ((filter (fun j => 2 ≤ accelExp (x j)) (range K)).card : ℝ)
          * (Real.logb 2 3)
            ^ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card)
    (hKq92 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        = 92 → K = plateauK0)
    (hTwin92 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        = 92 → ∀ (n k : ℕ → ℕ) (T : ℕ → ℝ),
        (∀ i < 92, 0 < n i) → (∀ i < 92, (n i) % 2 = 1) →
        (∀ i < 92, 1 ≤ k i) → (∀ i < 92, 2 ^ (k i) ∣ n i + 1) →
        (∑ i ∈ range 92, k i = K) →
        (∀ i < 92, Real.logb 2 ((n ((i + 1) % 92) : ℝ) + 1)
          ≤ 317 / 200 * Real.logb 2 ((n i : ℝ) + 1)) →
        (∀ i < 92, n ((i + 1) % 92) = accel^[k i] (n i)) →
        (∀ i < 92, ∀ t < k i - 1, accelExp (accel^[t] (n i)) = 1) →
        (∀ i < 92, 2 ≤ accelExp (accel^[k i - 1] (n i))) →
        (∀ i < 92, T i
          = ∑ t ∈ range (k i), 1 / ((accel^[t] (n i) : ℕ) : ℝ)) →
        (∀ i < 92, ∃ j, n i = x j) →
        (∑ i ∈ range 92, T i) = ∑ j ∈ range K, 1 / (x j : ℝ) →
        K = plateauK0 →
        ∃ i0, i0 < 92 ∧ (∀ i < 92, n i0 ≤ n i)
          ∧ 48839 / 100000 / (2 : ℝ) ^ 71 ≤ T i0
          ∧ T i0 ≤ 63049 / 100000 / (2 : ℝ) ^ 71) :
    93 ≤ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card := by
  have h92 := m_loc_ge_92_of_cited_inputs hK x hxodd hxpos hstep
    hperiod hopening hmin hpred hupper
  by_contra hcon
  push Not at hcon
  have hcard : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      = 92 := by omega
  obtain ⟨m, n, k, T, _hm_pos, hm_eq, hn_pos, hn_odd, hk_pos, _hT_le,
    hdvd, hsum_k, hsum_T, hgrowth, hnext, hrun, hterm, hTdef,
    hn_mem⟩ :=
    cycle_blocks_exist hK x hxodd hxpos hstep hperiod
  have hm : m = 92 := by rw [hm_eq, hcard]
  subst hm
  exact m92_Kq_false_of_blocks hn_pos hn_odd hk_pos hdvd hsum_k
    hgrowth hnext hrun hterm hTdef (hKq92 hcard)
    (hTwin92 hcard n k T hn_pos hn_odd hk_pos hdvd hsum_k hgrowth
      hnext hrun hterm hTdef hn_mem hsum_T (hKq92 hcard))

/-- Adversarial control: the trivial cycle has `m_loc = 1`, so it
cannot satisfy the `m_loc = 92` hypothesis; and its block minimum
`b₀ = 1` is far below the `T`-window interval (`kqLoB k ≥ kqGlo > 1`
for every `k`), so the checker data cannot be assembled for it. -/
theorem trivial_cycle_not_kq_data (k : ℕ) : ¬ kqLoB k ≤ 1 := by
  have h1 : kqGlo ≤ kqLoB k := kqGlo_le_loB k
  unfold kqGlo at h1
  omega

#print axioms CollatzFormal.kqStep_spec
#print axioms CollatzFormal.kqPrune_sound
#print axioms CollatzFormal.kqIter_sound
#print axioms CollatzFormal.kqIter_true
#print axioms CollatzFormal.block_transition
#print axioms CollatzFormal.block_T_bounds
#print axioms CollatzFormal.loB_hiB_of_Twindow
#print axioms CollatzFormal.saturation_check1
#print axioms CollatzFormal.saturation_check2
#print axioms CollatzFormal.counting_card_lt
#print axioms CollatzFormal.m92_Kq_false_of_blocks
#print axioms CollatzFormal.m_loc_ge_93_of_cited

end CollatzFormal
