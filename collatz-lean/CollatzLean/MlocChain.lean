/-
Track B, 30 December 2026 (extra session requested by מישאל):
connecting Hercher's segment bound, as wired to an actual cycle in
`Bridge.lean` (`segment_bound_of_blocks`, modulo `hmin`/`hpred`), to
the `m_loc ≥ 92` chain of `ExtraChain.lean` / `CycleSBound.lean` /
`CycleBlocks.lean` / `DeltaEnclosure.lean`.

State before this file: the final assembly
`m91_final_of_cycle_of_plateau_upper` (`DeltaEnclosure.lean`) excluded
`m_loc = 91` modulo exactly two explicit hypotheses, the extra5
plateau `plateauK0 ≤ K` and the cited Simons–de Weger upper-bound
formula.  The plateau itself was only proved on paper (extra5 Part II:
six bootstrap levels at `X0 = 2^71`, each using the segment bound on
the blocks remaining after removing `h` huge blocks ending at a
maximal-`k` block, plus a Farey denominator step), so the segment
bound was not yet connected to the chain in Lean.

What is proved here, with no `sorry` and only the standard axioms:

1. Rational enclosures of `log 2` and `log (3/2)` at scale `10⁻⁴⁶`
   from the atanh series bounds of `DeltaEnclosure.lean`, and two
   generic lemmas turning exact rational checks into
   `pL/qL < log₂ 3` and `log₂ 3 + E < pR/qR` (the form consumed by a
   Farey denominator step at any bootstrap level).

2. One generic extra5 bootstrap level (`bootstrap_S_bound`): for an
   actual accelerated cycle with `m` blocks, a known lower bound
   `Klo ≤ K`, and `1 ≤ h ≤ m`, the reciprocal sum satisfies
   `S < ((97*(m-h)+73)/54)/X0 + 3/2^(E0-1)`, provided
   `E0 + 1 ≤ (200/317)^(h-1) * (Klo/m)`.  The first term is the
   segment bound (`segment_bound_of_blocks`, hence modulo exactly
   `hmin`/`hpred`) applied to the `m-h` blocks after a maximal-`k`
   block; the second bounds the `h` blocks ending at that block,
   which are huge by the backward chain from the cyclic growth bound
   `log₂(n_{i+1}+1) ≤ (317/200) * log₂(n_i+1)`
   (`cycle_blocks_exist`) and `k_max ≥ Klo/m`, `k_max ≤ log₂(n_max+1)`.
   This is extra5 Part II's level step, with a slightly cruder
   negligible-block bound (geometric, `3/2^(E0-1)` in place of the
   exact sum) that still closes the chain below.

3. The Farey step (`denominator_le_of_S_bound`): an `S` bound plus
   the interval `(*)` (`cycle_interval_star`), determinant-1 Farey
   neighbours of `r/s` around `log₂ 3`, and `Klo ≤ K` give `s ≤ K`.
   Combined form: `bootstrap_level`.

4. The six extra5 levels at `m_loc = 91`, `X0 = 2^71` instantiated
   with exact rational certificates (`plateauK0_le_of_opening`):
   from the cited Simons–de Weger opening `700000000000 ≤ K` and
   `hmin`/`hpred` at `X0 = 2^71`, the plateau `plateauK0 ≤ K` now
   follows in Lean.  The plateau hypothesis of
   `m91_final_of_cycle_of_plateau_upper` is thereby discharged; the
   segment bound is genuinely used at every level.  (Our cruder
   level bound gives a smaller first denominator than extra5's exact
   sum, `5750934602875680` in place of `11985484530117643`, but the
   chain rejoins extra5's sequence at the second level and reaches
   the same plateau.)

5. Assemblies: `m91_false_of_opening_upper_min_pred` (a cycle with
   `m_loc = 91` is contradictory modulo the cited opening, the cited
   upper-bound formula, and `hmin`/`hpred` at `2^71`), and
   `m_loc_ge_92_of_cited`, which adds the one remaining unformalized
   piece of extra5 — the exclusion of `m_loc ≤ 90` (41 further
   bootstrap chains, `m_loc = 50..90`, plus opening-vs-upper for
   `m_loc ≤ 49`; not formalized here) — as an explicit hypothesis and
   concludes `92 ≤ m_loc`.

Exact remaining cited / unformalized inputs for `m_loc ≥ 92` after
this file (see also the track report): (i) the Simons–de Weger
opening `K > 7·10¹¹` for `m_loc ≤ 91` (used here as
`700000000000 ≤ K` in the `m_loc = 91` case); (ii) the Simons–de
Weger upper-bound formula `K < 1.4784 * m_loc * (log₂ 3)^m_loc`
(used here at `m_loc = 91`); (iii) `hmin`/`hpred` at `X0 = 2^71`,
i.e. on paper the cited `2^71` verification plus nontriviality of
the cycle (Hercher's Lemma 9 itself is formalized in
`HercherLemma9.lean` and wired in `Bridge.lean`); (iv) the extra5
exclusion of `m_loc ≤ 90`, itself modulo (i), (ii) at each
`m_loc ≤ 90`, and the segment bound.  Nothing here is circular: the
plateau is derived without the upper bound and without assuming
`m_loc ≥ 92`; the trivial cycle satisfies neither `hmin`, nor the
opening, nor `m_loc = 91` (`trivial_cycle_fails_hmin` etc. below).
This is not a proof of the Collatz conjecture, and `m_loc ≥ 92`
remains conditional on the cited inputs above.

Imports: specific modules only, never all of Mathlib.
-/

import CollatzLean.Bridge
import CollatzLean.DeltaEnclosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. Rational enclosures of `log 2`, `log (3/2)` and the
generic Farey-side `δ` checks -/

/-- `log 2` enclosed by explicit rationals of denominator `10^46`,
from the atanh series bounds `log_two_series_bounds`
(width `≈ 1.18·10⁻⁴⁶`; the enclosure here has width `5·10⁻⁴⁶`). -/
theorem log_two_rat_bounds :
    (6931471805599453094172321214581765680755001341 : ℝ) / 10 ^ 46
        ≤ Real.log 2
      ∧ Real.log 2
        ≤ (6931471805599453094172321214581765680755001346 : ℝ)
          / 10 ^ 46 := by
  obtain ⟨hlo, hhi⟩ := log_two_series_bounds
  constructor
  · refine le_trans ?_ hlo
    norm_num [Finset.sum_range_succ]
  · refine le_trans hhi ?_
    norm_num [Finset.sum_range_succ]

/-- `log (3/2)` enclosed by explicit rationals of denominator
`10^46`, from `log_three_half_series_bounds`
(width `≈ 3.07·10⁻⁴⁷`; the enclosure here has width `3·10⁻⁴⁶`). -/
theorem log_three_half_rat_bounds :
    (4054651081081643819780131154643491365719904233 : ℝ) / 10 ^ 46
        ≤ Real.log (3 / 2)
      ∧ Real.log (3 / 2)
        ≤ (4054651081081643819780131154643491365719904236 : ℝ)
          / 10 ^ 46 := by
  obtain ⟨hlo, hhi⟩ := log_three_half_series_bounds
  constructor
  · refine le_trans ?_ hlo
    norm_num [Finset.sum_range_succ]
  · refine le_trans hhi ?_
    norm_num [Finset.sum_range_succ]

/-- Left Farey-side check at any level: if the exact rational
inequality `(a - 1) * (log 2 upper bound) < (log (3/2) lower bound)`
holds, then `a < log₂ 3`.  (Same argument as `delta_left`, with the
rational enclosures above in place of the raw series.) -/
theorem delta_gt_of_rat {a : ℝ} (ha : 1 ≤ a)
    (h : (a - 1)
        * ((6931471805599453094172321214581765680755001346 : ℝ)
          / 10 ^ 46)
      < (4054651081081643819780131154643491365719904233 : ℝ)
          / 10 ^ 46) :
    a < Real.logb 2 3 := by
  obtain ⟨-, hhi2⟩ := log_two_rat_bounds
  obtain ⟨hlo32, -⟩ := log_three_half_rat_bounds
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : (0 : ℝ) ≤ a - 1 := by linarith
  have hmul : (a - 1) * Real.log 2
      ≤ (a - 1)
        * ((6931471805599453094172321214581765680755001346 : ℝ)
          / 10 ^ 46) :=
    mul_le_mul_of_nonneg_left hhi2 hcoeff
  have hlt : (a - 1) * Real.log 2 < Real.log (3 / 2) :=
    lt_of_le_of_lt hmul (lt_of_lt_of_le h hlo32)
  rw [Real.logb, lt_div_iff₀ hlog2pos]
  have hexpand : a * Real.log 2 = (a - 1) * Real.log 2 + Real.log 2 := by
    ring
  linarith [hlt, log_three_eq]

/-- Right Farey-side check at any level: if the exact rational
inequality `(log (3/2) upper bound) < (b - 1 - E) * (log 2 lower
bound)` holds, then `log₂ 3 + E < b`.  (Same argument as
`delta_right`.) -/
theorem delta_add_lt_of_rat {b E : ℝ}
    (h : (4054651081081643819780131154643491365719904236 : ℝ)
          / 10 ^ 46
        < (b - 1 - E)
          * ((6931471805599453094172321214581765680755001341 : ℝ)
            / 10 ^ 46)) :
    Real.logb 2 3 + E < b := by
  obtain ⟨hlo2, -⟩ := log_two_rat_bounds
  obtain ⟨-, hhi32⟩ := log_three_half_rat_bounds
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : (0 : ℝ) ≤ b - 1 - E := by
    by_contra hcon
    push Not at hcon
    have hle : (b - 1 - E)
        * ((6931471805599453094172321214581765680755001341 : ℝ)
          / 10 ^ 46) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcon.le (by positivity)
    have hpos : (0 : ℝ)
        < (4054651081081643819780131154643491365719904236 : ℝ)
          / 10 ^ 46 := by positivity
    linarith
  have hmul : (b - 1 - E)
        * ((6931471805599453094172321214581765680755001341 : ℝ)
          / 10 ^ 46)
      ≤ (b - 1 - E) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlo2 hcoeff
  have hlt : Real.log (3 / 2) < (b - 1 - E) * Real.log 2 :=
    lt_of_le_of_lt hhi32 (lt_of_lt_of_le h hmul)
  suffices hsuff : Real.logb 2 3 < b - E by linarith
  rw [Real.logb, div_lt_iff₀ hlog2pos]
  have hexpand : (b - E) * Real.log 2
      = (b - 1 - E) * Real.log 2 + Real.log 2 := by ring
  linarith [hlt, log_three_eq]

/-! ## 2. One extra5 bootstrap level: the `S` bound -/

/-- One bootstrap level of extra5 Part II, for a general number `m`
of blocks.  Given an actual accelerated cycle with `m` blocks
(`m = m_loc`), a lower bound `Klo ≤ K`, and `1 ≤ h ≤ m`, the
reciprocal sum `S = ∑ j < K, 1 / x j` satisfies

  `S < ((97 * (m - h) + 73) / 54) / X0 + 3 / 2 ^ (E0 - 1)`,

provided `1 ≤ E0` and `E0 + 1 ≤ (200/317) ^ (h - 1) * (Klo / m)`,
modulo exactly the segment bound's external inputs `hmin`/`hpred`
at `X0` (see `Bridge.lean`).

Proof: take a block `i0` of maximal length `k i0`.  Then
`Klo / m ≤ k i0 ≤ log₂ (n i0 + 1)`.  The `h` blocks ending at `i0`
are huge by the backward chain from the cyclic growth bound, so
their reciprocal sums are at most `3 / 2 ^ (E0 + j)` in order and
total at most `3 / 2 ^ (E0 - 1)`; the remaining `m - h` consecutive
blocks are bounded by Hercher's segment bound via
`segment_bound_of_blocks`. -/
theorem bootstrap_S_bound {K m Klo h E0 : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : m = (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card)
    (hKlo : Klo ≤ K) (hh : 1 ≤ h) (hhm : h ≤ m) (hE0 : 1 ≤ E0)
    (hE0bound : (E0 : ℝ) + 1
      ≤ (200 / 317 : ℝ) ^ (h - 1) * ((Klo : ℝ) / m))
    {X0 : ℝ} (hX0 : 0 < X0)
    (hmin : ∀ j, X0 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      X0 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) :
    (∑ j ∈ range K, 1 / (x j : ℝ))
      < ((97 * ((m - h : ℕ) : ℝ) + 73) / 54) / X0
        + 3 / (2 : ℝ) ^ (E0 - 1) := by
  obtain ⟨m', n, k, T, hm_pos, hm_eq, hnpos, hnodd, hk1, hT, hdvd,
    hsum_k, hsum_T, hgrowth, hnext, hrun, hterm, hTdef, hn_mem⟩ :=
    cycle_blocks_exist hK x hxodd hxpos hstep hperiod
  have hmm' : m = m' := by rw [hm, ← hm_eq]
  subst hmm'
  -- A block of maximal length.
  obtain ⟨i0, hi0_mem, hi0_max⟩ :=
    Finset.exists_max_image (range m) k ⟨0, mem_range.mpr hm_pos⟩
  rw [mem_range] at hi0_mem
  have hkmax : ∀ i < m, k i ≤ k i0 :=
    fun i hi => hi0_max i (mem_range.mpr hi)
  -- `Klo / m ≤ k i0`.
  have hK_le : K ≤ m * k i0 := by
    calc K = ∑ i ∈ range m, k i := hsum_k.symm
      _ ≤ ∑ _i ∈ range m, k i0 :=
          sum_le_sum (fun i hi => hkmax i (mem_range.mp hi))
      _ = m * k i0 := by simp [sum_const, card_range]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hKlo_div : (Klo : ℝ) / m ≤ (k i0 : ℝ) := by
    rw [div_le_iff₀ hmR]
    have h1 : (Klo : ℝ) ≤ K := by exact_mod_cast hKlo
    have h2 : (K : ℝ) ≤ m * k i0 := by exact_mod_cast hK_le
    linarith
  -- Logarithmic block size `Xl i = log₂ (n i + 1)`.
  set Xl : ℕ → ℝ := fun i => Real.logb 2 ((n i : ℝ) + 1) with hXl
  have hXl_nonneg : ∀ i < m, 0 ≤ Xl i := by
    intro i hi
    apply Real.logb_nonneg (by norm_num)
    have : (0 : ℝ) ≤ n i := by exact_mod_cast (hnpos i hi).le
    linarith
  -- `k i0 ≤ Xl i0` from `2 ^ k i0 ∣ n i0 + 1`.
  have hk_le_Xl : (k i0 : ℝ) ≤ Xl i0 := by
    have hle : 2 ^ (k i0) ≤ n i0 + 1 :=
      Nat.le_of_dvd (by omega) (hdvd i0 hi0_mem)
    have hlog : Real.logb 2 ((2 : ℝ) ^ (k i0))
        ≤ Real.logb 2 ((n i0 : ℝ) + 1) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have h' : ((2 ^ (k i0) : ℕ) : ℝ) ≤ ((n i0 + 1 : ℕ) : ℝ) := by
        exact_mod_cast hle
      push_cast at h'
      linarith
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one] at hlog
  -- Backward chain: `Xl i0 ≤ (317/200) ^ d * Xl ((i0 + m - d) % m)`.
  have hback : ∀ d, d ≤ m →
      Xl i0 ≤ (317 / 200 : ℝ) ^ d * Xl ((i0 + m - d) % m) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hidx : (i0 + m - 0) % m = i0 := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi0_mem]
      rw [hidx]
      simp
    | succ d ih =>
      intro hd
      have hd' : d ≤ m := by omega
      have hsucc_idx : ((i0 + m - (d + 1)) % m + 1) % m
          = (i0 + m - d) % m := by
        have h1 : ((i0 + m - (d + 1)) % m + 1) % m
            = (i0 + m - (d + 1) + 1) % m :=
          (Nat.mod_modEq _ _).add_right 1
        have h2 : i0 + m - (d + 1) + 1 = i0 + m - d := by omega
        rw [h1, h2]
      have hg := hgrowth ((i0 + m - (d + 1)) % m)
        (Nat.mod_lt _ hm_pos)
      rw [hsucc_idx] at hg
      have hpow_nonneg : (0 : ℝ) ≤ (317 / 200 : ℝ) ^ d := by positivity
      calc Xl i0 ≤ (317 / 200 : ℝ) ^ d * Xl ((i0 + m - d) % m) := ih hd'
        _ ≤ (317 / 200 : ℝ) ^ d
            * ((317 / 200 : ℝ) * Xl ((i0 + m - (d + 1)) % m)) :=
            mul_le_mul_of_nonneg_left hg hpow_nonneg
        _ = (317 / 200 : ℝ) ^ (d + 1)
            * Xl ((i0 + m - (d + 1)) % m) := by
            rw [pow_succ]; ring
  -- Exponent lower bound along the backward chain: for `t ≤ h - 1`,
  -- `E0 + 1 + t ≤ (200/317) ^ (h - 1 - t) * (Klo / m)`.
  have hexp : ∀ t, t ≤ h - 1 →
      (E0 : ℝ) + 1 + t
        ≤ (200 / 317 : ℝ) ^ (h - 1 - t) * ((Klo : ℝ) / m) := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using hE0bound
    | succ t ih =>
      intro ht
      have ht' : t ≤ h - 1 := by omega
      have hstep_eq : (200 / 317 : ℝ) ^ (h - 1 - (t + 1))
            * ((Klo : ℝ) / m)
          = (317 / 200 : ℝ)
            * ((200 / 317 : ℝ) ^ (h - 1 - t) * ((Klo : ℝ) / m)) := by
        have hexp_eq : h - 1 - t = (h - 1 - (t + 1)) + 1 := by omega
        rw [hexp_eq, pow_succ]
        field_simp
      rw [hstep_eq]
      have hE0R : (1 : ℝ) ≤ E0 := by exact_mod_cast hE0
      have htR : (0 : ℝ) ≤ t := by positivity
      have hmul := mul_le_mul_of_nonneg_left (ih ht')
        (show (0 : ℝ) ≤ 317 / 200 by norm_num)
      -- `(317/200) * (E0 + 1 + t) ≥ E0 + 1 + (t + 1)` since
      -- `E0 + 1 + t ≥ 2` and `(117/200) * 2 ≥ 1`.
      push_cast
      linarith [hmul, hE0R, htR]
  -- The `h` blocks ending at `i0` are negligible, in order.
  have hnegl_term : ∀ j < h,
      extSeq m T (i0 + 1 + (m - h) + j) ≤ 3 / (2 : ℝ) ^ (E0 + j) := by
    intro j hj
    set d := h - 1 - j with hd_def
    have hd_le : d ≤ m := by omega
    have hidx_eq : i0 + 1 + (m - h) + j = i0 + m - d := by omega
    have hi_lt : (i0 + m - d) % m < m := Nat.mod_lt _ hm_pos
    -- `E0 + j + 1 ≤ Xl ((i0 + m - d) % m)`.
    have hXl_lb : (E0 : ℝ) + j + 1 ≤ Xl ((i0 + m - d) % m) := by
      have h1 : (E0 : ℝ) + 1 + j
          ≤ (200 / 317 : ℝ) ^ d * ((Klo : ℝ) / m) := by
        have := hexp j (by omega)
        have hdeq : h - 1 - j = d := rfl
        rw [hdeq] at this
        linarith [this]
      have h2 : (200 / 317 : ℝ) ^ d * ((Klo : ℝ) / m)
          ≤ (200 / 317 : ℝ) ^ d * Xl i0 :=
        mul_le_mul_of_nonneg_left (le_trans hKlo_div hk_le_Xl)
          (by positivity)
      have h3 : (200 / 317 : ℝ) ^ d * Xl i0
          ≤ Xl ((i0 + m - d) % m) := by
        have hb := hback d hd_le
        have hmul := mul_le_mul_of_nonneg_left hb
          (show (0 : ℝ) ≤ (200 / 317 : ℝ) ^ d by positivity)
        have hprod : (200 / 317 : ℝ) ^ d
            * ((317 / 200 : ℝ) ^ d * Xl ((i0 + m - d) % m))
            = Xl ((i0 + m - d) % m) := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
        rw [hprod] at hmul
        exact hmul
      linarith [h1, h2, h3]
    -- Hence `2 ^ (E0 + j) ≤ n ((i0 + m - d) % m)`.
    have hn_lb : (2 : ℝ) ^ (E0 + j) ≤ (n ((i0 + m - d) % m) : ℝ) := by
      have hlogb : ((E0 + j + 1 : ℕ) : ℝ)
          ≤ Real.logb 2 ((n ((i0 + m - d) % m) : ℝ) + 1) := by
        push_cast
        have := hXl_lb
        linarith [this]
      have hrpow : (2 : ℝ) ^ (((E0 + j + 1 : ℕ) : ℝ))
          ≤ (n ((i0 + m - d) % m) : ℝ) + 1 :=
        (Real.le_logb_iff_rpow_le (by norm_num) (by
          have : (0 : ℝ) ≤ n ((i0 + m - d) % m) := by positivity
          linarith)).mp hlogb
      rw [Real.rpow_natCast] at hrpow
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (E0 + j) := by positivity
      have hpow_succ : (2 : ℝ) ^ (E0 + j + 1)
          = 2 * (2 : ℝ) ^ (E0 + j) := by
        rw [pow_succ]; ring
      rw [hpow_succ] at hrpow
      have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (E0 + j) :=
        one_le_pow₀ (by norm_num)
      linarith [hrpow, hpow_ge_one]
    calc extSeq m T (i0 + 1 + (m - h) + j)
        = T ((i0 + m - d) % m) := by
          rw [hidx_eq]; rfl
      _ ≤ 3 / (n ((i0 + m - d) % m) : ℝ) := hT _ hi_lt
      _ ≤ 3 / (2 : ℝ) ^ (E0 + j) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hn_lb
  -- Sum of the negligible blocks.
  have hnegl_sum : (∑ j ∈ range h, extSeq m T (i0 + 1 + (m - h) + j))
      ≤ 3 / (2 : ℝ) ^ (E0 - 1) := by
    have hterm_eq : ∀ j : ℕ, (3 : ℝ) / (2 : ℝ) ^ (E0 + j)
        = (3 / (2 : ℝ) ^ E0) * (1 / 2 : ℝ) ^ j := by
      intro j
      rw [pow_add, div_pow]
      field_simp
      ring
    have hgeom : (∑ j ∈ range h, (1 / 2 : ℝ) ^ j) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ h := by positivity
      have hpow_le : (1 / 2 : ℝ) ^ h ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have heq : ((1 / 2 : ℝ) ^ h - 1) / (1 / 2 - 1)
          = 2 * (1 - (1 / 2 : ℝ) ^ h) := by
        field_simp
        ring
      rw [heq]
      linarith [hpow_pos, hpow_le]
    calc (∑ j ∈ range h, extSeq m T (i0 + 1 + (m - h) + j))
        ≤ ∑ j ∈ range h, 3 / (2 : ℝ) ^ (E0 + j) :=
          sum_le_sum (fun j hj => hnegl_term j (mem_range.mp hj))
      _ = (3 / (2 : ℝ) ^ E0) * ∑ j ∈ range h, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          exact sum_congr rfl (fun j _ => hterm_eq j)
      _ ≤ (3 / (2 : ℝ) ^ E0) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 3 / (2 : ℝ) ^ (E0 - 1) := by
          have hE0' : E0 = (E0 - 1) + 1 := by omega
          conv_lhs => rw [hE0']
          rw [pow_succ]
          field_simp
  -- The remaining `m - h` consecutive blocks: segment bound.
  have hseg : (∑ j ∈ range (m - h), extSeq m T (i0 + 1 + j))
      < ((97 * ((m - h : ℕ) : ℝ) + 73) / 54) / X0 := by
    refine segment_bound_of_blocks hm_pos hX0 hnpos hnodd hk1 hrun
      hterm hdvd hTdef hnext ?_ ?_ (m - h) (i0 + 1)
    · intro i hi
      obtain ⟨j, hj⟩ := hn_mem i hi
      rw [hj]
      exact hmin j
    · intro i hi hell2
      refine hpred (n i) (k i) (hn_mem i hi) (hk1 i hi) (hdvd i hi) ?_
      omega
  -- Rotation and splitting of the full block sum.
  have hrot : (∑ j ∈ range m, extSeq m T (i0 + 1 + j))
      = ∑ j ∈ range m, T j := by
    have hper : ∀ j, extSeq m T (j + m) = extSeq m T j :=
      fun j => extSeq_add_period m T j
    have h := sum_Ico_periodic (extSeq m T) hper (i0 + 1)
    rw [sum_Ico_eq_sum_range] at h
    simp only [Nat.add_sub_cancel_left] at h
    rw [h]
    exact sum_congr rfl
      (fun j hj => extSeq_of_lt T (mem_range.mp hj))
  have hsplit : (∑ j ∈ range m, extSeq m T (i0 + 1 + j))
      = (∑ j ∈ range (m - h), extSeq m T (i0 + 1 + j))
        + ∑ j ∈ range h, extSeq m T (i0 + 1 + (m - h) + j) := by
    have hsplit' := sum_range_add (fun j => extSeq m T (i0 + 1 + j)) (m - h) h
    rw [show m - h + h = m by omega] at hsplit'
    rw [hsplit']
    congr 1
    exact sum_congr rfl (fun j _ => by
      rw [show i0 + 1 + (m - h + j) = i0 + 1 + (m - h) + j by omega])
  rw [← hsum_T, ← hrot, hsplit]
  linarith [hseg, hnegl_sum]


/-! ## 3. The Farey denominator step from an `S` bound -/

/-- Farey step of one bootstrap level: if the reciprocal sum of an
actual cycle is `< Sbound`, `Klo ≤ K` with `Klo > 0`, and `r / s`
(coprime) has determinant-1 neighbours `pL / qL < log₂ 3` and
`log₂ 3 + Sbound / (3 * Klo * (69/100)) < pR / qR`, then `s ≤ K`.
Uses the interval `(*)` (`cycle_interval_star`), `ln 2 ≥ 69/100`
(`log_two_ge`), and `farey_certificate_denominator`. -/
theorem denominator_le_of_S_bound {K Klo pL qL r s pR qR : ℕ}
    {Sbound : ℝ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hKlo : Klo ≤ K) (hKlo_pos : 0 < Klo)
    (hS : (∑ j ∈ range K, 1 / (x j : ℝ)) < Sbound)
    (hdetL : r * qL = pL * s + 1)
    (hdetR : pR * s = r * qR + 1)
    (hcop : Nat.Coprime r s)
    (hL : (pL : ℝ) / qL < Real.logb 2 3)
    (hR : Real.logb 2 3 + Sbound / (3 * Klo * (69 / 100))
      < (pR : ℝ) / qR) :
    s ≤ K := by
  set A : ℕ := ∑ j ∈ range K, accelExp (x j) with hA
  set S : ℝ := ∑ j ∈ range K, 1 / (x j : ℝ) with hSdef
  obtain ⟨hstar1, hstar2⟩ :=
    cycle_interval_star hK x hxodd hxpos hstep hperiod
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hKloR : (0 : ℝ) < Klo := by exact_mod_cast hKlo_pos
  have hS_nonneg : 0 ≤ S := by
    apply sum_nonneg
    intro j _
    positivity
  have hSbound_pos : 0 < Sbound := lt_of_le_of_lt hS_nonneg hS
  -- Error term bound: `S / (3 * K * ln 2) < Sbound / (3 * Klo * 69/100)`.
  have hden_pos : (0 : ℝ) < 3 * Klo * (69 / 100) := by positivity
  have hden_le : 3 * (Klo : ℝ) * (69 / 100) ≤ 3 * K * Real.log 2 := by
    have h1 : (Klo : ℝ) ≤ K := by exact_mod_cast hKlo
    have h2 : (69 : ℝ) / 100 ≤ Real.log 2 := log_two_ge
    have h3 : (0 : ℝ) ≤ 69 / 100 := by norm_num
    have h4 : (0 : ℝ) ≤ K := by positivity
    nlinarith [mul_le_mul h1 h2 h3 h4]
  have herr : S / (3 * K * Real.log 2)
      < Sbound / (3 * Klo * (69 / 100)) := by
    calc S / (3 * K * Real.log 2)
        ≤ S / (3 * Klo * (69 / 100)) :=
          div_le_div_of_nonneg_left hS_nonneg hden_pos hden_le
      _ < Sbound / (3 * Klo * (69 / 100)) :=
          (div_lt_div_iff_of_pos_right hden_pos).mpr hS
  have hA_gt : (pL : ℝ) / qL < (A : ℝ) / K := lt_trans hL hstar1
  have hA_lt : (A : ℝ) / K < (pR : ℝ) / qR := by
    have : (A : ℝ) / K
        < Real.logb 2 3 + Sbound / (3 * Klo * (69 / 100)) :=
      lt_of_lt_of_le hstar2 (by linarith [herr])
    exact lt_trans this hR
  -- Cross-multiply to naturals and apply the Farey certificate.
  have hqL_pos : 0 < qL := by
    by_contra hcon
    push Not at hcon
    interval_cases qL
    simp at hdetL
  have hqR_pos : 0 < qR := by
    by_contra hcon
    push Not at hcon
    interval_cases qR
    simp only [Nat.cast_zero, div_zero] at hR
    have hδpos : (0 : ℝ) < Real.logb 2 3 :=
      Real.logb_pos (by norm_num) (by norm_num)
    have hterm_pos : (0 : ℝ)
        < Sbound / (3 * Klo * (69 / 100)) := by positivity
    linarith
  have hLnat : pL * K < A * qL := by
    rw [div_lt_div_iff₀ (by exact_mod_cast hqL_pos) hKR] at hA_gt
    have hcast : ((pL * K : ℕ) : ℝ) < ((A * qL : ℕ) : ℝ) := by
      push_cast
      linarith [hA_gt]
    exact_mod_cast hcast
  have hRnat : A * qR < pR * K := by
    rw [div_lt_div_iff₀ hKR (by exact_mod_cast hqR_pos)] at hA_lt
    have hcast : ((A * qR : ℕ) : ℝ) < ((pR * K : ℕ) : ℝ) := by
      push_cast
      linarith [hA_lt]
    exact_mod_cast hcast
  exact farey_certificate_denominator hK hdetL hdetR hcop hLnat hRnat

/-- One full bootstrap level: `bootstrap_S_bound` composed with
`denominator_le_of_S_bound`.  From `Klo ≤ K` (and `0 < Klo`), the
segment bound modulo `hmin`/`hpred`, and exact Farey data around
`log₂ 3` at the level's error scale, conclude `s ≤ K`. -/
theorem bootstrap_level {K m Klo h E0 pL qL r s pR qR : ℕ}
    (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm : m = (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card)
    (hKlo : Klo ≤ K) (hKlo_pos : 0 < Klo)
    (hh : 1 ≤ h) (hhm : h ≤ m) (hE0 : 1 ≤ E0)
    (hE0bound : (E0 : ℝ) + 1
      ≤ (200 / 317 : ℝ) ^ (h - 1) * ((Klo : ℝ) / m))
    {X0 : ℝ} (hX0 : 0 < X0)
    (hmin : ∀ j, X0 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      X0 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hdetL : r * qL = pL * s + 1)
    (hdetR : pR * s = r * qR + 1)
    (hcop : Nat.Coprime r s)
    (hL : (pL : ℝ) / qL < Real.logb 2 3)
    (hR : Real.logb 2 3
        + (((97 * ((m - h : ℕ) : ℝ) + 73) / 54) / X0
            + 3 / (2 : ℝ) ^ (E0 - 1))
          / (3 * Klo * (69 / 100))
      < (pR : ℝ) / qR) :
    s ≤ K :=
  denominator_le_of_S_bound hK x hxodd hxpos hstep hperiod hKlo
    hKlo_pos
    (bootstrap_S_bound hK x hxodd hxpos hstep hperiod hm hKlo hh hhm
      hE0 hE0bound hX0 hmin hpred)
    hdetL hdetR hcop hL hR


/-! ## 4. The six extra5 levels at `m_loc = 91`: plateau discharged -/

/-- The extra5 plateau, now proved in Lean: an actual accelerated
cycle with `m_loc = 91`, the cited Simons–de Weger opening
`700000000000 ≤ K`, and the segment bound's external inputs
`hmin`/`hpred` at `X0 = 2^71` (on paper: the cited `2^71`
verification plus nontriviality) satisfy `plateauK0 ≤ K`.

The six bootstrap levels `(h, E0, Klo → s)` are
`(41, 75, 700000000000 → 5750934602875680)`,
`(60, 98, → 397560349370386783)`,
`(69, 108, → 4640282259296926456)`,
`(75, 79, → 27444133206411171953)`,
`(79, 74, → 77692117359936589403)`,
`(81, 83, → 205632218873398596256 = plateauK0)`,
each an application of `bootstrap_level` with exact rational
certificates checked by `norm_num`/`decide` (Farey determinants,
coprimality, the exponent bound, and the two `δ` checks via
`delta_gt_of_rat`/`delta_add_lt_of_rat`).  The upper-bound formula
is not used here, and `m_loc ≥ 92` is not assumed. -/
theorem plateauK0_le_of_opening {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm91 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 91)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ)) :
    plateauK0 ≤ K := by
  have level1 : 5750934602875680 ≤ K := by
    refine bootstrap_level (Klo := 700000000000) (h := 41) (E0 := 75)
      (pL := 766512153894657) (qL := 483615324366283) (r := 9115015689657667) (s := 5750934602875680)
      (pR := 8348503535763010) (qR := 5267319278509397)
      hK x hxodd hxpos hstep hperiod hm91.symm hopening (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level2 : 397560349370386783 ≤ K := by
    refine bootstrap_level (Klo := 5750934602875680) (h := 60) (E0 := 98)
      (pL := 423372672964960618) (qL := 267118416222671843) (r := 630118245525664765) (s := 397560349370386783)
      (pR := 206745572560704147) (qR := 130441933147714940)
      hK x hxodd hxpos hstep hperiod hm91.symm level1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level3 : 4640282259296926456 ≤ K := by
    refine bootstrap_level (Klo := 397560349370386783) (h := 69) (E0 := 108)
      (pL := 6724555128221608268) (qL := 4242721909926539673) (r := 7354673373747273033) (s := 4640282259296926456)
      (pR := 630118245525664765) (qR := 397560349370386783)
      hK x hxodd hxpos hstep hperiod hm91.symm level2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level4 : 27444133206411171953 ≤ K := by
    refine bootstrap_level (Klo := 4640282259296926456) (h := 75) (E0 := 79)
      (pL := 36143248623210700400) (qL := 22803850947114245497) (r := 43497921996957973433) (s := 27444133206411171953)
      (pR := 7354673373747273033) (qR := 4640282259296926456)
      hK x hxodd hxpos hstep hperiod hm91.symm level3 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level5 : 77692117359936589403 ≤ K := by
    refine bootstrap_level (Klo := 27444133206411171953) (h := 79) (E0 := 74)
      (pL := 79641170620168673833) (qL := 50247984153525417450) (r := 123139092617126647266) (s := 77692117359936589403)
      (pR := 43497921996957973433) (qR := 27444133206411171953)
      hK x hxodd hxpos hstep hperiod hm91.symm level4 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  have level6 : 205632218873398596256 ≤ K := by
    refine bootstrap_level (Klo := 77692117359936589403) (h := 81) (E0 := 83)
      (pL := 202780263237295321099) (qL := 127940101513462006853) (r := 325919355854421968365) (s := 205632218873398596256)
      (pR := 123139092617126647266) (qR := 77692117359936589403)
      hK x hxodd hxpos hstep hperiod hm91.symm level5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by positivity)
      hmin hpred (by norm_num) (by norm_num) (by decide) ?_ ?_
    · norm_num
    · exact delta_gt_of_rat (by norm_num) (by norm_num)
    · exact delta_add_lt_of_rat (by norm_num)
  exact level6


/-! ## 5. Assemblies and adversarial sanity checks -/

/-- `m_loc = 91` excluded with the plateau discharged: an actual
accelerated cycle with exactly `91` terminating steps per period is
contradictory modulo exactly (i) the cited Simons–de Weger opening
`700000000000 ≤ K`, (ii) `hmin`/`hpred` at `X0 = 2^71` (on paper:
the cited `2^71` verification plus nontriviality; Lemma 9 is
formalized and wired in `Bridge.lean`), and (iii) the cited
Simons–de Weger upper-bound formula at `m_loc = 91`.  The extra5
plateau is no longer a hypothesis: it is
`plateauK0_le_of_opening`, which uses the segment bound at every
level. -/
theorem m91_false_of_opening_upper_min_pred {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hm91 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = 91)
    (hopening : 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (K : ℝ)
      < 14784 / 10000 * 91 * (Real.logb 2 3) ^ 91) :
    False :=
  m91_final_of_cycle_of_plateau_upper hK x hxodd hxpos hstep hperiod
    hm91
    (plateauK0_le_of_opening hK x hxodd hxpos hstep hperiod hm91
      hopening hmin hpred)
    hupper

/-- `m_loc ≥ 92`, conditional assembly with the exact remaining gap
as an explicit hypothesis.  In addition to the inputs of
`m91_false_of_opening_upper_min_pred` (here packaged conditionally
on `m_loc = 91`, since the cited opening/upper bound are stated for
small `m_loc`), this takes `hexcl90`: the exclusion of
`m_loc ≤ 90`.  That exclusion is the remaining unformalized part of
extra5 (bootstrap chains for `m_loc = 50..90` at `X0 = 2^71`, and
opening-vs-upper-bound for `m_loc ≤ 49`, themselves modulo the
cited opening, the cited upper-bound formula at each `m_loc ≤ 90`,
and the segment bound); the generic level step proved here
(`bootstrap_level`) is exactly the step those chains iterate, but
their certificates are not instantiated in this file.  Hence
`m_loc ≥ 92` remains conditional on cited inputs; this is not a
proof of the Collatz conjecture. -/
theorem m_loc_ge_92_of_cited {K : ℕ} (hK : 1 ≤ K) (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hexcl90 :
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card ≤ 90 →
        False)
    (hopening : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        = 91 → 700000000000 ≤ K)
    (hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ))
    (hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ))
    (hupper : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        = 91 → (K : ℝ)
        < 14784 / 10000 * 91 * (Real.logb 2 3) ^ 91) :
    92 ≤ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card := by
  by_contra hcon
  push Not at hcon
  have hm91 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
      = 91 := by
    by_cases hle :
        (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card ≤ 90
    · exact absurd (hexcl90 hle) (by simp)
    · omega
  exact m91_false_of_opening_upper_min_pred hK x hxodd hxpos hstep
    hperiod hm91 (hopening hm91) hmin hpred (hupper hm91)

/-- Adversarial check: the trivial cycle does not satisfy `hmin` at
`X0 = 2^71`, so it cannot enter the chain above. -/
theorem trivial_cycle_fails_hmin :
    ¬ ∀ j : ℕ, (2 : ℝ) ^ 71 < (((fun _ : ℕ => 1) j : ℕ) : ℝ) := by
  intro h
  have h0 := h 0
  norm_num at h0

/-- Adversarial check: the trivial cycle (`K = 1`) does not satisfy
the cited opening bound. -/
theorem trivial_cycle_fails_opening :
    ¬ (700000000000 : ℕ) ≤ 1 := by
  norm_num

/-- Adversarial check: the trivial cycle has `m_loc = 1`, so it
satisfies neither `m_loc = 91` nor the `m_loc ≤ 90` exclusion
hypothesis `hexcl90` of `m_loc_ge_92_of_cited` (which would give
`False` from `1 ≤ 90`).  Together with
`trivial_cycle_fails_hmin`/`trivial_cycle_fails_opening`, the
hypotheses of the chain are not vacuously satisfiable by the known
cycle, and nothing in the chain assumes what it proves: the plateau
is derived from the opening plus the segment bound, the upper bound
is used only in the final step, and `m_loc ≥ 92` is nowhere
assumed. -/
theorem trivial_cycle_m_loc :
    (filter (fun j => 2 ≤ accelExp ((fun _ => 1) j)) (range 1)).card
      = 1 :=
  trivial_cycle_one_block

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.log_two_rat_bounds
#print axioms CollatzFormal.log_three_half_rat_bounds
#print axioms CollatzFormal.delta_gt_of_rat
#print axioms CollatzFormal.delta_add_lt_of_rat
#print axioms CollatzFormal.bootstrap_S_bound
#print axioms CollatzFormal.denominator_le_of_S_bound
#print axioms CollatzFormal.bootstrap_level
#print axioms CollatzFormal.plateauK0_le_of_opening
#print axioms CollatzFormal.m91_false_of_opening_upper_min_pred
#print axioms CollatzFormal.m_loc_ge_92_of_cited
#print axioms CollatzFormal.trivial_cycle_fails_hmin
#print axioms CollatzFormal.trivial_cycle_fails_opening
#print axioms CollatzFormal.trivial_cycle_m_loc
