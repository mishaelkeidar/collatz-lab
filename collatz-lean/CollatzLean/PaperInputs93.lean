/-
Track C, 30 December 2026 (14:00 session): decomposition of the two
paper inputs of `m_loc ≥ 93` (`hKq92`, `hTwin92` in
`Composition93.lean`), and formalization of the more feasible one.

Choice: `hKq92` (`m_loc = 92 → K = plateauK0`, paper 29.12 20:00,
`reports/track-a/trackA_2026-12-29_2000.md` §3) over the `hTwin92`
`T`-window derivation.  The `T`-window needs the `S`-identity
`p/q - δ = Σ ln(1+1/(3x))/(q ln 2)` plus the residual counting bound
`Σ_{r≥2} T_(r) ≤ 0.142098/X₀` at `m_loc = 92`, neither of which has
any Lean infrastructure yet.  By contrast §3 of the 29.12 paper is
pure Farey arithmetic once three explicit inputs are granted, and
the tight `δ` enclosure it needs is already formalized
(`DeltaEnclosure.delta_left/delta_right`).  So this file formalizes
§3 completely, in the following decomposed form.

What is proved here, with no cited inputs at all:

1. `farey92_constants`: the exact integer data of §3.  With
   `p/q = 325919355854421968365/205632218873398596256` (so
   `q = plateauK0`) and the previous convergent
   `p42/q42 = 202780263237295321099/127940101513462006853`:
   determinant `p*q42 - p42*q = 1`, `Nat.Coprime p q`, and the
   numeric separations `344*10^18 < 2*q`, `344*10^18 < q + 2*q42`,
   `344*10^18 < 2*q + q42`, `(344*10^18)*q < 10^41`.

2. `delta_farey92_enclosure`: `p42/q42 < log₂ 3`, the mediant
   `(p+p42)/(q+q42) < log₂ 3`, and `log₂ 3 < p/q`, derived from
   `delta_left/delta_right` by exact rational comparisons
   (`p42/q42` and the mediant both lie below the `delta_left`
   fraction; margins `≈3.7e-41` and `≈1.4e-41`, orientation only).

3. `upper92_coarse_lt` / `K_lt_of_cited_upper92`: the coarse
   evaluation of the cited Simons–de Weger upper-bound formula at
   `m_loc = 92`: `(14784/10000)*92*(317/200)^92 < 344*10^18`
   exactly in `ℚ`, hence any `K` satisfying the cited formula
   `K < 14784/10000 * 92 * (log₂ 3)^92` (the formula itself remains
   a cited hypothesis, exactly as at `m_loc = 91`) satisfies
   `K < 344*10^18`.  The paper's sharper `K < 3.430260e20` is not
   needed: `3.44e20` already separates from `2*q`, `q + 2*q42` and
   gives `K*q < 10^41`.

4. `K_eq_plateauK0_of_farey92` — the whole §3 case analysis.
   Given naturals `A K` and a real `E` with
   * `plateauK0 ≤ K` (the extra5 plateau at `m_loc = 92`),
   * `K < 344*10^18` (from the cited upper bound via (3)),
   * `log₂ 3 < A/K < log₂ 3 + E` with `E ≤ 1/10^41`
     (the interval `(*)` of the paper, whose `E_count(q)
     ≈ 3.157e-42` is well below `1e-41`; the slack is deliberate),
   then `K = plateauK0`.  The three cases of the paper are
   `A*q = p*K` (coprimality gives `q ∣ K`, and `q ≤ K < 2*q`
   forces `K = q`), `A*q > p*K` (then `A/K - p/q ≥ 1/(K*q)
   > 1e-41 ≥ E`, contradicting `A/K < log₂ 3 + E < p/q + E`), and
   `A*q < p*K` (writing `u = p*K - A*q ≥ 1`,
   `v = A*q42 - p42*K ≥ 1`, the determinant-1 identity gives
   `K = v*q + u*q42` and `A = v*p + u*p42`; `(u,v) ≠ (1,1)` puts
   `K ≥ q + 2*q42` or `K ≥ 2*q + q42`, above the upper bound,
   while `(u,v) = (1,1)` makes `A/K` the mediant, below `log₂ 3`,
   contradicting `log₂ 3 < A/K`).

5. `farey92_interval_nonvacuous` (control): the interval hypothesis
   is not vacuous at the plateau fraction itself:
   `log₂ 3 < p/q < log₂ 3 + 1/10^41`.

What remains on paper after this file — i.e. the exact inputs a
future session must still supply to turn `hKq92` into a theorem
about an actual cycle, none of them proved or assumed away here:

(a) The plateau `plateauK0 ≤ K` at `m_loc = 92` specifically: the
    extra5 bootstrap chain of §1 of the 29.12 paper (segment bound
    modulo the cited `X₀ = 2^71`, seven Farey steps).  Existing
    Lean chains discharge the analogous plateau inside the
    `m_loc ≤ 91` exclusion; the `m_loc = 92` instance is not yet
    assembled end-to-end.
(b) The interval `log₂ 3 < A/K < log₂ 3 + E`, `E ≤ 1/10^41`, for
    the cycle's actual `A = K + L`: this is `(*)` of the paper
    (`0 < A/K - δ < S/(3*K*ln 2)`) combined with the counting
    bound `S ≤ 3.1875/X₀` at `m_loc = 92` (giving
    `E_count(q) ≈ 3.157e-42`), modulo the cited `X₀ = 2^71`.
    Neither `(*)` for a cycle nor the `m_loc = 92` counting bound
    on `S` is formalized yet (the `m_loc = 91` analogues are, in
    `CycleSBound`/`CycleBlocks`).
(c) The cited Simons–de Weger upper-bound formula at `m_loc = 92`
    itself; only its coarse numeric evaluation is proved here (3).
(d) `hTwin92` in full: the `S`-identity and residual bound behind
    the `T`-window remain entirely on paper.

So `hKq92` is now reduced, formally, to (a)+(b)+(c); it is not yet
discharged, and nothing here is a proof of the Collatz conjecture
or a novelty claim.

Imports: specific modules only, never all of Mathlib.
-/

import CollatzLean.DeltaEnclosure
import Mathlib.Tactic.Linarith

namespace CollatzFormal

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. Exact integer data of the Farey step at `m_loc = 92` -/

/-- Determinant-1 neighbours `p42/q42 < δ < p/q` of §3 of the
29.12 20:00 paper (`q = plateauK0`), coprimality of `p, q`, and the
numeric separations from the coarse upper bound `344*10^18` used
below.  Exact integer arithmetic only. -/
theorem farey92_constants :
    325919355854421968365 * 127940101513462006853
      = 202780263237295321099 * 205632218873398596256 + 1
    ∧ Nat.Coprime 325919355854421968365 205632218873398596256
    ∧ 344 * 10 ^ 18 < 2 * 205632218873398596256
    ∧ 344 * 10 ^ 18
        < 205632218873398596256 + 2 * 127940101513462006853
    ∧ 344 * 10 ^ 18
        < 2 * 205632218873398596256 + 127940101513462006853
    ∧ (344 * 10 ^ 18) * 205632218873398596256 < 10 ^ 41 := by
  have hdet : 325919355854421968365 * 127940101513462006853
      = 202780263237295321099 * 205632218873398596256 + 1 := by norm_num
  -- Coprimality from the determinant (Bezout): any common divisor of
  -- `p, q` divides `p*q42 - p42*q = 1`.  (Kernel `decide` on the gcd
  -- of ~10^20 literals does not terminate in reasonable time; see
  -- `scripts/lean_perf_guard.py`.)
  have hcop : Nat.Coprime 325919355854421968365 205632218873398596256 := by
    unfold Nat.Coprime
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd 325919355854421968365 205632218873398596256
        ∣ 325919355854421968365 * 127940101513462006853 :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have h2 : Nat.gcd 325919355854421968365 205632218873398596256
        ∣ 202780263237295321099 * 205632218873398596256 :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have hsub := Nat.dvd_sub h1 h2
    rwa [hdet, Nat.add_sub_cancel_left] at hsub
  refine ⟨hdet, hcop, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-! ## 2. The `δ` enclosure in Farey-92 form -/

/-- `p42/q42 < log₂ 3`, mediant `(p+p42)/(q+q42) < log₂ 3`, and
`log₂ 3 < p/q`, from the tight enclosure `delta_left/delta_right`
plus exact rational comparisons against the `delta_left` fraction. -/
theorem delta_farey92_enclosure :
    (202780263237295321099 : ℝ) / 127940101513462006853
        < Real.logb 2 3
    ∧ (325919355854421968365 + 202780263237295321099 : ℝ)
        / (205632218873398596256 + 127940101513462006853)
        < Real.logb 2 3
    ∧ Real.logb 2 3
        < (325919355854421968365 : ℝ) / 205632218873398596256 := by
  have hcmp1 : (202780263237295321099 : ℝ) / 127940101513462006853
      < 12261796429850908150604 / 7736332199829210068325 := by
    norm_num
  have hcmp2 : (325919355854421968365 + 202780263237295321099 : ℝ)
        / (205632218873398596256 + 127940101513462006853)
      < 12261796429850908150604 / 7736332199829210068325 := by
    norm_num
  refine ⟨lt_trans hcmp1 delta_left, lt_trans hcmp2 delta_left, ?_⟩
  have h := delta_right
  have hpos : (0 : ℝ) < 19 / 10 ^ 44 := by norm_num
  linarith

/-- Control: the interval hypothesis of `K_eq_plateauK0_of_farey92`
is satisfiable at the plateau fraction itself, with the same
`E = 1/10^41` threshold: `log₂ 3 < p/q < log₂ 3 + 1/10^41`.
(The upper bound uses `p/q - pL/qL < 1/10^41` for the `delta_left`
fraction `pL/qL < log₂ 3`; the true gap `p/q - δ ≈ 6.24e-43`.) -/
theorem farey92_interval_nonvacuous :
    Real.logb 2 3
        < (325919355854421968365 : ℝ) / 205632218873398596256
    ∧ (325919355854421968365 : ℝ) / 205632218873398596256
        < Real.logb 2 3 + 1 / 10 ^ 41 := by
  have hcmp : (325919355854421968365 : ℝ) / 205632218873398596256
      < 12261796429850908150604 / 7736332199829210068325
        + 1 / 10 ^ 41 := by
    norm_num
  exact ⟨delta_farey92_enclosure.2.2, by linarith [delta_left, hcmp]⟩

/-! ## 3. Coarse evaluation of the cited upper bound at `m_loc = 92` -/

/-- Exact rational evaluation: `(14784/10000)*92*(317/200)^92
< 344*10^18`.  The cited formula itself is not proved here. -/
theorem upper92_coarse_lt :
    (14784 : ℚ) / 10000 * 92 * (317 / 200) ^ 92 < 344 * 10 ^ 18 := by
  norm_num

/-- Any `K` satisfying the cited Simons–de Weger upper-bound
formula at `m_loc = 92` satisfies `K < 344*10^18`, using only
`0 < log₂ 3 < 317/200` (`logb_two_three_bounds`) and the exact
coarse evaluation above. -/
theorem K_lt_of_cited_upper92 {K : ℕ}
    (hupper : (K : ℝ)
      < 14784 / 10000 * 92 * (Real.logb 2 3) ^ 92) :
    K < 344 * 10 ^ 18 := by
  obtain ⟨hδlo, hδhi⟩ := logb_two_three_bounds
  have hpow : (Real.logb 2 3) ^ 92 ≤ (317 / 200 : ℝ) ^ 92 :=
    pow_le_pow_left₀ (by linarith) (le_of_lt hδhi) 92
  have hmono : (14784 / 10000 * 92 : ℝ) * (Real.logb 2 3) ^ 92
      ≤ (14784 / 10000 * 92) * (317 / 200 : ℝ) ^ 92 :=
    mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hcoarse : (14784 / 10000 * 92 * (317 / 200 : ℝ) ^ 92)
      < 344 * 10 ^ 18 := by
    have hcast : ((14784 / 10000 * 92 * (317 / 200) ^ 92 : ℚ) : ℝ)
        < ((344 * 10 ^ 18 : ℕ) : ℝ) := by
      exact_mod_cast upper92_coarse_lt
    push_cast at hcast
    linarith [hcast]
  have hK' : (K : ℝ) < 344 * 10 ^ 18 := by linarith [hupper, hmono]
  exact_mod_cast hK'

/-! ## 4. The Farey case analysis: plateau + upper bound + interval
force `K = plateauK0` -/

/-- §3 of the 29.12 20:00 paper, formalized.  From the plateau
`plateauK0 ≤ K`, the coarse upper bound `K < 344*10^18` (see
`K_lt_of_cited_upper92`), and the interval
`log₂ 3 < A/K < log₂ 3 + E` with `E ≤ 1/10^41`, conclude
`K = plateauK0`.  The plateau, the interval (i.e. `(*)` plus the
`m_loc = 92` counting bound on `S`, modulo cited `X₀ = 2^71`), and
the cited upper-bound formula behind `K < 344*10^18` remain
explicit inputs; see the file header for the exact list. -/
theorem K_eq_plateauK0_of_farey92 {A K : ℕ} {E : ℝ}
    (hK0 : plateauK0 ≤ K)
    (hKupper : K < 344 * 10 ^ 18)
    (hlo : Real.logb 2 3 < (A : ℝ) / K)
    (hhi : (A : ℝ) / K < Real.logb 2 3 + E)
    (hE : E ≤ 1 / 10 ^ 41) :
    K = plateauK0 := by
  obtain ⟨hdet, hcop, hsep2q, hsepq2, hsep2qq, hprod⟩ :=
    farey92_constants
  obtain ⟨h42δ, hmedδ, hδp⟩ := delta_farey92_enclosure
  have hKpos : 0 < K := by
    unfold plateauK0 at hK0
    omega
  have hKposR : (0 : ℝ) < K := by exact_mod_cast hKpos
  -- Literal form of the coarse upper bound, for `omega`.
  have h18 : (344 : ℕ) * 10 ^ 18 = 344000000000000000000 := by
    norm_num
  have hKupper' : K < 344000000000000000000 := by omega
  -- Trichotomy on `A*q` versus `p*K`.
  rcases lt_trichotomy (A * 205632218873398596256)
      (325919355854421968365 * K) with hlt | heq | hgt
  · -- Case `A*q < p*K`: the mediant / representation argument.
    have h42 : (202780263237295321099 : ℝ) / 127940101513462006853
        < (A : ℝ) / K := lt_trans h42δ hlo
    rw [div_lt_div_iff₀ (by norm_num) hKposR] at h42
    have h42nat : 202780263237295321099 * K
        < A * 127940101513462006853 := by
      have hcast : ((202780263237295321099 * K : ℕ) : ℝ)
          < ((A * 127940101513462006853 : ℕ) : ℝ) := by
        push_cast
        linarith [h42]
      exact_mod_cast hcast
    -- `u = p*K - A*q ≥ 1`, `v = A*q42 - p42*K ≥ 1`.
    set u : ℕ := 325919355854421968365 * K
      - A * 205632218873398596256 with hu_def
    set v : ℕ := A * 127940101513462006853
      - 202780263237295321099 * K with hv_def
    have hu1 : 1 ≤ u := by omega
    have hv1 : 1 ≤ v := by omega
    have huZ : (u : ℤ) = 325919355854421968365 * K
        - A * 205632218873398596256 := by
      rw [hu_def, Int.ofNat_sub (le_of_lt hlt)]
      push_cast
      ring
    have hvZ : (v : ℤ) = A * 127940101513462006853
        - 202780263237295321099 * K := by
      rw [hv_def, Int.ofNat_sub (le_of_lt h42nat)]
      push_cast
      ring
    have hdetZ : (325919355854421968365 : ℤ) * 127940101513462006853
        - 202780263237295321099 * 205632218873398596256 = 1 := by
      norm_num
    have hKident : (K : ℤ) = v * 205632218873398596256
        + u * 127940101513462006853 := by
      have h : (v : ℤ) * 205632218873398596256
            + u * 127940101513462006853
          = K * ((325919355854421968365 : ℤ) * 127940101513462006853
            - 202780263237295321099 * 205632218873398596256) := by
        rw [huZ, hvZ]
        push_cast
        ring
      rw [hdetZ, mul_one] at h
      exact h.symm
    have hAident : (A : ℤ) = v * 325919355854421968365
        + u * 202780263237295321099 := by
      have h : (v : ℤ) * 325919355854421968365
            + u * 202780263237295321099
          = A * ((325919355854421968365 : ℤ) * 127940101513462006853
            - 202780263237295321099 * 205632218873398596256) := by
        rw [huZ, hvZ]
        push_cast
        ring
      rw [hdetZ, mul_one] at h
      exact h.symm
    by_cases hcase : u = 1 ∧ v = 1
    · -- `(u,v) = (1,1)`: `A/K` is the mediant, below `log₂ 3`.
      obtain ⟨hu, hv⟩ := hcase
      have hAeq : A = 325919355854421968365 + 202780263237295321099 := by
        have h : (A : ℤ)
            = 325919355854421968365 + 202780263237295321099 := by
          rw [hAident, hu, hv]
          norm_num
        exact_mod_cast h
      have hKeq : K = 205632218873398596256 + 127940101513462006853 := by
        have h : (K : ℤ)
            = 205632218873398596256 + 127940101513462006853 := by
          rw [hKident, hu, hv]
          norm_num
        exact_mod_cast h
      have hAK : (A : ℝ) / K
          = (325919355854421968365 + 202780263237295321099 : ℝ)
            / (205632218873398596256 + 127940101513462006853) := by
        rw [hAeq, hKeq]
        push_cast
        norm_num
      linarith [hmedδ, hlo, hAK]
    · -- `(u,v) ≠ (1,1)`: `K` exceeds the coarse upper bound.
      have hKupperZ : (K : ℤ) < 344000000000000000000 := by
        exact_mod_cast hKupper'
      have huZ1 : (1 : ℤ) ≤ u := by exact_mod_cast hu1
      have hvZ1 : (1 : ℤ) ≤ v := by exact_mod_cast hv1
      exfalso
      -- Explicit case split + linarith: `omega` here scans a context
      -- full of ~10^20 coefficients and does not finish in reasonable
      -- time (see scripts/lean_perf_guard.py).
      have hsepq2Z : (344000000000000000000 : ℤ)
          < 205632218873398596256 + 2 * 127940101513462006853 := by
        norm_num
      have hsep2qqZ : (344000000000000000000 : ℤ)
          < 2 * 205632218873398596256 + 127940101513462006853 := by
        norm_num
      rcases lt_or_eq_of_le hu1 with hu2 | hu1'
      · have huZ2 : (2 : ℤ) ≤ u := by exact_mod_cast hu2
        linarith [hKident, hKupperZ, huZ2, hvZ1, hsepq2Z]
      · rcases lt_or_eq_of_le hv1 with hv2 | hv1'
        · have hvZ2 : (2 : ℤ) ≤ v := by exact_mod_cast hv2
          have huZ1' : (1 : ℤ) ≤ u := huZ1
          linarith [hKident, hKupperZ, huZ1', hvZ2, hsep2qqZ]
        · exact hcase ⟨hu1'.symm, hv1'.symm⟩
  · -- Case `A*q = p*K`: coprimality gives `q ∣ K`, and
    -- `q ≤ K < 2*q` forces `K = q`.
    have hdvd : 205632218873398596256
        ∣ 325919355854421968365 * K :=
      ⟨A, by rw [← heq]; ring⟩
    have hqK : 205632218873398596256 ∣ K :=
      Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvd
    obtain ⟨t, ht⟩ := hqK
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h
        simp at ht
        exact (ne_of_gt hKpos ht).elim
      · exact h
    have ht2 : t < 2 := by
      -- Explicit: t ≥ 2 would give K = q*t ≥ 2*q > 344*10^18 > K.
      by_contra ht2ge
      push_neg at ht2ge
      have h2q : 205632218873398596256 * 2
          ≤ 205632218873398596256 * t :=
        Nat.mul_le_mul_left _ ht2ge
      have hsep : 344 * 10 ^ 18 < 205632218873398596256 * 2 := by
        have h : 344 * 10 ^ 18 < 2 * 205632218873398596256 := hsep2q
        rwa [mul_comm] at h
      rw [ht] at hKupper'
      -- Explicit chain (omega scans the huge-coefficient context).
      have hchain : 344 * 10 ^ 18 < 344000000000000000000 :=
        lt_of_lt_of_le (lt_of_lt_of_le hsep h2q) (le_of_lt hKupper')
      rw [h18] at hchain
      exact (lt_irrefl _ hchain).elim
    have ht' : t = 1 :=
      Nat.le_antisymm (Nat.lt_succ_iff.mp ht2) ht1
    unfold plateauK0
    rw [ht, ht', mul_one]
  · -- Case `A*q > p*K`: `A/K - p/q ≥ 1/(K*q) > 1/10^41 ≥ E`,
    -- contradicting `A/K < log₂ 3 + E < p/q + E`.
    exfalso
    have hlt : (A : ℝ) / K
        < 325919355854421968365 / 205632218873398596256
          + 1 / 10 ^ 41 := by linarith [hhi, hδp, hE]
    have hmul := mul_lt_mul_of_pos_right hlt
      (show (0 : ℝ) < K * 205632218873398596256 by positivity)
    have e1 : (A : ℝ) / K * (K * 205632218873398596256)
        = A * 205632218873398596256 := by
      rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hKposR)]
    have e2 : (325919355854421968365 / 205632218873398596256
          + 1 / 10 ^ 41 : ℝ) * (K * 205632218873398596256)
        = 325919355854421968365 * K
          + 1 / 10 ^ 41 * (K * 205632218873398596256) := by
      field_simp
    rw [e1, e2] at hmul
    have hgap : (325919355854421968365 : ℝ) * K + 1
        ≤ A * 205632218873398596256 := by
      have hnat : 325919355854421968365 * K + 1
          ≤ A * 205632218873398596256 := hgt
      have hcast : ((325919355854421968365 * K + 1 : ℕ) : ℝ)
          ≤ ((A * 205632218873398596256 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith [hcast]
    have h41 : (10 : ℕ) ^ 41
        = 100000000000000000000000000000000000000000 := by norm_num
    have hKq : K * 205632218873398596256 < 10 ^ 41 := by
      -- Explicit: K < 344*10^18 and (344*10^18)*q < 10^41 (hprod).
      calc K * 205632218873398596256
          < (344 * 10 ^ 18) * 205632218873398596256 :=
            Nat.mul_lt_mul_of_pos_right hKupper (by norm_num)
        _ < 10 ^ 41 := hprod
    have heps : (1 / 10 ^ 41 : ℝ) * (K * 205632218873398596256) < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by norm_num)]
      have hcast : ((K * 205632218873398596256 : ℕ) : ℝ)
          < ((10 ^ 41 : ℕ) : ℝ) := by exact_mod_cast hKq
      push_cast at hcast
      linarith [hcast]
    linarith [hmul, hgap, heps]

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.farey92_constants
#print axioms CollatzFormal.delta_farey92_enclosure
#print axioms CollatzFormal.farey92_interval_nonvacuous
#print axioms CollatzFormal.upper92_coarse_lt
#print axioms CollatzFormal.K_lt_of_cited_upper92
#print axioms CollatzFormal.K_eq_plateauK0_of_farey92
