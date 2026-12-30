/-
Track A, 29 December 2026 (extra session 7): beginning the Lean
formalization of the extra5 + extra6 chain that excludes
`m_loc = 91` (hence `m_loc ≥ 92`) modulo cited inputs, WITHOUT
Hercher's Theorem 21 statement.  See
`trackA_2026-12-29_extra5.md` and `trackA_2026-12-29_extra6.md`.

What is formalized here, all proved from scratch below:

1. The Farey neighbour lemma in naturals (`farey_between`): if
   `a / b < e / f < c / d` (cross-multiplied) and `b * c = a * d + 1`
   then `b + d ≤ f`.  And the denominator certificate used in
   extra5/extra6 (`farey_certificate_denominator`): if `r / s` has
   determinant-1 neighbours `pL / qL`, `pR / qR` and a fraction
   `A / K` lies strictly between them, then `s ≤ K` (case split on
   `A / K` versus `r / s`; equality uses coprimality).

2. The core of the extra6 counting/sorting lemma in abstract form
   (`counting_core`): given `r` stretches of lengths `g j ≥ 1`
   summing to `m`, values `x j t` with `x j 0 ≤ s` and growth
   `x j (t+1) ≤ D * x j t` (`D ≥ 1`, `s ≥ 0`), the total sum is at
   most `s * G` where `G = φ (m - r + 1) + (r - 1)` and
   `φ n = 1 + D + … + D ^ (n-1)`.  This is exactly
   `K ≤ s * G_r` of extra6 once the cycle is split into the `r`
   stretches starting at the `r` smallest blocks.  The concentration
   step (stretch lengths `(m-r+1, 1, …, 1)` maximize the total) is
   proved via the secant bound `geomPhi_secant`, which rests on the
   average `φ k / k` being monotone (`geomPhi_avg_mono`).
   NOT formalized here: the sorting itself, the cyclic segment
   decomposition, and the derivation of `k_i ≤ x_i`,
   `x_{i+1} ≤ D * x_i` from the Collatz dynamics / `log₂`.  Those
   enter `counting_core` as hypotheses, and the final assembly
   theorem takes the resulting `S` bound as a hypothesis.

3. Exact numerical checks at the extra5 plateau
   `K₀ = 205632218873398596256`, `m_loc = 91`, `D = 317 / 200`:
   the level exponents `75, 119, 189, 300, 476` (and `400` at
   `r = 6`) satisfy `e * G_r ≤ K₀`, i.e. `e ≤ K₀ / G_r`
   (`level_exponent_bounds`); the explicit `S` sum bound
   `≤ 8 / 10 ^ 23` (`explicit_S_bound`); the coarse cited-upper-bound
   evaluation `(14784/10000) * 91 * (317/200) ^ 91 < s_new`
   (`upper_bound_coarse_lt`); the determinant/coprimality data of
   the exact Farey certificate (`farey_certificate_constants`);
   and the integer power checks `2 ^ 79 < 3 ^ 50`, `3 ^ 200 < 2 ^ 317`
   behind `79/50 < δ < 317/200` (`delta_pow_checks`; the link from
   these to `δ = log₂ 3` is NOT formalized, `δ` is abstract below).

4. Conditional assembly of the final extra6 step
   (`m91_final_conditional`): from explicit hypotheses — the extra5
   plateau `K₀ ≤ K`, the `S` bound, `69/100 ≤ ln 2` (abstract `l`),
   the interval `δ < A / K < δ + E` with `E = S / (3 * K * l)`
   (this is `(*)` of extra5/extra6), the enclosure inputs
   `pL / qL < δ` and `δ + 19 / 10 ^ 44 < pR / qR`, `0 ≤ δ ≤ 317/200`,
   and the cited Simons–de Weger upper bound
   `K < (14784/10000) * 91 * δ ^ 91` — a contradiction follows.
   Every cited input is a hypothesis, never a proved fact:
   the plateau (extra5 chain, itself modulo the SdW opening,
   `X₀ = 2 ^ 71` verification, and the Thm 14 / Lemma 9 segment
   bound), the `S` bound (counting lemma applied to sorted minima
   plus `T(n) < 3 / n`), `(*)`, the `δ` enclosure, and the SdW
   upper bound.  Hercher's Theorem 21 is not used anywhere.

Imports: specific Mathlib modules only, never all of Mathlib.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CollatzFormal

open Finset

-- The exact numerical checks below involve powers like `2 ^ 400`
-- and `(317/200) ^ 91`; raise norm_num's exponentiation threshold.
set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-! ## 1. Farey neighbours and the denominator certificate -/

/-- Farey neighbour lemma, cross-multiplied in naturals: if
`a / b < e / f < c / d` and `b * c = a * d + 1`, then `b + d ≤ f`.
Proof: with `u = e * b - a * f ≥ 1` and `v = c * f - e * d ≥ 1`,
one has `f = d * u + b * v ≥ d + b`. -/
theorem farey_between {a b c d e f : ℕ}
    (h1 : a * f < e * b) (h2 : e * d < c * f)
    (hdet : b * c = a * d + 1) :
    b + d ≤ f := by
  set u : ℤ := (e : ℤ) * b - a * f with hu
  set v : ℤ := (c : ℤ) * f - e * d with hv
  have hu1 : 1 ≤ u := by
    have h : (a : ℤ) * f < e * b := by exact_mod_cast h1
    omega
  have hv1 : 1 ≤ v := by
    have h : (e : ℤ) * d < c * f := by exact_mod_cast h2
    omega
  have hdetz : (b : ℤ) * c = a * d + 1 := by exact_mod_cast hdet
  have key : (f : ℤ) = d * u + b * v := by
    have hexp : (d : ℤ) * u + b * v = f * ((b : ℤ) * c - a * d) := by
      rw [hu, hv]; ring
    rw [hdetz] at hexp
    linarith
  have hd : (d : ℤ) ≤ d * u :=
    le_mul_of_one_le_right (by positivity) hu1
  have hb : (b : ℤ) ≤ b * v :=
    le_mul_of_one_le_right (by positivity) hv1
  have hfin : (b : ℤ) + d ≤ f := by linarith
  exact_mod_cast hfin

/-- Denominator certificate (extra5 §1, used in extra6 §3): if
`r / s` (coprime) has determinant-1 neighbours `pL / qL` and
`pR / qR`, and `A / K` lies strictly between the neighbours
(cross-multiplied), then `s ≤ K`. -/
theorem farey_certificate_denominator
    {pL qL r s pR qR A K : ℕ}
    (hK : 0 < K)
    (hdetL : r * qL = pL * s + 1)
    (hdetR : pR * s = r * qR + 1)
    (hcop : Nat.Coprime r s)
    (hL : pL * K < A * qL)
    (hR : A * qR < pR * K) :
    s ≤ K := by
  rcases lt_trichotomy (A * s) (r * K) with h | h | h
  · -- `pL / qL < A / K < r / s`, so `qL + s ≤ K`.
    have := farey_between hL h (by rw [mul_comm qL r]; exact hdetL)
    omega
  · -- `A / K = r / s` with `r, s` coprime, so `s ∣ K`.
    have hdvd : s ∣ r * K := ⟨A, by rw [← h]; ring⟩
    exact Nat.le_of_dvd hK (hcop.symm.dvd_of_dvd_mul_left hdvd)
  · -- `r / s < A / K < pR / qR`, so `s + qR ≤ K`.
    have := farey_between h hR (by rw [mul_comm s pR]; exact hdetR)
    omega

/-! ## 2. The counting lemma core (extra6 §2, abstract form) -/

/-- `φ n = 1 + D + … + D ^ (n-1)`, the stretch-sum factor. -/
def geomPhi (D : ℚ) (n : ℕ) : ℚ := ∑ j ∈ range n, D ^ j

/-- `G_r = φ (m - r + 1) + (r - 1)` of extra6, for `1 ≤ r ≤ m`. -/
def countingG (D : ℚ) (m r : ℕ) : ℚ :=
  geomPhi D (m - r + 1) + ((r : ℚ) - 1)

theorem geomPhi_zero (D : ℚ) : geomPhi D 0 = 0 := by
  simp [geomPhi]

theorem geomPhi_one (D : ℚ) : geomPhi D 1 = 1 := by
  simp [geomPhi]

theorem geomPhi_succ (D : ℚ) (n : ℕ) :
    geomPhi D (n + 1) = geomPhi D n + D ^ n := by
  simp [geomPhi, sum_range_succ]

/-- `φ (n+1) - 1 = D * φ n`. -/
theorem geomPhi_succ_sub_one (D : ℚ) (n : ℕ) :
    geomPhi D (n + 1) - 1 = D * geomPhi D n := by
  have hsum : ∑ k ∈ range n, D ^ (k + 1) = D * geomPhi D n := by
    rw [geomPhi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']
  rw [geomPhi, sum_range_succ', hsum]
  simp

theorem geomPhi_nonneg {D : ℚ} (hD : 0 ≤ D) (n : ℕ) :
    0 ≤ geomPhi D n :=
  Finset.sum_nonneg fun j _ => pow_nonneg hD j

/-- Closed form, for the exact numerical checks. -/
theorem geomPhi_eq {D : ℚ} (hD : D ≠ 1) (n : ℕ) :
    geomPhi D n = (D ^ n - 1) / (D - 1) :=
  geom_sum_eq hD n

/-- Crude bound `φ k ≤ k * D ^ N` for `k ≤ N`, `D ≥ 1`. -/
theorem geomPhi_le_mul_pow {D : ℚ} (hD : 1 ≤ D) {k N : ℕ}
    (hkN : k ≤ N) :
    geomPhi D k ≤ (k : ℚ) * D ^ N := by
  calc geomPhi D k ≤ ∑ _j ∈ range k, D ^ N := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          exact pow_le_pow_right₀ hD (le_trans (le_of_lt hj) hkN)
      _ = (k : ℚ) * D ^ N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The average `φ k / k` is monotone in `k` (for `D ≥ 1`), in
division-free form: `N * φ k ≤ k * φ N` for `0 < k ≤ N`.
Induction on `N`: the step uses `φ k ≤ k * D ^ N`. -/
theorem geomPhi_avg_mono {D : ℚ} (hD : 1 ≤ D) {k : ℕ} (_hk : 0 < k) :
    ∀ N : ℕ, k ≤ N → (N : ℚ) * geomPhi D k ≤ (k : ℚ) * geomPhi D N := by
  intro N hkN
  induction N, hkN using Nat.le_induction with
  | base => exact le_refl _
  | succ N hkN ih =>
    have h1 : geomPhi D k ≤ (k : ℚ) * D ^ N :=
      geomPhi_le_mul_pow hD hkN
    calc ((N + 1 : ℕ) : ℚ) * geomPhi D k
        = (N : ℚ) * geomPhi D k + geomPhi D k := by push_cast; ring
      _ ≤ (k : ℚ) * geomPhi D N + (k : ℚ) * D ^ N := add_le_add ih h1
      _ = (k : ℚ) * geomPhi D (N + 1) := by
          rw [geomPhi_succ]; ring

/-- Secant bound for `φ` (convexity, in the form the concentration
step needs): for `1 ≤ g ≤ N + 1`,
`N * (φ g - 1) ≤ (g - 1) * (φ (N+1) - 1)`. -/
theorem geomPhi_secant {D : ℚ} (hD : 1 ≤ D) {g N : ℕ}
    (hg : 1 ≤ g) (hgN : g ≤ N + 1) :
    (N : ℚ) * (geomPhi D g - 1)
      ≤ ((g : ℚ) - 1) * (geomPhi D (N + 1) - 1) := by
  rcases eq_or_lt_of_le hg with rfl | hg1
  · simp [geomPhi_one]
  · -- `g = k + 1` with `1 ≤ k ≤ N`.
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    have hkN : k ≤ N := by omega
    have havg := geomPhi_avg_mono hD hk N hkN
    have hD0 : (0 : ℚ) ≤ D := by linarith
    have hmul := mul_le_mul_of_nonneg_left havg hD0
    -- `D * (N * φ k) ≤ D * (k * φ N)`; rewrite both sides.
    rw [geomPhi_succ_sub_one, geomPhi_succ_sub_one]
    push_cast
    linarith [hmul]

/-- One stretch: values starting at most `s` and growing by at most
a factor `D` each step sum to at most `s * φ g` over `g` terms. -/
theorem stretch_sum_le {D s : ℚ} (hD : 0 ≤ D) (_hs : 0 ≤ s)
    (x : ℕ → ℚ) (hx0 : x 0 ≤ s)
    (hstep : ∀ t, x (t + 1) ≤ D * x t) (g : ℕ) :
    ∑ t ∈ range g, x t ≤ s * geomPhi D g := by
  have hpt : ∀ t, x t ≤ D ^ t * s := by
    intro t
    induction t with
    | zero => simpa using hx0
    | succ t ih =>
      calc x (t + 1) ≤ D * x t := hstep t
        _ ≤ D * (D ^ t * s) := mul_le_mul_of_nonneg_left ih hD
        _ = D ^ (t + 1) * s := by rw [pow_succ]; ring
  calc ∑ t ∈ range g, x t ≤ ∑ t ∈ range g, D ^ t * s :=
        Finset.sum_le_sum fun t _ => hpt t
    _ = geomPhi D g * s := by rw [geomPhi, Finset.sum_mul]
    _ = s * geomPhi D g := mul_comm _ _

/-- Counting core (extra6 §2): `r` stretches of lengths `g j ≥ 1`
summing to `m`, each starting at most `s` and growing by at most
`D ≥ 1` per step, have total at most `s * G_r`.  In the application
`s = x_(r)`, the stretches start at the `r` smallest blocks, and
the hypothesis `hK` is `K ≤ Σ x_i`; the conclusion is
`K ≤ x_(r) * G_r`, i.e. `x_(r) ≥ K / G_r`.  The segment
decomposition and sorting are hypotheses here, not proved. -/
theorem counting_core {D s Kq : ℚ} {m r : ℕ}
    (hD : 1 ≤ D) (hs : 0 ≤ s) (hr : 1 ≤ r) (hm : r ≤ m)
    (g : Fin r → ℕ) (hg : ∀ j, 1 ≤ g j)
    (hsum : ∑ j, g j = m)
    (x : Fin r → ℕ → ℚ) (hx0 : ∀ j, x j 0 ≤ s)
    (hstep : ∀ j t, x j (t + 1) ≤ D * x j t)
    (hK : Kq ≤ ∑ j, ∑ t ∈ range (g j), x j t) :
    Kq ≤ s * countingG D m r := by
  have hD0 : (0 : ℚ) ≤ D := by linarith
  -- Each stretch, then sum.
  have hstretch : ∑ j, ∑ t ∈ range (g j), x j t
      ≤ s * ∑ j, geomPhi D (g j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      stretch_sum_le hD0 hs (x j) (hx0 j) (hstep j) (g j)
  -- Concentration: `∑ φ (g j) ≤ φ (m - r + 1) + (r - 1)`.
  have hconc : ∑ j, geomPhi D (g j) ≤ countingG D m r := by
    set N := m - r with hN
    have hmr : m - r + 1 = N + 1 := rfl
    by_cases hN0 : N = 0
    · -- Then `m = r` and every `g j = 1`.
      have hmr_eq : m = r := by omega
      have hgj : ∀ j, g j = 1 := by
        intro j
        by_contra hne
        have hgt : 1 < g j := by have := hg j; omega
        have hlt : ∑ _i : Fin r, 1 < ∑ i, g i :=
          Finset.sum_lt_sum (fun i _ => hg i) ⟨j, Finset.mem_univ j, hgt⟩
        simp at hlt
        omega
      have : ∑ j, geomPhi D (g j) = (r : ℚ) := by
        rw [Finset.sum_congr rfl (fun j _ => by rw [hgj j, geomPhi_one])]
        simp
      rw [this, countingG, hmr, hN0]
      simp [geomPhi_one]
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
      -- Each `g j ≤ N + 1`: the other `r - 1` stretches contribute
      -- at least `1` each to the total `m`.
      have hgj_le : ∀ j, g j ≤ N + 1 := by
        intro j
        have herase : ∑ i ∈ Finset.univ.erase j, g i
            ≥ ∑ _i ∈ Finset.univ.erase j, 1 :=
          Finset.sum_le_sum fun i _ => hg i
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at herase
        have hsplit := Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)
        omega
      -- Sum the secant bounds.
      have hsec := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => geomPhi_secant hD (hg j) (hgj_le j))
      -- Rewrite both sides of `hsec`.
      have hsumQ : (∑ j, (g j : ℚ)) = (m : ℚ) := by
        rw [← Nat.cast_sum, hsum]
      have hcard : (∑ _j : Fin r, (1 : ℚ)) = (r : ℚ) := by simp
      have hleft : ∑ j, (N : ℚ) * (geomPhi D (g j) - 1)
          = (N : ℚ) * (∑ j, geomPhi D (g j) - (r : ℚ)) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcard]
      have hright : ∑ j, ((g j : ℚ) - 1) * (geomPhi D (N + 1) - 1)
          = (N : ℚ) * (geomPhi D (N + 1) - 1) := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsumQ, hcard]
        congr 1
        rw [hN]
        exact (Nat.cast_sub hm).symm
      rw [hleft, hright] at hsec
      have hcancel : ∑ j, geomPhi D (g j) - (r : ℚ)
          ≤ geomPhi D (N + 1) - 1 :=
        le_of_mul_le_mul_left hsec (by exact_mod_cast hNpos)
      rw [countingG, hmr]
      linarith
  calc Kq ≤ ∑ j, ∑ t ∈ range (g j), x j t := hK
    _ ≤ s * ∑ j, geomPhi D (g j) := hstretch
    _ ≤ s * countingG D m r :=
        mul_le_mul_of_nonneg_left hconc hs

/-- `G_r` is antitone in `r` (for `1 ≤ r ≤ r' ≤ m`, `D ≥ 1`):
the step drops by `D ^ (m - r) - 1 ≥ 0`.  This is what lets the
`r = 6` level exponent `400` serve for all `r ≥ 6`. -/
theorem countingG_antitone {D : ℚ} (hD : 1 ≤ D) {m r r' : ℕ}
    (hr : 1 ≤ r) (hrr : r ≤ r') (hr'm : r' ≤ m) :
    countingG D m r' ≤ countingG D m r := by
  induction r', hrr using Nat.le_induction with
  | base => exact le_refl _
  | succ k hrk ih =>
    have hk1 : 1 ≤ k := le_trans hr hrk
    have hkm : k < m := by omega
    have hstep : countingG D m (k + 1) ≤ countingG D m k := by
      have h1 : m - k = (m - (k + 1)) + 1 := by omega
      have hpow : (1 : ℚ) ≤ D ^ (m - (k + 1) + 1) := one_le_pow₀ hD
      have hphi : geomPhi D (m - k + 1)
          = geomPhi D (m - (k + 1) + 1) + D ^ (m - (k + 1) + 1) := by
        conv_lhs => rw [show m - k + 1 = (m - (k + 1) + 1) + 1 from by omega]
        exact geomPhi_succ D _
      unfold countingG
      rw [hphi]
      push_cast
      linarith
    exact le_trans hstep (ih (by omega))

/-- `1 ≤ φ n` for `n ≥ 1`, `D ≥ 0` (the `j = 0` term). -/
theorem one_le_geomPhi {D : ℚ} (hD : 0 ≤ D) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ geomPhi D n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := geomPhi_succ_sub_one D k
  have hnn := mul_nonneg hD (geomPhi_nonneg hD k)
  linarith

/-- `0 < G_r` for `1 ≤ r ≤ m`, `D ≥ 1`. -/
theorem countingG_pos {D : ℚ} (hD : 1 ≤ D) {m r : ℕ}
    (hr : 1 ≤ r) (_hm : r ≤ m) :
    0 < countingG D m r := by
  unfold countingG
  have h1 := one_le_geomPhi (by linarith : (0:ℚ) ≤ D)
    (n := m - r + 1) (by omega)
  have h2 : (0:ℚ) ≤ (r : ℚ) - 1 := by
    have : (1:ℚ) ≤ r := by exact_mod_cast hr
    linarith
  linarith

/-- Division form of `counting_core`: `K / G_r ≤ s`, i.e. in the
application `K / G_r ≤ x_(r)`. -/
theorem counting_core_div {D s Kq : ℚ} {m r : ℕ}
    (hD : 1 ≤ D) (hs : 0 ≤ s) (hr : 1 ≤ r) (hm : r ≤ m)
    (g : Fin r → ℕ) (hg : ∀ j, 1 ≤ g j)
    (hsum : ∑ j, g j = m)
    (x : Fin r → ℕ → ℚ) (hx0 : ∀ j, x j 0 ≤ s)
    (hstep : ∀ j t, x j (t + 1) ≤ D * x j t)
    (hK : Kq ≤ ∑ j, ∑ t ∈ range (g j), x j t) :
    Kq / countingG D m r ≤ s := by
  rw [div_le_iff₀ (countingG_pos hD hr hm)]
  have := counting_core hD hs hr hm g hg hsum x hx0 hstep hK
  linarith [this, mul_comm s (countingG D m r)]

/-- Exponent form: if `e * G_r ≤ K₀ ≤ Kq` (the exact level check
of §3 plus the plateau) then `e ≤ s` (in the application
`e ≤ x_(r)`, whence `n_(r) ≥ 2 ^ e - 1` once `x_(r) = log₂ (n_(r)+1)`
is connected, which is not formalized here). -/
theorem level_exponent_le_of_counting {D s Kq e : ℚ} {m r : ℕ}
    (hD : 1 ≤ D) (hs : 0 ≤ s) (hr : 1 ≤ r) (hm : r ≤ m)
    (g : Fin r → ℕ) (hg : ∀ j, 1 ≤ g j)
    (hsum : ∑ j, g j = m)
    (x : Fin r → ℕ → ℚ) (hx0 : ∀ j, x j 0 ≤ s)
    (hstep : ∀ j t, x j (t + 1) ≤ D * x j t)
    (hK : Kq ≤ ∑ j, ∑ t ∈ range (g j), x j t)
    (he : e * countingG D m r ≤ Kq) :
    e ≤ s := by
  have hG := countingG_pos hD hr hm
  have hcore := counting_core hD hs hr hm g hg hsum x hx0 hstep hK
  by_contra hlt
  push Not at hlt
  have := mul_lt_mul_of_pos_right hlt hG
  linarith

/-! ## 3. Exact numerical checks at the extra5 plateau -/

/-- The extra5 plateau for `m_loc = 91` at `X₀ = 2 ^ 71`
(extra5 Part II; proved there on paper modulo cited inputs,
taken as a hypothesis in §4 below). -/
def plateauK0 : ℕ := 205632218873398596256

/-- Integer power checks behind `79 / 50 < δ < 317 / 200` for
`δ = log₂ 3`.  Only the integer inequalities are proved here;
connecting them to `log₂` is not formalized in this file. -/
theorem delta_pow_checks : 2 ^ 79 < 3 ^ 50 ∧ 3 ^ 200 < 2 ^ 317 := by
  norm_num

/-- Level exponents at the plateau: `e * G_r ≤ K₀`, i.e.
`e ≤ K₀ / G_r ≤ x_(r)`, for `D = 317 / 200`, `m = 91` and
`(r, e) = (1,75), (2,119), (3,189), (4,300), (5,476), (6,400)`.
Together with `countingG_antitone`, the last gives exponent
`≥ 400` for every `r ≥ 6`.  Exact rational arithmetic. -/
theorem level_exponent_bounds :
    (75 : ℚ) * countingG (317 / 200) 91 1 ≤ plateauK0
    ∧ (119 : ℚ) * countingG (317 / 200) 91 2 ≤ plateauK0
    ∧ (189 : ℚ) * countingG (317 / 200) 91 3 ≤ plateauK0
    ∧ (300 : ℚ) * countingG (317 / 200) 91 4 ≤ plateauK0
    ∧ (476 : ℚ) * countingG (317 / 200) 91 5 ≤ plateauK0
    ∧ (400 : ℚ) * countingG (317 / 200) 91 6 ≤ plateauK0 := by
  unfold countingG plateauK0
  rw [geomPhi_eq (by norm_num : (317 / 200 : ℚ) ≠ 1),
    geomPhi_eq (by norm_num : (317 / 200 : ℚ) ≠ 1),
    geomPhi_eq (by norm_num : (317 / 200 : ℚ) ≠ 1),
    geomPhi_eq (by norm_num : (317 / 200 : ℚ) ≠ 1),
    geomPhi_eq (by norm_num : (317 / 200 : ℚ) ≠ 1),
    geomPhi_eq (by norm_num : (317 / 200 : ℚ) ≠ 1)]
  norm_num

/-- The explicit `S` bound sum of extra6 §3, as a rational:
terms `3 / (2^e - 1)` for `e = 75, 119, 189, 300`, and the
remaining `87` terms capped at exponent `400`. -/
def sBound91 : ℚ :=
  3 / (2 ^ 75 - 1) + 3 / (2 ^ 119 - 1) + 3 / (2 ^ 189 - 1)
    + 3 / (2 ^ 300 - 1) + 87 * (3 / (2 ^ 400 - 1))

/-- `S ≤ 8 / 10 ^ 23` (extra6: `S ≤ 7.940934… · 10⁻²³`), exact. -/
theorem explicit_S_bound : sBound91 ≤ 8 / 10 ^ 23 := by
  unfold sBound91
  norm_num

/-- The exact Farey certificate of extra6 §3: `r / s` with
`s = 7941964418702608664581`, determinant-1 neighbours
`pL / qL` and `pR / qR` (the latter is the plateau fraction
`325919355854421968365 / K₀`), and `r, s` coprime.  Only this
integer data is proved here; that `pL / qL < δ` and
`δ + E < pR / qR` for `δ = log₂ 3` are enclosure inputs,
hypotheses in §4. -/
theorem farey_certificate_constants :
    12587715785705330118969 * 7736332199829210068325
      = 12261796429850908150604 * 7941964418702608664581 + 1
    ∧ 325919355854421968365 * 7941964418702608664581
      = 12587715785705330118969 * 205632218873398596256 + 1
    ∧ Nat.Coprime 12587715785705330118969 7941964418702608664581 := by
  have hdet : 12587715785705330118969 * 7736332199829210068325
      = 12261796429850908150604 * 7941964418702608664581 + 1 := by norm_num
  -- Coprimality from the determinant (Bezout), not kernel `decide`
  -- on ~10^22 literals (see scripts/lean_perf_guard.py).
  have hcop : Nat.Coprime 12587715785705330118969 7941964418702608664581 := by
    unfold Nat.Coprime
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd 12587715785705330118969 7941964418702608664581
        ∣ 12587715785705330118969 * 7736332199829210068325 :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have h2 : Nat.gcd 12587715785705330118969 7941964418702608664581
        ∣ 12261796429850908150604 * 7941964418702608664581 :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have hsub := Nat.dvd_sub h1 h2
    rwa [hdet, Nat.add_sub_cancel_left] at hsub
  refine ⟨by norm_num, by norm_num, hcop⟩

/-- Coarse evaluation of the cited Simons–de Weger upper bound
at `m_loc = 91` with `δ ≤ 317 / 200`:
`(14784/10000) * 91 * (317/200) ^ 91 < s_new`, exact.  (The
formula `K < 1.4784 * m_loc * δ ^ m_loc` itself is cited,
a hypothesis in §4.) -/
theorem upper_bound_coarse_lt :
    (14784 : ℚ) / 10000 * 91 * (317 / 200) ^ 91
      < 7941964418702608664581 := by
  norm_num

/-! ## 4. Conditional assembly of the final extra6 step

Every cited or not-yet-formalized input is an explicit hypothesis:
the extra5 plateau, the `S` bound, `69/100 ≤ l` (for `l = ln 2`),
the interval from `(*)` with `E = S / (3 * K * l)`, the `δ`
enclosure bounds, and the cited SdW upper bound.  What Lean
proves is that these inputs are jointly contradictory, via the
Farey certificate of §1 and the exact numerics of §3. -/

/-- Error bound: `S ≤ sBound91`, `K ≥ K₀`, `l ≥ 69/100` give
`E = S / (3 * K * l) ≤ 19 / 10 ^ 44` (extra6: `E ≤ 1.857093…·10⁻⁴³`;
the slack absorbs `ln 2 ≥ 69/100` in place of the sharper
enclosure used there). -/
theorem error_bound_of_S {S E l : ℝ} {K : ℕ}
    (hS : S ≤ (sBound91 : ℝ)) (hK : plateauK0 ≤ K)
    (hl : 69 / 100 ≤ l) (hE : E = S / (3 * K * l)) :
    E ≤ 19 / 10 ^ 44 := by
  have hS' : S ≤ 8 / 10 ^ 23 := by
    have hcast : (sBound91 : ℝ) ≤ ((8 / 10 ^ 23 : ℚ) : ℝ) := by
      exact_mod_cast explicit_S_bound
    push_cast at hcast
    linarith
  have hKpos : (0 : ℝ) < K := by
    have : (0 : ℝ) < plateauK0 := by unfold plateauK0; norm_num
    have hK' : (plateauK0 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hlpos : (0 : ℝ) < l := by linarith
  have hden : (0 : ℝ) < 3 * K * l := by positivity
  rw [hE, div_le_iff₀ hden]
  -- `S ≤ 8/10^23 ≤ (19/10^44) * (3 * K₀ * 69/100) ≤ (19/10^44) * (3 * K * l)`
  have hK' : (plateauK0 : ℝ) ≤ K := by exact_mod_cast hK
  have hmono : (19 / 10 ^ 44 : ℝ) * (3 * plateauK0 * (69 / 100))
      ≤ (19 / 10 ^ 44) * (3 * K * l) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h1 : (3 : ℝ) * plateauK0 * (69 / 100) ≤ 3 * K * (69 / 100) := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      linarith
    have h2 : (3 : ℝ) * K * (69 / 100) ≤ 3 * K * l := by
      apply mul_le_mul_of_nonneg_left hl
      positivity
    linarith
  have hnum : (8 / 10 ^ 23 : ℝ)
      ≤ (19 / 10 ^ 44) * (3 * plateauK0 * (69 / 100)) := by
    unfold plateauK0
    norm_num
  linarith

/-- Final extra6 step, conditional form: the hypotheses below
(the extra5 plateau, the `S` bound, `(*)` as the interval for
`A / K`, the `δ` enclosure, and the cited SdW upper bound at
`m_loc = 91`) are jointly contradictory.  Hence no cycle with
`m_loc = 91` satisfies all of them; discharging the hypotheses
is exactly the cited-input / not-yet-formalized part.  Hercher's
Theorem 21 is not used. -/
theorem m91_final_conditional {K A : ℕ} {S E l δ : ℝ}
    (hK0 : plateauK0 ≤ K)
    (hS : S ≤ (sBound91 : ℝ))
    (hl : 69 / 100 ≤ l)
    (hE : E = S / (3 * K * l))
    (hL : (12261796429850908150604 : ℝ) / 7736332199829210068325 < δ)
    (hA1 : δ < (A : ℝ) / K)
    (hA2 : (A : ℝ) / K < δ + E)
    (hR : δ + 19 / 10 ^ 44
      < (325919355854421968365 : ℝ) / 205632218873398596256)
    (hδ0 : 0 ≤ δ)
    (hδD : δ ≤ 317 / 200)
    (hupper : (K : ℝ) < 14784 / 10000 * 91 * δ ^ 91) :
    False := by
  have hKpos : 0 < K := by
    unfold plateauK0 at hK0
    omega
  have hEbound : E ≤ 19 / 10 ^ 44 := error_bound_of_S hS hK0 hl hE
  -- Cross-multiplied neighbour inequalities in naturals.
  have hLnat : 12261796429850908150604 * K
      < A * 7736332199829210068325 := by
    have hreal : (12261796429850908150604 : ℝ) / 7736332199829210068325
        < (A : ℝ) / K := lt_trans hL hA1
    rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hKpos)] at hreal
    have hcast : ((12261796429850908150604 * K : ℕ) : ℝ)
        < ((A * 7736332199829210068325 : ℕ) : ℝ) := by
      push_cast
      linarith [hreal]
    exact_mod_cast hcast
  have hRnat : A * 205632218873398596256
      < 325919355854421968365 * K := by
    have hreal : (A : ℝ) / K
        < (325919355854421968365 : ℝ) / 205632218873398596256 := by
      have : δ + E ≤ δ + 19 / 10 ^ 44 := by linarith
      exact lt_of_lt_of_le hA2 (le_trans this (le_of_lt hR))
    rw [div_lt_div_iff₀ (by exact_mod_cast hKpos) (by norm_num)] at hreal
    have hcast : ((A * 205632218873398596256 : ℕ) : ℝ)
        < ((325919355854421968365 * K : ℕ) : ℝ) := by
      push_cast
      linarith [hreal]
    exact_mod_cast hcast
  obtain ⟨hdetL, hdetR, hcop⟩ := farey_certificate_constants
  have hsK : 7941964418702608664581 ≤ K :=
    farey_certificate_denominator hKpos hdetL hdetR hcop hLnat hRnat
  -- But the cited upper bound, with `δ ≤ 317/200`, puts `K` below `s`.
  have hpow : δ ^ 91 ≤ (317 / 200 : ℝ) ^ 91 :=
    pow_le_pow_left₀ hδ0 hδD 91
  have hupper' : (K : ℝ)
      ≤ 14784 / 10000 * 91 * (317 / 200 : ℝ) ^ 91 := by
    have hmono : (14784 / 10000 * 91 : ℝ) * δ ^ 91
        ≤ (14784 / 10000 * 91) * (317 / 200 : ℝ) ^ 91 :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    linarith [hupper, hmono]
  have hcoarse : (14784 / 10000 * 91 * (317 / 200 : ℝ) ^ 91)
      < 7941964418702608664581 := by
    have hcast : ((14784 / 10000 * 91 * (317 / 200) ^ 91 : ℚ) : ℝ)
        < ((7941964418702608664581 : ℕ) : ℝ) := by
      exact_mod_cast upper_bound_coarse_lt
    push_cast at hcast
    linarith [hcast]
  have hsK' : (7941964418702608664581 : ℝ) ≤ K := by exact_mod_cast hsK
  linarith

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.farey_between
#print axioms CollatzFormal.farey_certificate_denominator
#print axioms CollatzFormal.counting_core
#print axioms CollatzFormal.countingG_antitone
#print axioms CollatzFormal.counting_core_div
#print axioms CollatzFormal.level_exponent_le_of_counting
#print axioms CollatzFormal.level_exponent_bounds
#print axioms CollatzFormal.explicit_S_bound
#print axioms CollatzFormal.farey_certificate_constants
#print axioms CollatzFormal.upper_bound_coarse_lt
#print axioms CollatzFormal.error_bound_of_S
#print axioms CollatzFormal.m91_final_conditional
