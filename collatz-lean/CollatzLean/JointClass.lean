/-
Track C, 29 December 2026 (extra session 6): the joint residue class
of a full block transition, building on `NextRun.lean`.

A block transition with parameters `(t, s, r)`, `s ≥ 1`, is: maximal
run length `t` (odd-cofactor form `x + 1 = 2 ^ (t + 1) * u`, `u` odd),
ending exponent `s + 1`, and next run length at least `r`
(`BlockAtLeast`), resp. exactly `r` (`BlockExact`).

Key point: the single divisibility from `NextRun.lean`,
`2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1`, already encodes the
ending exponent as well as the next run length.  Indeed it gives
`3 ^ (t + 1) * u - 1 = 2 ^ s * (2 ^ (r + 1) * k - 1)` with the second
factor odd, so `run_end_unique` forces the ending exponent to be
exactly `s + 1` (`blockAtLeast_of_dvd`), and then `next_run_iff_dvd`
gives the next run.  Hence (`blockAtLeast_iff_exists_dvd`) a block
transition is exactly: an odd cofactor `u` satisfying that one
divisibility.  For exact next run length `r` the pair of
divisibilities (holds at `r + 1 + s`, fails at `r + 1 + s + 1`) is
likewise a single shifted divisibility
`2 ^ (r + 1 + s + 1) ∣ 3 ^ (t + 1) * u + (2 ^ s + 2 ^ (r + 1 + s) - 1)`
(`exact_dvd_iff_shifted`: `v2 (E) = m` iff `2 ^ (m + 1) ∣ E + 2 ^ m`).

Main results (`blockAtLeast_residue_class`,
`blockExact_residue_class`): for every `t`, `s ≥ 1`, `r` there is a
single residue class `c` modulo `2 ^ (t + s + r + 2)` such that an
odd positive `x` has block parameters `(t, s, r)` with next run
length at least `r` iff `x % 2 ^ (t + s + r + 2) = c`; and a single
class modulo `2 ^ (t + s + r + 3)` for next run length exactly `r`.
The exponent is `t + 1` (from `x + 1 = 2 ^ (t + 1) * u`) plus
`r + 1 + s` (the `u`-class from `next_run_u_unique_mod`), resp. one
more for the exact case.  Uniqueness and existence are both part of
the iff: the class is nonempty (`exists_next_run_exact` supplies a
representative) and every member of the class realizes the
parameters.  Density is not formalized; this is the finite
residue-class statement from which a density would follow.

Imports: only `CollatzLean.NextRun` (specific Mathlib modules
transitively, never all of Mathlib).  Infrastructure about one full
block transition; not a proof of Collatz.
-/

import CollatzLean.NextRun

namespace CollatzFormal

/-! ## Block transitions -/

/-- Block transition with parameters `(t, s, r)`: maximal run length
`t` in odd-cofactor form (`x + 1 = 2 ^ (t + 1) * u`, `u` odd), ending
exponent `s + 1`, and next run length at least `r`. -/
def BlockAtLeast (t s r x : Nat) : Prop :=
  x % 2 = 1 ∧ 0 < x
    ∧ (∃ u : Nat, u % 2 = 1 ∧ x + 1 = 2 ^ (t + 1) * u)
    ∧ accelExp (accel^[t] x) = s + 1
    ∧ ∀ i < r, accelExp (accel^[i] (accel^[t + 1] x)) = 1

/-- Block transition with next run length exactly `r`. -/
def BlockExact (t s r x : Nat) : Prop :=
  BlockAtLeast t s r x
    ∧ ¬ ∀ i < r + 1, accelExp (accel^[i] (accel^[t + 1] x)) = 1

/-- The odd-cofactor form really is a maximal run of length `t`:
the first `t` steps have exponent `1`, but not the first `t + 1`. -/
theorem blockAtLeast_maximal_run {t s r x : Nat}
    (h : BlockAtLeast t s r x) :
    (∀ i < t, accelExp (accel^[i] x) = 1)
      ∧ ¬ ∀ i < t + 1, accelExp (accel^[i] x) = 1 := by
  obtain ⟨hxodd, hxpos, ⟨u, huodd, hxu⟩, _ha, _hnext⟩ := h
  refine ⟨(accel_run_iff_dvd t x hxodd hxpos).mpr ⟨u, hxu⟩, ?_⟩
  intro hrun
  exact not_dvd_pow_succ_of_odd_cofactor huodd hxu
    ((accel_run_iff_dvd (t + 1) x hxodd hxpos).mp hrun)

/-- Odd cofactor form gives `x` odd and positive. -/
theorem odd_pos_of_odd_cofactor {t x u : Nat}
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    x % 2 = 1 ∧ 0 < x := by
  have hu1 : 1 ≤ u := by omega
  have hw : 2 ^ (t + 1) * u = 2 * (2 ^ t * u) := by
    rw [Nat.pow_succ]; ring
  have hge : 2 ≤ 2 ^ (t + 1) * u := by
    have h1 : 2 * 1 ≤ 2 ^ (t + 1) * u :=
      Nat.mul_le_mul (two_le_pow_two_of_one_le (by omega)) hu1
    omega
  omega

/-! ## One divisibility encodes the whole block -/

/-- From a block transition to the divisibility of `NextRun.lean`
(via `next_run_iff_dvd` and the ending-step equation). -/
theorem dvd_of_blockAtLeast {t s r x u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u)
    (ha : accelExp (accel^[t] x) = s + 1)
    (hnext : ∀ i < r, accelExp (accel^[i] (accel^[t + 1] x)) = 1) :
    2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1 := by
  have hkey : 2 ^ s * accel^[t + 1] x + 1 = 3 ^ (t + 1) * u := by
    have h := run_end_step_add_one_eq hxodd hxpos huodd hxu
    rw [ha] at h
    simpa using h
  exact (next_run_iff_dvd hxodd hxpos hkey).mp hnext

/-- Conversely, the single divisibility
`2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1` forces both the
ending exponent `s + 1` and next run length at least `r`: writing
the quotient as `k`, one gets
`3 ^ (t + 1) * u - 1 = 2 ^ s * (2 ^ (r + 1) * k - 1)` with
`2 ^ (r + 1) * k - 1` odd, so `run_end_unique` applies. -/
theorem blockAtLeast_of_dvd {t s r x u : Nat} (hs : 1 ≤ s)
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u)
    (hdvd : 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1) :
    BlockAtLeast t s r x := by
  obtain ⟨k, hk⟩ := hdvd
  have hu1 : 1 ≤ u := by omega
  have hApos : 1 ≤ 3 ^ (t + 1) * u :=
    Nat.mul_pos (Nat.pow_pos (by omega)) hu1
  have hs2 : 2 ≤ 2 ^ s := two_le_pow_two_of_one_le hs
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0] at hk; omega
    · exact hkpos
  have hQpos : 0 < 2 ^ (r + 1) * k :=
    Nat.mul_pos (Nat.pow_pos (by omega)) hkpos
  have hyodd : (2 ^ (r + 1) * k - 1) % 2 = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ (r + 1) * k = 2 * w :=
      ⟨2 ^ r * k, by rw [Nat.pow_succ]; ring⟩
    rw [hw]
    omega
  have hy_eq : 2 ^ s * (2 ^ (r + 1) * k - 1) = 3 ^ (t + 1) * u - 1 := by
    have hfact : 2 ^ (r + 1 + s) * k = 2 ^ s * (2 ^ (r + 1) * k) := by
      rw [show r + 1 + s = s + (r + 1) by omega, Nat.pow_add]; ring
    have hKy : 2 ^ (r + 1) * k = (2 ^ (r + 1) * k - 1) + 1 := by omega
    rw [hKy] at hfact
    have hdist : 2 ^ s * ((2 ^ (r + 1) * k - 1) + 1)
        = 2 ^ s * (2 ^ (r + 1) * k - 1) + 2 ^ s := by ring
    omega
  obtain ⟨ha, hq⟩ := run_end_unique hxodd hxpos huodd hxu hs hyodd hy_eq
  have hkey : 2 ^ s * accel^[t + 1] x + 1 = 3 ^ (t + 1) * u := by
    rw [hq]; omega
  exact ⟨hxodd, hxpos, ⟨u, huodd, hxu⟩, ha,
    (next_run_iff_dvd hxodd hxpos hkey).mpr ⟨k, hk⟩⟩

/-- A block transition is exactly an odd cofactor satisfying the one
divisibility: the constraints on `(t, s, r)` combine into
`x + 1 = 2 ^ (t + 1) * u` with `u` odd and
`2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1`. -/
theorem blockAtLeast_iff_exists_dvd {t s r x : Nat} (hs : 1 ≤ s) :
    BlockAtLeast t s r x
      ↔ ∃ u : Nat, u % 2 = 1 ∧ x + 1 = 2 ^ (t + 1) * u
          ∧ 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1 := by
  constructor
  · intro h
    obtain ⟨hxodd, hxpos, ⟨u, huodd, hxu⟩, ha, hnext⟩ := h
    exact ⟨u, huodd, hxu,
      dvd_of_blockAtLeast hxodd hxpos huodd hxu ha hnext⟩
  · rintro ⟨u, huodd, hxu, hdvd⟩
    obtain ⟨hxodd, hxpos⟩ := odd_pos_of_odd_cofactor huodd hxu
    exact blockAtLeast_of_dvd hs hxodd hxpos huodd hxu hdvd

/-- Exact next run length as one shifted divisibility:
`2 ^ m ∣ E` but `2 ^ (m + 1) ∤ E` (with `m = r + 1 + s`,
`E = 3 ^ (t + 1) * u + 2 ^ s - 1`) iff
`2 ^ (m + 1) ∣ 3 ^ (t + 1) * u + (2 ^ s + 2 ^ m - 1)`, i.e.
`2 ^ (m + 1) ∣ E + 2 ^ m`. -/
theorem exact_dvd_iff_shifted {t s r u : Nat} :
    (2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1
        ∧ ¬ 2 ^ (r + 1 + s + 1) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1)
      ↔ 2 ^ (r + 1 + s + 1)
          ∣ 3 ^ (t + 1) * u + (2 ^ s + 2 ^ (r + 1 + s) - 1) := by
  have hs1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
  have hmpos : 0 < 2 ^ (r + 1 + s) := Nat.pow_pos (by omega)
  have hF : 3 ^ (t + 1) * u + (2 ^ s + 2 ^ (r + 1 + s) - 1)
      = (3 ^ (t + 1) * u + 2 ^ s - 1) + 2 ^ (r + 1 + s) := by omega
  constructor
  · rintro ⟨⟨k, hk⟩, hnot⟩
    have hkodd : k % 2 = 1 := by
      by_contra hkpar
      apply hnot
      obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      refine ⟨j, ?_⟩
      rw [hk, hj,
        show r + 1 + s + 1 = (r + 1 + s) + 1 from rfl, Nat.pow_succ]
      ring
    obtain ⟨j, hj⟩ : ∃ j, k + 1 = 2 * j := ⟨(k + 1) / 2, by omega⟩
    refine ⟨j, ?_⟩
    rw [hF, hk]
    calc 2 ^ (r + 1 + s) * k + 2 ^ (r + 1 + s)
        = 2 ^ (r + 1 + s) * (k + 1) := by ring
      _ = 2 ^ (r + 1 + s + 1) * j := by
            rw [hj, show r + 1 + s + 1 = (r + 1 + s) + 1 from rfl,
              Nat.pow_succ]
            ring
  · rintro ⟨j, hj⟩
    rw [hF] at hj
    have hj' : (3 ^ (t + 1) * u + 2 ^ s - 1) + 2 ^ (r + 1 + s)
        = 2 ^ (r + 1 + s) * (2 * j) := by
      rw [hj, show r + 1 + s + 1 = (r + 1 + s) + 1 from rfl,
        Nat.pow_succ]
      ring
    constructor
    · refine ⟨2 * j - 1, ?_⟩
      have hdist : 2 ^ (r + 1 + s) * (2 * j - 1)
          = 2 ^ (r + 1 + s) * (2 * j) - 2 ^ (r + 1 + s) := by
        rw [Nat.mul_sub, Nat.mul_one]
      omega
    · rintro ⟨j', hj'eq⟩
      have hdvd2 : 2 ^ (r + 1 + s + 1) ∣ 2 ^ (r + 1 + s) := by
        refine ⟨j - j', ?_⟩
        rw [Nat.mul_sub]
        omega
      have hle := Nat.le_of_dvd hmpos hdvd2
      rw [show r + 1 + s + 1 = (r + 1 + s) + 1 from rfl,
        Nat.pow_succ] at hle
      omega

/-- Exact block transition as one shifted divisibility on the odd
cofactor. -/
theorem blockExact_iff_exists_shifted_dvd {t s r x : Nat} (hs : 1 ≤ s) :
    BlockExact t s r x
      ↔ ∃ u : Nat, u % 2 = 1 ∧ x + 1 = 2 ^ (t + 1) * u
          ∧ 2 ^ (r + 1 + s + 1)
              ∣ 3 ^ (t + 1) * u + (2 ^ s + 2 ^ (r + 1 + s) - 1) := by
  constructor
  · intro h
    obtain ⟨hxodd, hxpos, ⟨u, huodd, hxu⟩, ha, hnext⟩ := h.1
    have hdvd := dvd_of_blockAtLeast hxodd hxpos huodd hxu ha hnext
    have hnot : ¬ 2 ^ (r + 1 + s + 1)
        ∣ 3 ^ (t + 1) * u + 2 ^ s - 1 := by
      intro hdvd1
      apply h.2
      have hdvd1' : 2 ^ ((r + 1) + 1 + s)
          ∣ 3 ^ (t + 1) * u + 2 ^ s - 1 := by
        rwa [show (r + 1) + 1 + s = r + 1 + s + 1 by omega]
      exact (blockAtLeast_of_dvd (r := r + 1) hs hxodd hxpos huodd hxu
        hdvd1').2.2.2.2
    exact ⟨u, huodd, hxu, exact_dvd_iff_shifted.mp ⟨hdvd, hnot⟩⟩
  · rintro ⟨u, huodd, hxu, hshift⟩
    obtain ⟨hdvd, hnot⟩ := exact_dvd_iff_shifted.mpr hshift
    obtain ⟨hxodd, hxpos⟩ := odd_pos_of_odd_cofactor huodd hxu
    have hblock := blockAtLeast_of_dvd hs hxodd hxpos huodd hxu hdvd
    refine ⟨hblock, ?_⟩
    intro hnext1
    apply hnot
    have hdvd1 := dvd_of_blockAtLeast (r := r + 1) hxodd hxpos huodd hxu
      hblock.2.2.2.1 hnext1
    rwa [show (r + 1) + 1 + s = r + 1 + s + 1 by omega] at hdvd1

/-! ## Congruence transfer between `x` and the cofactor `u` -/

/-- Equal residues with an ordering give an explicit difference. -/
theorem exists_add_mul_of_mod_eq_le {M a b : Nat} (_hM : 0 < M)
    (hab : a ≤ b) (h : a % M = b % M) : ∃ c : Nat, b = a + M * c := by
  refine ⟨b / M - a / M, ?_⟩
  have ha := Nat.div_add_mod a M
  have hb := Nat.div_add_mod b M
  have hdist : M * (b / M - a / M) = M * (b / M) - M * (a / M) :=
    Nat.mul_sub M (b / M) (a / M)
  omega

/-- Uniqueness of the `u`-class for a general affine divisibility
`2 ^ N ∣ 3 ^ (t + 1) * u + d` (the argument of
`next_run_u_unique_mod`, abstracted; used for the shifted exact
divisibility). -/
theorem u_unique_mod_of_dvd {t N d u₁ u₂ : Nat}
    (h₁ : 2 ^ N ∣ 3 ^ (t + 1) * u₁ + d)
    (h₂ : 2 ^ N ∣ 3 ^ (t + 1) * u₂ + d) :
    u₁ % 2 ^ N = u₂ % 2 ^ N := by
  have key : ∀ {a b : Nat}, a ≤ b →
      2 ^ N ∣ 3 ^ (t + 1) * a + d → 2 ^ N ∣ 3 ^ (t + 1) * b + d →
      a % 2 ^ N = b % 2 ^ N := by
    intro a b hab ha hb
    have hdvd : 2 ^ N ∣ 3 ^ (t + 1) * (b - a) :=
      dvd_mul_sub_of_dvd_add hab ha hb
    obtain ⟨c, hc⟩ := pow_two_dvd_of_three_pow_mul hdvd
    have hb_eq : b = a + 2 ^ N * c := by omega
    rw [hb_eq, Nat.add_mul_mod_self_left]
  rcases Nat.le_total u₁ u₂ with hle | hle
  · exact key hle h₁ h₂
  · exact (key hle h₂ h₁).symm

/-- An affine divisibility `2 ^ N ∣ A * u + d` depends only on
`u % 2 ^ N`. -/
theorem dvd_add_of_mod_eq {N A d u₁ u₂ : Nat}
    (h : 2 ^ N ∣ A * u₁ + d) (hu : u₁ % 2 ^ N = u₂ % 2 ^ N) :
    2 ^ N ∣ A * u₂ + d := by
  obtain ⟨k, hk⟩ := h
  rcases Nat.le_total u₁ u₂ with hle | hle
  · obtain ⟨c, hc⟩ := exists_add_mul_of_mod_eq_le
      (Nat.pow_pos (by omega)) hle hu
    refine ⟨k + A * c, ?_⟩
    have hexp : A * u₂ + d = (A * u₁ + d) + 2 ^ N * (A * c) := by
      rw [hc]; ring
    rw [hexp, hk]; ring
  · obtain ⟨c, hc⟩ := exists_add_mul_of_mod_eq_le
      (Nat.pow_pos (by omega)) hle hu.symm
    refine ⟨k - A * c, ?_⟩
    have hexp : A * u₁ + d = (A * u₂ + d) + 2 ^ N * (A * c) := by
      rw [hc]; ring
    rw [Nat.mul_sub]
    omega

/-- `u₁ ≡ u₂ (mod 2 ^ N)` lifts to
`x₁ ≡ x₂ (mod 2 ^ (t + 1 + N))` for `xᵢ + 1 = 2 ^ (t + 1) * uᵢ`. -/
theorem x_mod_eq_of_u_mod_eq {t N x₁ x₂ u₁ u₂ : Nat}
    (hx₁ : x₁ + 1 = 2 ^ (t + 1) * u₁)
    (hx₂ : x₂ + 1 = 2 ^ (t + 1) * u₂)
    (hu : u₁ % 2 ^ N = u₂ % 2 ^ N) :
    x₁ % 2 ^ (t + 1 + N) = x₂ % 2 ^ (t + 1 + N) := by
  have hfact : ∀ c : Nat, 2 ^ (t + 1 + N) * c
      = 2 ^ (t + 1) * (2 ^ N * c) := by
    intro c
    rw [Nat.pow_add]; ring
  rcases Nat.le_total u₁ u₂ with hle | hle
  · obtain ⟨c, hc⟩ := exists_add_mul_of_mod_eq_le
      (Nat.pow_pos (by omega)) hle hu
    have hfactc := hfact c
    have hx₂eq : x₂ = x₁ + 2 ^ (t + 1 + N) * c := by
      have hexp : 2 ^ (t + 1) * u₂
          = 2 ^ (t + 1) * u₁ + 2 ^ (t + 1) * (2 ^ N * c) := by
        rw [hc]; ring
      omega
    rw [hx₂eq, Nat.add_mul_mod_self_left]
  · obtain ⟨c, hc⟩ := exists_add_mul_of_mod_eq_le
      (Nat.pow_pos (by omega)) hle hu.symm
    have hfactc := hfact c
    have hx₁eq : x₁ = x₂ + 2 ^ (t + 1 + N) * c := by
      have hexp : 2 ^ (t + 1) * u₁
          = 2 ^ (t + 1) * u₂ + 2 ^ (t + 1) * (2 ^ N * c) := by
        rw [hc]; ring
      omega
    rw [hx₁eq, Nat.add_mul_mod_self_left]

/-- Conversely, `x₁ ≡ x₂ (mod 2 ^ (t + 1 + N))` descends to
`u₁ ≡ u₂ (mod 2 ^ N)`. -/
theorem u_mod_eq_of_x_mod_eq {t N x₁ x₂ u₁ u₂ : Nat}
    (hx₁ : x₁ + 1 = 2 ^ (t + 1) * u₁)
    (hx₂ : x₂ + 1 = 2 ^ (t + 1) * u₂)
    (hx : x₁ % 2 ^ (t + 1 + N) = x₂ % 2 ^ (t + 1 + N)) :
    u₁ % 2 ^ N = u₂ % 2 ^ N := by
  have hfact : ∀ c : Nat, 2 ^ (t + 1 + N) * c
      = 2 ^ (t + 1) * (2 ^ N * c) := by
    intro c
    rw [Nat.pow_add]; ring
  have hcancel : ∀ {a b : Nat}, 2 ^ (t + 1) * a = 2 ^ (t + 1) * b
      → a = b :=
    fun h => Nat.mul_left_cancel (Nat.pow_pos (by omega)) h
  rcases Nat.le_total x₁ x₂ with hle | hle
  · obtain ⟨c, hc⟩ := exists_add_mul_of_mod_eq_le
      (Nat.pow_pos (by omega)) hle hx
    have hfactc := hfact c
    have hu₂eq : u₂ = u₁ + 2 ^ N * c := by
      apply hcancel
      have hexp : 2 ^ (t + 1) * (u₁ + 2 ^ N * c)
          = 2 ^ (t + 1) * u₁ + 2 ^ (t + 1) * (2 ^ N * c) := by ring
      omega
    rw [hu₂eq, Nat.add_mul_mod_self_left]
  · obtain ⟨c, hc⟩ := exists_add_mul_of_mod_eq_le
      (Nat.pow_pos (by omega)) hle hx.symm
    have hfactc := hfact c
    have hu₁eq : u₁ = u₂ + 2 ^ N * c := by
      apply hcancel
      have hexp : 2 ^ (t + 1) * (u₂ + 2 ^ N * c)
          = 2 ^ (t + 1) * u₂ + 2 ^ (t + 1) * (2 ^ N * c) := by ring
      omega
    rw [hu₁eq, Nat.add_mul_mod_self_left]

/-- Any `x` in the residue class of a cofactor-form `x₀` modulo
`2 ^ (t + 1 + N)` itself has a cofactor: `x + 1 = 2 ^ (t + 1) * u`
for some `u`. -/
theorem exists_cofactor_of_mod_eq {t N x x₀ u₀ : Nat}
    (hx₀ : x₀ + 1 = 2 ^ (t + 1) * u₀)
    (hx : x % 2 ^ (t + 1 + N) = x₀ % 2 ^ (t + 1 + N)) :
    ∃ u : Nat, x + 1 = 2 ^ (t + 1) * u := by
  have hfact : ∀ c : Nat, 2 ^ (t + 1 + N) * c
      = 2 ^ (t + 1) * (2 ^ N * c) := by
    intro c
    rw [Nat.pow_add]; ring
  rcases Nat.le_total x₀ x with hle | hle
  · obtain ⟨c, hc⟩ := exists_add_mul_of_mod_eq_le
      (Nat.pow_pos (by omega)) hle hx.symm
    have hfactc := hfact c
    refine ⟨u₀ + 2 ^ N * c, ?_⟩
    have hexp : 2 ^ (t + 1) * (u₀ + 2 ^ N * c)
        = 2 ^ (t + 1) * u₀ + 2 ^ (t + 1) * (2 ^ N * c) := by ring
    omega
  · obtain ⟨c, hc⟩ := exists_add_mul_of_mod_eq_le
      (Nat.pow_pos (by omega)) hle hx
    have hfactc := hfact c
    refine ⟨u₀ - 2 ^ N * c, ?_⟩
    rw [Nat.mul_sub]
    omega

/-- Parity is read off any higher power-of-two residue. -/
theorem mod_two_of_mod_pow_two {N x : Nat} (hN : 1 ≤ N) :
    (x % 2 ^ N) % 2 = x % 2 := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  apply Nat.mod_mod_of_dvd
  refine ⟨2 ^ N', ?_⟩
  rw [Nat.pow_succ]; ring

/-! ## Existence of representatives -/

/-- Every `(t, s, r)` with `s ≥ 1` is realized by an exact block
transition (packaging `exists_next_run_exact`). -/
theorem exists_blockExact (t s r : Nat) (hs : 1 ≤ s) :
    ∃ x : Nat, BlockExact t s r x := by
  obtain ⟨u, x, huodd, _hupos, hxodd, hxpos, hxu, ha, hnext, hnot⟩ :=
    exists_next_run_exact t s r hs
  exact ⟨x, ⟨hxodd, hxpos, ⟨u, huodd, hxu⟩, ha, hnext⟩, hnot⟩

/-- Every `(t, s, r)` with `s ≥ 1` is realized by a block transition
with next run length at least `r`. -/
theorem exists_blockAtLeast (t s r : Nat) (hs : 1 ≤ s) :
    ∃ x : Nat, BlockAtLeast t s r x := by
  obtain ⟨x, hx⟩ := exists_blockExact t s r hs
  exact ⟨x, hx.1⟩

/-! ## The joint residue classes -/

/-- **Joint residue class, at-least form.**  For every `t`, `s ≥ 1`,
`r` there is a single odd residue `c` modulo `2 ^ (t + s + r + 2)`
such that `x` has maximal run length `t`, ending exponent `s + 1`
and next run length at least `r` iff `x % 2 ^ (t + s + r + 2) = c`.
Uniqueness and realizability of every member are both included. -/
theorem blockAtLeast_residue_class (t s r : Nat) (hs : 1 ≤ s) :
    ∃ c : Nat, c < 2 ^ (t + s + r + 2) ∧ c % 2 = 1
      ∧ ∀ x : Nat, BlockAtLeast t s r x
          ↔ x % 2 ^ (t + s + r + 2) = c := by
  obtain ⟨u₀, x₀, hu₀odd, _hu₀pos, hx₀odd, hx₀pos, hx₀u, ha₀, hnext₀,
    _hnot₀⟩ := exists_next_run_exact t s r hs
  have hdvd₀ := dvd_of_blockAtLeast hx₀odd hx₀pos hu₀odd hx₀u ha₀ hnext₀
  refine ⟨x₀ % 2 ^ (t + s + r + 2),
    Nat.mod_lt _ (Nat.pow_pos (by omega)), ?_, ?_⟩
  · rw [mod_two_of_mod_pow_two (by omega : 1 ≤ t + s + r + 2)]
    exact hx₀odd
  · intro x
    constructor
    · intro h
      obtain ⟨u, _huodd, hxu, hdvd⟩ :=
        (blockAtLeast_iff_exists_dvd hs).mp h
      have hu_mod : u % 2 ^ (r + 1 + s) = u₀ % 2 ^ (r + 1 + s) :=
        next_run_u_unique_mod hdvd hdvd₀
      have hxmod := x_mod_eq_of_u_mod_eq hxu hx₀u hu_mod
      rwa [show t + 1 + (r + 1 + s) = t + s + r + 2 by omega] at hxmod
    · intro hx
      have hxmod : x % 2 ^ (t + 1 + (r + 1 + s))
          = x₀ % 2 ^ (t + 1 + (r + 1 + s)) := by
        rw [show t + 1 + (r + 1 + s) = t + s + r + 2 by omega]
        exact hx
      obtain ⟨u, hxu⟩ := exists_cofactor_of_mod_eq hx₀u hxmod
      have hu_mod : u % 2 ^ (r + 1 + s) = u₀ % 2 ^ (r + 1 + s) :=
        u_mod_eq_of_x_mod_eq hxu hx₀u hxmod
      have huodd : u % 2 = 1 := by
        have h1 := mod_two_of_mod_pow_two (x := u)
          (show 1 ≤ r + 1 + s by omega)
        have h2 := mod_two_of_mod_pow_two (x := u₀)
          (show 1 ≤ r + 1 + s by omega)
        omega
      have hdvd : 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1 := by
        have hs1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
        have hdvd₀' : 2 ^ (r + 1 + s)
            ∣ 3 ^ (t + 1) * u₀ + (2 ^ s - 1) := by
          obtain ⟨k, hk⟩ := hdvd₀
          exact ⟨k, by omega⟩
        have hdvd' := dvd_add_of_mod_eq hdvd₀' hu_mod.symm
        obtain ⟨k, hk⟩ := hdvd'
        exact ⟨k, by omega⟩
      exact (blockAtLeast_iff_exists_dvd hs).mpr ⟨u, huodd, hxu, hdvd⟩

/-- **Joint residue class, exact form.**  For every `t`, `s ≥ 1`, `r`
there is a single odd residue `c` modulo `2 ^ (t + s + r + 3)` such
that `x` has maximal run length `t`, ending exponent `s + 1` and
next run length exactly `r` iff `x % 2 ^ (t + s + r + 3) = c`. -/
theorem blockExact_residue_class (t s r : Nat) (hs : 1 ≤ s) :
    ∃ c : Nat, c < 2 ^ (t + s + r + 3) ∧ c % 2 = 1
      ∧ ∀ x : Nat, BlockExact t s r x
          ↔ x % 2 ^ (t + s + r + 3) = c := by
  obtain ⟨u₀, x₀, hu₀odd, _hu₀pos, hx₀odd, hx₀pos, hx₀u, ha₀, hnext₀,
    hnot₀⟩ := exists_next_run_exact t s r hs
  have hblock₀ : BlockExact t s r x₀ :=
    ⟨⟨hx₀odd, hx₀pos, ⟨u₀, hu₀odd, hx₀u⟩, ha₀, hnext₀⟩, hnot₀⟩
  obtain ⟨u₀', _hu₀'odd, hx₀u', hshift₀⟩ :=
    (blockExact_iff_exists_shifted_dvd hs).mp hblock₀
  have hu₀'eq : u₀' = u₀ :=
    Nat.mul_left_cancel (Nat.pow_pos (by omega)) (hx₀u'.symm.trans hx₀u)
  rw [hu₀'eq] at hshift₀
  refine ⟨x₀ % 2 ^ (t + s + r + 3),
    Nat.mod_lt _ (Nat.pow_pos (by omega)), ?_, ?_⟩
  · rw [mod_two_of_mod_pow_two (by omega : 1 ≤ t + s + r + 3)]
    exact hx₀odd
  · intro x
    constructor
    · intro h
      obtain ⟨u, _huodd, hxu, hshift⟩ :=
        (blockExact_iff_exists_shifted_dvd hs).mp h
      have hu_mod : u % 2 ^ (r + 1 + s + 1)
          = u₀ % 2 ^ (r + 1 + s + 1) :=
        u_unique_mod_of_dvd hshift hshift₀
      have hxmod := x_mod_eq_of_u_mod_eq hxu hx₀u hu_mod
      rwa [show t + 1 + (r + 1 + s + 1) = t + s + r + 3 by omega]
        at hxmod
    · intro hx
      have hxmod : x % 2 ^ (t + 1 + (r + 1 + s + 1))
          = x₀ % 2 ^ (t + 1 + (r + 1 + s + 1)) := by
        rw [show t + 1 + (r + 1 + s + 1) = t + s + r + 3 by omega]
        exact hx
      obtain ⟨u, hxu⟩ := exists_cofactor_of_mod_eq hx₀u hxmod
      have hu_mod : u % 2 ^ (r + 1 + s + 1)
          = u₀ % 2 ^ (r + 1 + s + 1) :=
        u_mod_eq_of_x_mod_eq hxu hx₀u hxmod
      have huodd : u % 2 = 1 := by
        have h1 := mod_two_of_mod_pow_two (x := u)
          (show 1 ≤ r + 1 + s + 1 by omega)
        have h2 := mod_two_of_mod_pow_two (x := u₀)
          (show 1 ≤ r + 1 + s + 1 by omega)
        omega
      have hshift := dvd_add_of_mod_eq hshift₀ hu_mod.symm
      exact (blockExact_iff_exists_shifted_dvd hs).mpr
        ⟨u, huodd, hxu, hshift⟩

/-- Uniqueness, stated directly: any two starting values with block
parameters `(t, s, r)` and next run length at least `r` are
congruent modulo `2 ^ (t + s + r + 2)`. -/
theorem blockAtLeast_x_unique_mod {t s r x₁ x₂ : Nat} (hs : 1 ≤ s)
    (h₁ : BlockAtLeast t s r x₁) (h₂ : BlockAtLeast t s r x₂) :
    x₁ % 2 ^ (t + s + r + 2) = x₂ % 2 ^ (t + s + r + 2) := by
  obtain ⟨c, _hc, _hcodd, hclass⟩ := blockAtLeast_residue_class t s r hs
  rw [(hclass x₁).mp h₁, (hclass x₂).mp h₂]

/-- Uniqueness, exact form: any two starting values with block
parameters `(t, s, r)` and next run length exactly `r` are
congruent modulo `2 ^ (t + s + r + 3)`. -/
theorem blockExact_x_unique_mod {t s r x₁ x₂ : Nat} (hs : 1 ≤ s)
    (h₁ : BlockExact t s r x₁) (h₂ : BlockExact t s r x₂) :
    x₁ % 2 ^ (t + s + r + 3) = x₂ % 2 ^ (t + s + r + 3) := by
  obtain ⟨c, _hc, _hcodd, hclass⟩ := blockExact_residue_class t s r hs
  rw [(hclass x₁).mp h₁, (hclass x₂).mp h₂]

/-! ## Concrete sanity example: `t = 2`, `s = 1`, `r = 2`

`x = 231` (`u = 29`) has maximal run length `2`, ending exponent
`2`, next run length exactly `2` (`next_run_not_determined_concrete`).
So the at-least class is `231 % 128 = 103` modulo
`2 ^ (2 + 1 + 2 + 2) = 128`, and the exact class is `231` modulo
`2 ^ (2 + 1 + 2 + 3) = 256`. -/

theorem block_class_concrete :
    (∀ x : Nat, BlockAtLeast 2 1 2 x ↔ x % 2 ^ 7 = 103)
      ∧ (∀ x : Nat, BlockExact 2 1 2 x ↔ x % 2 ^ 8 = 231) := by
  obtain ⟨_ha7, _hq7, _hnot7, ha231, _hq231, hnext231, hnot231⟩ :=
    next_run_not_determined_concrete
  have hblock231 : BlockExact 2 1 2 231 :=
    ⟨⟨by decide, by decide, ⟨29, by decide, by decide⟩, ha231,
      hnext231⟩, hnot231⟩
  obtain ⟨c, _hc, _hcodd, hclass⟩ :=
    blockAtLeast_residue_class 2 1 2 (by decide)
  have hc_eq : c = 103 := by
    have h := (hclass 231).mp hblock231.1
    have h231 : 231 % 2 ^ (2 + 1 + 2 + 2) = 103 := by decide
    omega
  obtain ⟨c', _hc', _hc'odd, hclass'⟩ :=
    blockExact_residue_class 2 1 2 (by decide)
  have hc'_eq : c' = 231 := by
    have h := (hclass' 231).mp hblock231
    have h231 : 231 % 2 ^ (2 + 1 + 2 + 3) = 231 := by decide
    omega
  constructor
  · intro x
    have h := hclass x
    rwa [show (2 + 1 + 2 + 2) = 7 from rfl, hc_eq] at h
  · intro x
    have h := hclass' x
    rwa [show (2 + 1 + 2 + 3) = 8 from rfl, hc'_eq] at h

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear.
#print axioms CollatzFormal.blockAtLeast_maximal_run
#print axioms CollatzFormal.odd_pos_of_odd_cofactor
#print axioms CollatzFormal.dvd_of_blockAtLeast
#print axioms CollatzFormal.blockAtLeast_of_dvd
#print axioms CollatzFormal.blockAtLeast_iff_exists_dvd
#print axioms CollatzFormal.exact_dvd_iff_shifted
#print axioms CollatzFormal.blockExact_iff_exists_shifted_dvd
#print axioms CollatzFormal.exists_add_mul_of_mod_eq_le
#print axioms CollatzFormal.u_unique_mod_of_dvd
#print axioms CollatzFormal.dvd_add_of_mod_eq
#print axioms CollatzFormal.x_mod_eq_of_u_mod_eq
#print axioms CollatzFormal.u_mod_eq_of_x_mod_eq
#print axioms CollatzFormal.exists_cofactor_of_mod_eq
#print axioms CollatzFormal.mod_two_of_mod_pow_two
#print axioms CollatzFormal.exists_blockExact
#print axioms CollatzFormal.exists_blockAtLeast
#print axioms CollatzFormal.blockAtLeast_residue_class
#print axioms CollatzFormal.blockExact_residue_class
#print axioms CollatzFormal.blockAtLeast_x_unique_mod
#print axioms CollatzFormal.blockExact_x_unique_mod
#print axioms CollatzFormal.block_class_concrete
