/-
Track C, 29 December 2026 (extra session 5): length of the NEXT run,
building on `RunEnd.lean`.

Setup: odd positive `x` with maximal run length `t`, i.e.
`x + 1 = 2 ^ (t + 1) * u` with `u` odd.  The ending step has exponent
`a = s + 1` (so `s = v2 (3 ^ (t + 1) * u - 1) ≥ 1`, in the
existence/uniqueness form of `run_end_exists` / `run_end_unique`) and
lands on `q = accel^[t + 1] x`, with `2 ^ s * q + 1 = 3 ^ (t + 1) * u`.

Key identity (checked): `2 ^ s * (q + 1) = 3 ^ (t + 1) * u + 2 ^ s - 1`
(`next_run_key_identity`, with a subtraction-free companion).  Hence,
by `accel_run_iff_dvd` applied at `q`, the next run has length at
least `r` iff `2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1`
(`next_run_iff_dvd`), and length exactly `r` iff that divisibility
holds but the one for `r + 1` fails (`next_run_exact_iff`).

Corollaries:

* Residue uniqueness (`next_run_u_unique_mod`): for fixed `t, s, r`,
  all `u` with next run length at least `r` lie in a single residue
  class modulo `2 ^ (r + 1 + s)`.  (The factor `3 ^ (t + 1)` is odd,
  so it can be cancelled against a power of two:
  `pow_two_dvd_of_three_pow_mul`.)
* Existence by elementary 2-adic lifting
  (`exists_odd_exact_dvd`, `exists_next_run_exact`): for every
  `t`, every `s ≥ 1` and every `r`, there is an odd `u` (hence an
  `x = 2 ^ (t + 1) * u - 1` with maximal run length `t` and ending
  exponent `s + 1`) whose next run has length exactly `r`.  So
  `(t, s)` alone determine nothing about the next run length: every
  `r` occurs (`next_run_length_not_determined`).  Together with
  uniqueness this says: next run length `≥ r` is exactly one residue
  class of `u` modulo `2 ^ (r + 1 + s)`, i.e. conditional on `(t, s)`
  it has density `2 ^ (-r)` among odd `u` (density itself is not
  formalized; the residue-class statement is).
* Concrete check (`next_run_not_determined_concrete`): `t = 2`,
  `s = 1` for both `x = 7` (`u = 1`, lands on `13`, next run length
  `0`) and `x = 231` (`u = 29`, lands on `391`, next run length `2`).

Imports: only `CollatzLean.RunEnd` (specific Mathlib modules
transitively, never all of Mathlib).  Infrastructure about two
consecutive runs; not a proof of Collatz.
-/

import CollatzLean.RunEnd

namespace CollatzFormal

/-! ## The key identity and the next-run characterization -/

/-- Key identity: if `2 ^ s * q + 1 = 3 ^ (t + 1) * u` (the ending
step, `q = accel^[t + 1] x`), then
`2 ^ s * (q + 1) = 3 ^ (t + 1) * u + 2 ^ s - 1`, with the
subtraction-free companion `2 ^ s * (q + 1) + 1 = 3 ^ (t + 1) * u + 2 ^ s`. -/
theorem next_run_key_identity {q t u s : Nat}
    (hkey : 2 ^ s * q + 1 = 3 ^ (t + 1) * u) :
    2 ^ s * (q + 1) = 3 ^ (t + 1) * u + 2 ^ s - 1
      ∧ 2 ^ s * (q + 1) + 1 = 3 ^ (t + 1) * u + 2 ^ s := by
  have hdist : 2 ^ s * (q + 1) = 2 ^ s * q + 2 ^ s := by ring
  have hpos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  omega

/-- Shifting a divisibility by a power of two:
`2 ^ k ∣ N ↔ 2 ^ (k + s) ∣ 2 ^ s * N`. -/
theorem pow_two_dvd_shift {s k N : Nat} :
    2 ^ k ∣ N ↔ 2 ^ (k + s) ∣ 2 ^ s * N := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, Nat.pow_add]; ring⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply Nat.mul_left_cancel (Nat.pow_pos (show 0 < 2 by omega) : 0 < 2 ^ s)
    calc 2 ^ s * N = 2 ^ (k + s) * c := hc
      _ = 2 ^ s * (2 ^ k * c) := by rw [Nat.pow_add]; ring

/-- Main characterization: after a maximal run of length `t` ending
with `2 ^ s * accel^[t + 1] x + 1 = 3 ^ (t + 1) * u` (i.e. ending
exponent `s + 1`), the next run has length at least `r` iff
`2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1`. -/
theorem next_run_iff_dvd {x t u s r : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (hkey : 2 ^ s * accel^[t + 1] x + 1 = 3 ^ (t + 1) * u) :
    (∀ i < r, accelExp (accel^[i] (accel^[t + 1] x)) = 1)
      ↔ 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1 := by
  have hqoddpos := accel_iterate_odd_pos hxodd hxpos (t + 1)
  refine (accel_run_iff_dvd r _ hqoddpos.1 hqoddpos.2).trans ?_
  rw [← (next_run_key_identity hkey).1]
  exact pow_two_dvd_shift

/-- Exact next run length: length exactly `r` (run of `r`, but not of
`r + 1`, from `accel^[t + 1] x`) iff the divisibility for `r` holds
and the one for `r + 1` fails. -/
theorem next_run_exact_iff {x t u s r : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (hkey : 2 ^ s * accel^[t + 1] x + 1 = 3 ^ (t + 1) * u) :
    ((∀ i < r, accelExp (accel^[i] (accel^[t + 1] x)) = 1)
        ∧ ¬ ∀ i < r + 1, accelExp (accel^[i] (accel^[t + 1] x)) = 1)
      ↔ (2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1
        ∧ ¬ 2 ^ ((r + 1) + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1) := by
  rw [next_run_iff_dvd hxodd hxpos hkey,
    next_run_iff_dvd (r := r + 1) hxodd hxpos hkey]

/-- Packaged form: for a maximal run (`x + 1 = 2 ^ (t + 1) * u`,
`u` odd) there is an `s ≥ 1` with ending exponent `s + 1` such that
for every `r`, next run length at least `r` iff
`2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1`. -/
theorem exists_ending_s_next_run_iff {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    ∃ s : Nat, 1 ≤ s ∧ accelExp (accel^[t] x) = s + 1
      ∧ ∀ r : Nat,
        (∀ i < r, accelExp (accel^[i] (accel^[t + 1] x)) = 1)
          ↔ 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1 := by
  obtain ⟨s, y, hs, _hyodd, _hypos, hy, ha, hq⟩ :=
    run_end_exists hxodd hxpos huodd hxu
  have hu1 : 1 ≤ u := by omega
  have hCpos : 1 ≤ 3 ^ (t + 1) * u :=
    Nat.mul_pos (Nat.pow_pos (by omega)) hu1
  have hkey : 2 ^ s * accel^[t + 1] x + 1 = 3 ^ (t + 1) * u := by
    rw [hq]; omega
  exact ⟨s, hs, ha, fun r => next_run_iff_dvd hxodd hxpos hkey⟩

/-! ## Residue uniqueness: one class modulo `2 ^ (r + 1 + s)` -/

/-- Cancelling a power of three against a power of two:
`2 ^ n ∣ 3 ^ t * X → 2 ^ n ∣ X` (iterating
`pow_two_dvd_of_three_mul_eq`). -/
theorem pow_two_dvd_of_three_pow_mul {n : Nat} :
    ∀ {t X : Nat}, 2 ^ n ∣ 3 ^ t * X → 2 ^ n ∣ X := by
  intro t
  induction t with
  | zero => intro X h; simpa using h
  | succ t ih =>
    intro X h
    obtain ⟨k, hk⟩ := h
    have h3 : 3 * (3 ^ t * X) = 2 ^ n * k := by
      calc 3 * (3 ^ t * X) = 3 ^ (t + 1) * X := by
            rw [Nat.pow_succ]; ring
        _ = 2 ^ n * k := hk
    exact ih (pow_two_dvd_of_three_mul_eq h3)

/-- Abstract subtraction step: if `M ∣ A * a + d` and `M ∣ A * b + d`
with `a ≤ b`, then `M ∣ A * (b - a)`. -/
theorem dvd_mul_sub_of_dvd_add {A M d a b : Nat} (hab : a ≤ b)
    (ha : M ∣ A * a + d) (hb : M ∣ A * b + d) : M ∣ A * (b - a) := by
  obtain ⟨k₁, hk₁⟩ := ha
  obtain ⟨k₂, hk₂⟩ := hb
  obtain ⟨diff, rfl⟩ : ∃ diff, b = a + diff := ⟨b - a, by omega⟩
  have hdiff : a + diff - a = diff := by omega
  rw [hdiff]
  -- `k₁ ≤ k₂` is not needed: use the difference of the two equations
  -- directly, with `kd := k₂ - k₁` after showing `k₁ ≤ k₂` from
  -- monotonicity when `M > 0`; if `M = 0` both sides are equal.
  by_cases hM : M = 0
  · subst hM
    simp only [Nat.zero_mul, Nat.zero_dvd] at hk₁ hk₂ ⊢
    have hexp1 : A * (a + diff) = A * a + A * diff := by ring
    omega
  · have hk_le : k₁ ≤ k₂ := by
      apply Nat.le_of_mul_le_mul_left (c := M) _ (by omega)
      have hmul : A * a ≤ A * (a + diff) :=
        Nat.mul_le_mul (le_refl A) (by omega)
      omega
    obtain ⟨kd, rfl⟩ : ∃ kd, k₂ = k₁ + kd := ⟨k₂ - k₁, by omega⟩
    have hexp1 : A * (a + diff) = A * a + A * diff := by ring
    have hexp2 : M * (k₁ + kd) = M * k₁ + M * kd := by ring
    exact ⟨kd, by omega⟩

/-- Uniqueness of the residue class: for fixed `t, s, r`, any two
`u₁, u₂` satisfying the next-run divisibility
`2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1` are congruent modulo
`2 ^ (r + 1 + s)`. -/
theorem next_run_u_unique_mod {t s r u₁ u₂ : Nat}
    (h₁ : 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u₁ + 2 ^ s - 1)
    (h₂ : 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u₂ + 2 ^ s - 1) :
    u₁ % 2 ^ (r + 1 + s) = u₂ % 2 ^ (r + 1 + s) := by
  have key : ∀ {a b : Nat}, a ≤ b →
      2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * a + 2 ^ s - 1 →
      2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * b + 2 ^ s - 1 →
      a % 2 ^ (r + 1 + s) = b % 2 ^ (r + 1 + s) := by
    intro a b hab ha hb
    -- Rewrite `3 ^ (t + 1) * a + 2 ^ s - 1` as `3 ^ (t + 1) * a + (2 ^ s - 1)`
    -- is not needed: apply the abstract lemma with `d := 2 ^ s - 1`
    -- after converting, using `2 ^ s ≥ 1`.
    have hs1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
    have ha' : 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * a + (2 ^ s - 1) := by
      obtain ⟨k, hk⟩ := ha
      exact ⟨k, by omega⟩
    have hb' : 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * b + (2 ^ s - 1) := by
      obtain ⟨k, hk⟩ := hb
      exact ⟨k, by omega⟩
    have hdvd : 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * (b - a) :=
      dvd_mul_sub_of_dvd_add hab ha' hb'
    have hdvd' : 2 ^ (r + 1 + s) ∣ b - a :=
      pow_two_dvd_of_three_pow_mul hdvd
    obtain ⟨c, hc⟩ := hdvd'
    have hb_eq : b = a + 2 ^ (r + 1 + s) * c := by omega
    rw [hb_eq]
    exact (Nat.add_mul_mod_self_left a _ c).symm
  rcases Nat.le_total u₁ u₂ with hle | hle
  · exact key hle h₁ h₂
  · exact (key hle h₂ h₁).symm

/-! ## Existence by 2-adic lifting: every `r` occurs -/

/-- Powers of three are odd. -/
theorem three_pow_odd : ∀ n : Nat, (3 ^ n) % 2 = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Lifting step packaged as induction: for odd `A` and odd `d`,
and every `N`, there is an odd `u` with `2 ^ (N + 1) ∣ A * u + d`.
(At each step, if the quotient is odd, replace `u` by `u + 2 ^ (N + 1)`;
since `A` is odd this flips the quotient's parity.) -/
theorem exists_odd_dvd_odd_mul_add {A d : Nat}
    (hA : A % 2 = 1) (hd : d % 2 = 1) :
    ∀ N : Nat, ∃ u : Nat, u % 2 = 1 ∧ 2 ^ (N + 1) ∣ A * u + d := by
  intro N
  induction N with
  | zero =>
    refine ⟨1, by decide, ⟨(A + d) / 2, ?_⟩⟩
    show A * 1 + d = 2 ^ (0 + 1) * ((A + d) / 2)
    simp only [Nat.mul_one]
    omega
  | succ N ih =>
    obtain ⟨u, hu, k, hk⟩ := ih
    have hpow_even : (2 ^ (N + 1)) % 2 = 0 := by
      rw [Nat.pow_succ]; omega
    by_cases hkpar : k % 2 = 0
    · obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      refine ⟨u, hu, j, ?_⟩
      rw [hk, hj, show N + 1 + 1 = (N + 1) + 1 from rfl, Nat.pow_succ]
      ring
    · refine ⟨u + 2 ^ (N + 1), by omega, ?_⟩
      obtain ⟨j, hj⟩ : ∃ j, k + A = 2 * j := ⟨(k + A) / 2, by omega⟩
      refine ⟨j, ?_⟩
      have hexp1 : A * (u + 2 ^ (N + 1)) = A * u + A * 2 ^ (N + 1) := by ring
      have hexp2 : A * 2 ^ (N + 1) = 2 ^ (N + 1) * A := by ring
      have hexp3 : 2 ^ (N + 1) * (k + A)
          = 2 ^ (N + 1) * k + 2 ^ (N + 1) * A := by ring
      have h1 : A * (u + 2 ^ (N + 1)) + d = 2 ^ (N + 1) * (k + A) := by omega
      rw [h1, hj, show N + 1 + 1 = (N + 1) + 1 from rfl, Nat.pow_succ]
      ring

/-- Exact form: odd `u` with `2 ^ (N + 1) ∣ A * u + d` but
`2 ^ (N + 2) ∤ A * u + d` (if the higher divisibility holds, shift
`u` by `2 ^ (N + 1)`, which preserves the lower one and breaks the
higher one since `A` is odd). -/
theorem exists_odd_exact_dvd {A d : Nat}
    (hA : A % 2 = 1) (hd : d % 2 = 1) (N : Nat) :
    ∃ u : Nat, u % 2 = 1 ∧ 2 ^ (N + 1) ∣ A * u + d
      ∧ ¬ 2 ^ (N + 2) ∣ A * u + d := by
  obtain ⟨u, hu, hdvd⟩ := exists_odd_dvd_odd_mul_add hA hd N
  by_cases hnext : 2 ^ (N + 2) ∣ A * u + d
  · obtain ⟨k, hk⟩ := hdvd
    obtain ⟨j, hj⟩ := hnext
    have hk_even : k = 2 * j := by
      apply Nat.mul_left_cancel (Nat.pow_pos (show 0 < 2 by omega) : 0 < 2 ^ (N + 1))
      calc 2 ^ (N + 1) * k = A * u + d := hk.symm
        _ = 2 ^ (N + 2) * j := hj
        _ = 2 ^ (N + 1) * (2 * j) := by
              rw [show N + 2 = (N + 1) + 1 from rfl, Nat.pow_succ]; ring
    have hpow_even : (2 ^ (N + 1)) % 2 = 0 := by
      rw [Nat.pow_succ]; omega
    refine ⟨u + 2 ^ (N + 1), by omega, ?_, ?_⟩
    · refine ⟨k + A, ?_⟩
      have hexp1 : A * (u + 2 ^ (N + 1)) = A * u + A * 2 ^ (N + 1) := by ring
      have hexp2 : A * 2 ^ (N + 1) = 2 ^ (N + 1) * A := by ring
      have hexp3 : 2 ^ (N + 1) * (k + A)
          = 2 ^ (N + 1) * k + 2 ^ (N + 1) * A := by ring
      omega
    · rintro ⟨j', hj'⟩
      have hexp1 : A * (u + 2 ^ (N + 1)) = A * u + A * 2 ^ (N + 1) := by ring
      have hexp2 : A * 2 ^ (N + 1) = 2 ^ (N + 1) * A := by ring
      have hexp3 : 2 ^ (N + 1) * (k + A)
          = 2 ^ (N + 1) * k + 2 ^ (N + 1) * A := by ring
      have h1 : A * (u + 2 ^ (N + 1)) + d = 2 ^ (N + 1) * (k + A) := by omega
      rw [h1] at hj'
      have hcancel : k + A = 2 * j' := by
        apply Nat.mul_left_cancel
          (Nat.pow_pos (show 0 < 2 by omega) : 0 < 2 ^ (N + 1))
        calc 2 ^ (N + 1) * (k + A) = 2 ^ (N + 2) * j' := hj'
          _ = 2 ^ (N + 1) * (2 * j') := by
                rw [show N + 2 = (N + 1) + 1 from rfl, Nat.pow_succ]; ring
      omega
  · exact ⟨u, hu, hdvd, hnext⟩

/-- Every next run length occurs for every `(t, s)`: for all `t`,
`s ≥ 1`, `r`, there are odd `u` and odd positive `x` with
`x + 1 = 2 ^ (t + 1) * u` (maximal run length `t`), ending exponent
`s + 1`, and next run length exactly `r`. -/
theorem exists_next_run_exact (t s r : Nat) (hs : 1 ≤ s) :
    ∃ u x : Nat, u % 2 = 1 ∧ 0 < u ∧ x % 2 = 1 ∧ 0 < x
      ∧ x + 1 = 2 ^ (t + 1) * u
      ∧ accelExp (accel^[t] x) = s + 1
      ∧ (∀ i < r, accelExp (accel^[i] (accel^[t + 1] x)) = 1)
      ∧ ¬ ∀ i < r + 1, accelExp (accel^[i] (accel^[t + 1] x)) = 1 := by
  have hd_odd : (2 ^ s - 1) % 2 = 1 := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ s' := Nat.pow_pos (by omega)
    omega
  obtain ⟨u, huodd, hdvd, hnot⟩ :=
    exists_odd_exact_dvd (A := 3 ^ (t + 1)) (d := 2 ^ s - 1)
      (three_pow_odd (t + 1)) hd_odd (s + r)
  -- hdvd : 2 ^ (s + r + 1) ∣ 3 ^ (t + 1) * u + (2 ^ s - 1), and the
  -- failure at `2 ^ (s + r + 2)`.  Note `3 ^ (t + 1) * u + (2 ^ s - 1)`
  -- is `3 ^ (t + 1) * u + 2 ^ s - 1` by left associativity.
  have hu1 : 1 ≤ u := by omega
  obtain ⟨k, hk⟩ := hdvd
  -- The landing point `y = 2 ^ (r + 1) * k - 1` satisfies
  -- `2 ^ s * y = 3 ^ (t + 1) * u - 1` with `y` odd.
  have hfact : 2 ^ (s + r + 1) * k = 2 ^ s * (2 ^ (r + 1) * k) := by
    rw [show s + r + 1 = s + (r + 1) by omega, Nat.pow_add]; ring
  have hKpos : 0 < 2 ^ (r + 1) * k := by
    by_contra hcon
    have hK0 : 2 ^ (r + 1) * k = 0 := by omega
    have hzero : 2 ^ s * (2 ^ (r + 1) * k) = 0 := by rw [hK0]; simp
    have hCpos : 1 ≤ 3 ^ (t + 1) * u :=
      Nat.mul_pos (Nat.pow_pos (by omega)) hu1
    omega
  -- The landing point `y = 2 ^ (r + 1) * k - 1`.
  have hyodd : (2 ^ (r + 1) * k - 1) % 2 = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ (r + 1) * k = 2 * w :=
      ⟨2 ^ r * k, by rw [Nat.pow_succ]; ring⟩
    rw [hw]
    omega
  have hy_eq : 2 ^ s * (2 ^ (r + 1) * k - 1) = 3 ^ (t + 1) * u - 1 := by
    have hk' := hk
    rw [hfact] at hk'
    have hKy : 2 ^ (r + 1) * k = (2 ^ (r + 1) * k - 1) + 1 := by omega
    rw [hKy] at hk'
    have hdist : 2 ^ s * ((2 ^ (r + 1) * k - 1) + 1)
        = 2 ^ s * (2 ^ (r + 1) * k - 1) + 2 ^ s := by ring
    have hCpos : 1 ≤ 3 ^ (t + 1) * u :=
      Nat.mul_pos (Nat.pow_pos (by omega)) hu1
    have hs2 : 2 ≤ 2 ^ s := two_le_pow_two_of_one_le hs
    omega
  -- The starting point `x = 2 ^ (t + 1) * u - 1`.
  have hprod_ge : 2 ≤ 2 ^ (t + 1) * u := by
    have h1 : 2 * 1 ≤ 2 ^ (t + 1) * u :=
      Nat.mul_le_mul (two_le_pow_two_of_one_le (by omega)) hu1
    omega
  have hxu : (2 ^ (t + 1) * u - 1) + 1 = 2 ^ (t + 1) * u := by omega
  have hxodd : (2 ^ (t + 1) * u - 1) % 2 = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ (t + 1) * u = 2 * w :=
      ⟨2 ^ t * u, by rw [Nat.pow_succ]; ring⟩
    rw [hw]
    omega
  have hxpos : 0 < 2 ^ (t + 1) * u - 1 := by omega
  obtain ⟨ha, _hq⟩ := run_end_unique hxodd hxpos huodd hxu hs hyodd hy_eq
  have hkey : 2 ^ s * accel^[t + 1] (2 ^ (t + 1) * u - 1) + 1
      = 3 ^ (t + 1) * u := by
    have h := run_end_step_add_one_eq hxodd hxpos huodd hxu
    rw [ha] at h
    simpa using h
  have hs2 : 2 ≤ 2 ^ s := two_le_pow_two_of_one_le hs
  have hCpos : 1 ≤ 3 ^ (t + 1) * u :=
    Nat.mul_pos (Nat.pow_pos (by omega)) hu1
  have hdvd' : 2 ^ (r + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1 := by
    refine ⟨k, ?_⟩
    rw [show r + 1 + s = s + r + 1 by omega]
    omega
  have hnot' : ¬ 2 ^ ((r + 1) + 1 + s) ∣ 3 ^ (t + 1) * u + 2 ^ s - 1 := by
    intro hcon
    apply hnot
    obtain ⟨j, hj⟩ := hcon
    refine ⟨j, ?_⟩
    rw [show s + r + 2 = (r + 1) + 1 + s by omega]
    omega
  exact ⟨u, 2 ^ (t + 1) * u - 1, huodd, hu1, hxodd, hxpos, hxu, ha,
    (next_run_iff_dvd hxodd hxpos hkey).mpr hdvd',
    fun hrun => hnot' ((next_run_iff_dvd (r := r + 1) hxodd hxpos hkey).mp hrun)⟩

/-- `(t, s)` do not determine the next run length: for every `t` and
`s ≥ 1` there are two maximal runs of length `t` with ending
exponent `s + 1`, one whose next run has length exactly `0` and one
whose next run has length exactly `2` (indeed every `r` occurs, by
`exists_next_run_exact`). -/
theorem next_run_length_not_determined (t s : Nat) (hs : 1 ≤ s) :
    ∃ (u₁ x₁ u₂ x₂ : Nat),
      u₁ % 2 = 1 ∧ x₁ % 2 = 1 ∧ 0 < x₁ ∧ x₁ + 1 = 2 ^ (t + 1) * u₁
        ∧ accelExp (accel^[t] x₁) = s + 1
        ∧ (¬ ∀ i < 1, accelExp (accel^[i] (accel^[t + 1] x₁)) = 1)
      ∧ u₂ % 2 = 1 ∧ x₂ % 2 = 1 ∧ 0 < x₂ ∧ x₂ + 1 = 2 ^ (t + 1) * u₂
        ∧ accelExp (accel^[t] x₂) = s + 1
        ∧ (∀ i < 2, accelExp (accel^[i] (accel^[t + 1] x₂)) = 1)
        ∧ (¬ ∀ i < 3, accelExp (accel^[i] (accel^[t + 1] x₂)) = 1) := by
  obtain ⟨u₁, x₁, hu₁, _hu₁pos, hx₁odd, hx₁pos, hxu₁, ha₁, _hrun₁, hnot₁⟩ :=
    exists_next_run_exact t s 0 hs
  obtain ⟨u₂, x₂, hu₂, _hu₂pos, hx₂odd, hx₂pos, hxu₂, ha₂, hrun₂, hnot₂⟩ :=
    exists_next_run_exact t s 2 hs
  exact ⟨u₁, x₁, u₂, x₂,
    hu₁, hx₁odd, hx₁pos, hxu₁, ha₁, by simpa using hnot₁,
    hu₂, hx₂odd, hx₂pos, hxu₂, ha₂, hrun₂, by simpa using hnot₂⟩

/-! ## Concrete sanity example: `t = 2`, `s = 1`, `x = 7` vs `x = 231`

Both have maximal run length `2` and ending exponent `2` (`s = 1`):
`7 + 1 = 8 * 1`, `2 * 13 = 27 * 1 - 1`, next run length `0`
(`2 ^ 2 ∤ 13 + 1`); `231 + 1 = 8 * 29`, `2 * 391 = 27 * 29 - 1`,
next run length `2` (`2 ^ 3 ∣ 391 + 1 = 392`, `2 ^ 4 ∤ 392`). -/

theorem next_run_not_determined_concrete :
    accelExp (accel^[2] 7) = 2 ∧ accel^[2 + 1] 7 = 13
      ∧ (¬ ∀ i < 1, accelExp (accel^[i] (accel^[2 + 1] 7)) = 1)
      ∧ accelExp (accel^[2] 231) = 2 ∧ accel^[2 + 1] 231 = 391
      ∧ (∀ i < 2, accelExp (accel^[i] (accel^[2 + 1] 231)) = 1)
      ∧ (¬ ∀ i < 3, accelExp (accel^[i] (accel^[2 + 1] 231)) = 1) := by
  obtain ⟨ha7, hq7⟩ := run_end_unique (x := 7) (t := 2) (u := 1)
    (s := 1) (y := 13)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨ha231, hq231⟩ := run_end_unique (x := 231) (t := 2) (u := 29)
    (s := 1) (y := 391)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hkey7 : 2 ^ 1 * accel^[2 + 1] 7 + 1 = 3 ^ (2 + 1) * 1 := by
    rw [hq7]; decide
  have hkey231 : 2 ^ 1 * accel^[2 + 1] 231 + 1 = 3 ^ (2 + 1) * 29 := by
    rw [hq231]; decide
  refine ⟨ha7, hq7, ?_, ha231, hq231, ?_, ?_⟩
  · intro hrun
    have hdvd := (next_run_iff_dvd (x := 7) (t := 2) (u := 1) (s := 1) (r := 1)
      (by decide) (by decide) hkey7).mp hrun
    exact (by decide : ¬ 2 ^ (1 + 1 + 1) ∣ 3 ^ (2 + 1) * 1 + 2 ^ 1 - 1) hdvd
  · exact (next_run_iff_dvd (x := 231) (t := 2) (u := 29) (s := 1) (r := 2)
      (by decide) (by decide) hkey231).mpr (by decide)
  · intro hrun
    have hdvd := (next_run_iff_dvd (x := 231) (t := 2) (u := 29) (s := 1) (r := 3)
      (by decide) (by decide) hkey231).mp hrun
    exact (by decide : ¬ 2 ^ (3 + 1 + 1) ∣ 3 ^ (2 + 1) * 29 + 2 ^ 1 - 1) hdvd

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.next_run_key_identity
#print axioms CollatzFormal.pow_two_dvd_shift
#print axioms CollatzFormal.next_run_iff_dvd
#print axioms CollatzFormal.next_run_exact_iff
#print axioms CollatzFormal.exists_ending_s_next_run_iff
#print axioms CollatzFormal.pow_two_dvd_of_three_pow_mul
#print axioms CollatzFormal.dvd_mul_sub_of_dvd_add
#print axioms CollatzFormal.next_run_u_unique_mod
#print axioms CollatzFormal.three_pow_odd
#print axioms CollatzFormal.exists_odd_dvd_odd_mul_add
#print axioms CollatzFormal.exists_odd_exact_dvd
#print axioms CollatzFormal.exists_next_run_exact
#print axioms CollatzFormal.next_run_length_not_determined
#print axioms CollatzFormal.next_run_not_determined_concrete
