/-
Track C, 29 December 2026 (extra session 7): two consecutive block
transitions as a single residue class, building on
`JointClass.lean` (via `BlockCount.lean`, whose counting engine is
also reused here).

A two-block transition with parameters `(t₁, s₁, t₂, s₂, r₂)` is a
first block `(t₁, s₁, t₂)` — maximal run `t₁`, ending exponent
`s₁ + 1`, next run length at least `t₂` — whose landing value
`y = accel^[t₁ + 1] x` itself starts a second block `(t₂, s₂, r₂)`
(maximal run exactly `t₂`, ending exponent `s₂ + 1`, next run
length at least `r₂`, resp. exactly `r₂` in `TwoBlocksExact`).
The first block's next-run parameter is forced to be `t₂` by the
second block's maximal run, so it is not a free parameter.

Key algebra: writing `x + 1 = 2 ^ (t₁ + 1) * u₁` and
`y + 1 = 2 ^ (t₂ + 1) * u₂`, the ending-step identity
`2 ^ s₁ * y + 1 = 3 ^ (t₁ + 1) * u₁` gives
`3 ^ (t₁ + 1) * u₁ + 2 ^ s₁ - 1 = 2 ^ (s₁ + t₂ + 1) * u₂`:
the quotient in the first block's divisibility *is* the second
block's odd cofactor `u₂`.  The second block is one affine
divisibility `2 ^ M ∣ 3 ^ (t₂ + 1) * u₂ + d₂` on `u₂`
(`M = r₂ + 1 + s₂`, `d₂ = 2 ^ s₂ - 1` at-least;
`M = r₂ + 1 + s₂ + 1`, `d₂ = 2 ^ s₂ + 2 ^ (r₂ + 1 + s₂) - 1`
exact, by `JointClass.lean`).  Pulling the resulting unique class
of `u₂` modulo `2 ^ M` back through the displayed equation gives
one affine divisibility on `u₁` modulo `2 ^ (s₁ + t₂ + 1 + M)`
(`affine_dvd_of_two_block_eq` / `exists_u2_of_affine_dvd`), hence
a unique class of `u₁`, hence of `x`.  The generic core
`twoBlocksGen_residue_class` is proved once for an abstract
second-block divisibility `(M, d₂)` with a supplied representative
cofactor, then instantiated to both forms.

Main results: `twoBlocksAtLeast_residue_class` — one odd class
modulo `2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 3)`; `twoBlocksExact_residue_class`
— one odd class modulo `2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 4)`.  The
exponent is the first block's `t₁ + s₁ + t₂ + 2` plus the second
block's extra `s₂ + r₂ + 1` (resp. `+ 2` exact): each block costs
exactly its parameters, no more.  Finite counts in `range (2 ^ N)`
follow from `BlockCount.lean` (`twoBlocksAtLeast_count_range`,
`twoBlocksExact_count_range`).  The class representative `c` is
existential, as in `JointClass.lean`; no closed form is claimed.

Imports: only `CollatzLean.BlockCount` (specific Mathlib modules
transitively, never all of Mathlib).  Infrastructure about two
consecutive block transitions; not a proof of Collatz.
-/

import CollatzLean.BlockCount

namespace CollatzFormal

/-! ## Two consecutive blocks -/

/-- Two consecutive blocks: first `(t₁, s₁, t₂)`, and the landing
value `accel^[t₁ + 1] x` starts a second block `(t₂, s₂, r₂)` with
next run length at least `r₂`. -/
def TwoBlocksAtLeast (t₁ s₁ t₂ s₂ r₂ x : Nat) : Prop :=
  BlockAtLeast t₁ s₁ t₂ x
    ∧ BlockAtLeast t₂ s₂ r₂ (accel^[t₁ + 1] x)

/-- Two consecutive blocks with the second block's next run length
exactly `r₂`. -/
def TwoBlocksExact (t₁ s₁ t₂ s₂ r₂ x : Nat) : Prop :=
  BlockAtLeast t₁ s₁ t₂ x
    ∧ BlockExact t₂ s₂ r₂ (accel^[t₁ + 1] x)

/-- Generic form: first block `(t₁, s₁, t₂)`, and the landing value
has odd cofactor `u₂` satisfying one affine divisibility
`2 ^ M ∣ 3 ^ (t₂ + 1) * u₂ + d₂`.  Both the at-least and exact
second blocks have this shape (`JointClass.lean`). -/
def TwoBlocksGen (t₁ s₁ t₂ M d₂ x : Nat) : Prop :=
  BlockAtLeast t₁ s₁ t₂ x
    ∧ ∃ u₂ : Nat, u₂ % 2 = 1
        ∧ accel^[t₁ + 1] x + 1 = 2 ^ (t₂ + 1) * u₂
        ∧ 2 ^ M ∣ 3 ^ (t₂ + 1) * u₂ + d₂

/-! ## Parity helpers -/

/-- `2 ^ n * a` is even for `n ≥ 1`. -/
theorem even_pow_two_mul {n : Nat} (hn : 1 ≤ n) (a : Nat) :
    (2 ^ n * a) % 2 = 0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.pow_succ]
  have hexp : 2 ^ n' * 2 * a = 2 * (2 ^ n' * a) := by ring
  rw [hexp]
  omega

/-- `2 ^ n` is even for `n ≥ 1`. -/
theorem even_pow_two_of_one_le {n : Nat} (hn : 1 ≤ n) :
    (2 ^ n) % 2 = 0 := by
  have h := even_pow_two_mul hn 1
  rwa [Nat.mul_one] at h

/-! ## The two-block equation

The quotient in the first block's divisibility is the second
block's cofactor: `3 ^ (t₁ + 1) * u₁ + 2 ^ s₁ - 1
= 2 ^ (s₁ + t₂ + 1) * u₂`. -/

/-- A generic two-block transition is exactly a pair of odd
cofactors `u₁, u₂` linked by that equation, with `u₂` satisfying
the second block's divisibility. -/
theorem twoBlocksGen_iff_exists {t₁ s₁ t₂ M d₂ x : Nat}
    (hs₁ : 1 ≤ s₁) :
    TwoBlocksGen t₁ s₁ t₂ M d₂ x
      ↔ ∃ u₁ u₂ : Nat, u₁ % 2 = 1 ∧ x + 1 = 2 ^ (t₁ + 1) * u₁
          ∧ u₂ % 2 = 1
          ∧ 3 ^ (t₁ + 1) * u₁ + 2 ^ s₁ - 1
              = 2 ^ (s₁ + t₂ + 1) * u₂
          ∧ 2 ^ M ∣ 3 ^ (t₂ + 1) * u₂ + d₂ := by
  have hfact : ∀ u₂ : Nat, 2 ^ (s₁ + t₂ + 1) * u₂
      = 2 ^ s₁ * (2 ^ (t₂ + 1) * u₂) := by
    intro u₂
    rw [show s₁ + t₂ + 1 = s₁ + (t₂ + 1) by omega, Nat.pow_add]
    ring
  constructor
  · rintro ⟨h1, u₂, hu₂odd, hyu, hdvd₂⟩
    obtain ⟨hxodd, hxpos, ⟨u₁, hu₁odd, hxu⟩, ha, _hnext⟩ := h1
    have hkey : 2 ^ s₁ * accel^[t₁ + 1] x + 1
        = 3 ^ (t₁ + 1) * u₁ := by
      have h := run_end_step_add_one_eq hxodd hxpos hu₁odd hxu
      rw [ha] at h
      simpa using h
    have hdist : 2 ^ s₁ * (accel^[t₁ + 1] x + 1)
        = 2 ^ s₁ * accel^[t₁ + 1] x + 2 ^ s₁ := by ring
    have hs₁pow : 1 ≤ 2 ^ s₁ := Nat.one_le_pow s₁ 2 (by omega)
    refine ⟨u₁, u₂, hu₁odd, hxu, hu₂odd, ?_, hdvd₂⟩
    calc 3 ^ (t₁ + 1) * u₁ + 2 ^ s₁ - 1
        = 2 ^ s₁ * (accel^[t₁ + 1] x + 1) := by
          rw [hdist]; omega
      _ = 2 ^ s₁ * (2 ^ (t₂ + 1) * u₂) := by rw [hyu]
      _ = 2 ^ (s₁ + t₂ + 1) * u₂ := (hfact u₂).symm
  · rintro ⟨u₁, u₂, hu₁odd, hxu, hu₂odd, heq, hdvd₂⟩
    obtain ⟨hxodd, hxpos⟩ := odd_pos_of_odd_cofactor hu₁odd hxu
    have hdvd₁ : 2 ^ (t₂ + 1 + s₁)
        ∣ 3 ^ (t₁ + 1) * u₁ + 2 ^ s₁ - 1 := by
      refine ⟨u₂, ?_⟩
      rw [show t₂ + 1 + s₁ = s₁ + t₂ + 1 by omega]
      exact heq
    have h1 : BlockAtLeast t₁ s₁ t₂ x :=
      blockAtLeast_of_dvd hs₁ hxodd hxpos hu₁odd hxu hdvd₁
    have ha := h1.2.2.2.1
    have hkey : 2 ^ s₁ * accel^[t₁ + 1] x + 1
        = 3 ^ (t₁ + 1) * u₁ := by
      have h := run_end_step_add_one_eq hxodd hxpos hu₁odd hxu
      rw [ha] at h
      simpa using h
    have hyu : accel^[t₁ + 1] x + 1 = 2 ^ (t₂ + 1) * u₂ := by
      have hdist : 2 ^ s₁ * (accel^[t₁ + 1] x + 1)
          = 2 ^ s₁ * accel^[t₁ + 1] x + 2 ^ s₁ := by ring
      have hs₁pow : 1 ≤ 2 ^ s₁ := Nat.one_le_pow s₁ 2 (by omega)
      apply Nat.mul_left_cancel (show 0 < 2 ^ s₁ from Nat.pow_pos (by omega))
      calc 2 ^ s₁ * (accel^[t₁ + 1] x + 1)
          = 3 ^ (t₁ + 1) * u₁ + 2 ^ s₁ - 1 := by
            rw [hdist]; omega
        _ = 2 ^ (s₁ + t₂ + 1) * u₂ := heq
        _ = 2 ^ s₁ * (2 ^ (t₂ + 1) * u₂) := hfact u₂
    exact ⟨h1, u₂, hu₂odd, hyu, hdvd₂⟩

/-! ## Pulling the `u₂`-class back to `u₁`

Fix a residue `w < 2 ^ M` for `u₂`.  The equation
`3 ^ (t₁ + 1) * u₁ + 2 ^ s₁ - 1 = 2 ^ (s₁ + t₂ + 1) * u₂` with
`u₂ % 2 ^ M = w` is equivalent to the single affine divisibility
`2 ^ (s₁ + t₂ + 1 + M) ∣ 3 ^ (t₁ + 1) * u₁ + d` with
`d = (2 ^ s₁ - 1) + (2 ^ (s₁ + t₂ + 1 + M) - 2 ^ (s₁ + t₂ + 1) * w)`,
which is odd when `s₁ ≥ 1`. -/

/-- Forward pullback: the two-block equation plus `u₂ % 2 ^ M = w`
gives the affine divisibility on `u₁`. -/
theorem affine_dvd_of_two_block_eq {t₁ s₁ t₂ M w u₁ u₂ : Nat}
    (hwlt : w < 2 ^ M)
    (heq : 3 ^ (t₁ + 1) * u₁ + 2 ^ s₁ - 1
      = 2 ^ (s₁ + t₂ + 1) * u₂)
    (hmod : u₂ % 2 ^ M = w) :
    2 ^ (s₁ + t₂ + 1 + M)
      ∣ 3 ^ (t₁ + 1) * u₁
        + ((2 ^ s₁ - 1)
          + (2 ^ (s₁ + t₂ + 1 + M) - 2 ^ (s₁ + t₂ + 1) * w)) := by
  have hle : w ≤ u₂ := by
    have h := Nat.mod_le u₂ (2 ^ M)
    rwa [hmod] at h
  obtain ⟨j, hj⟩ := exists_add_mul_of_mod_eq_le
    (show 0 < 2 ^ M from Nat.pow_pos (by omega)) hle
    (by rw [Nat.mod_eq_of_lt hwlt, hmod])
  have hfact : 2 ^ (s₁ + t₂ + 1 + M)
      = 2 ^ (s₁ + t₂ + 1) * 2 ^ M :=
    Nat.pow_add 2 (s₁ + t₂ + 1) M
  have hlt : 2 ^ (s₁ + t₂ + 1) * w < 2 ^ (s₁ + t₂ + 1 + M) := by
    calc 2 ^ (s₁ + t₂ + 1) * w
        < 2 ^ (s₁ + t₂ + 1) * 2 ^ M :=
          Nat.mul_lt_mul_of_pos_left hwlt (Nat.pow_pos (by omega))
      _ = 2 ^ (s₁ + t₂ + 1 + M) :=
          (Nat.pow_add 2 (s₁ + t₂ + 1) M).symm
  have hs₁pow : 1 ≤ 2 ^ s₁ := Nat.one_le_pow s₁ 2 (by omega)
  refine ⟨j + 1, ?_⟩
  have hexp : 2 ^ (s₁ + t₂ + 1) * u₂
      = 2 ^ (s₁ + t₂ + 1) * w + 2 ^ (s₁ + t₂ + 1) * (2 ^ M * j) := by
    rw [hj]; ring
  have hexp2 : 2 ^ (s₁ + t₂ + 1 + M) * (j + 1)
      = 2 ^ (s₁ + t₂ + 1 + M)
        + 2 ^ (s₁ + t₂ + 1) * (2 ^ M * j) := by
    rw [hfact]; ring
  omega

/-- Reverse pullback: the affine divisibility on `u₁` produces an
odd `u₂` in the class `w` modulo `2 ^ M` satisfying the two-block
equation. -/
theorem exists_u2_of_affine_dvd {t₁ s₁ t₂ M w u₁ : Nat}
    (hs₁ : 1 ≤ s₁) (hM : 1 ≤ M)
    (hwodd : w % 2 = 1) (hwlt : w < 2 ^ M)
    (hdvd : 2 ^ (s₁ + t₂ + 1 + M)
      ∣ 3 ^ (t₁ + 1) * u₁
        + ((2 ^ s₁ - 1)
          + (2 ^ (s₁ + t₂ + 1 + M) - 2 ^ (s₁ + t₂ + 1) * w))) :
    ∃ u₂ : Nat, u₂ % 2 = 1
      ∧ 3 ^ (t₁ + 1) * u₁ + 2 ^ s₁ - 1
          = 2 ^ (s₁ + t₂ + 1) * u₂
      ∧ u₂ % 2 ^ M = w := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, Nat.mul_zero] at hk
      have h2 : 2 ≤ 2 ^ s₁ := two_le_pow_two_of_one_le hs₁
      omega
    · exact hkpos
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hfact : 2 ^ (s₁ + t₂ + 1 + M)
      = 2 ^ (s₁ + t₂ + 1) * 2 ^ M :=
    Nat.pow_add 2 (s₁ + t₂ + 1) M
  have hlt : 2 ^ (s₁ + t₂ + 1) * w < 2 ^ (s₁ + t₂ + 1 + M) := by
    calc 2 ^ (s₁ + t₂ + 1) * w
        < 2 ^ (s₁ + t₂ + 1) * 2 ^ M :=
          Nat.mul_lt_mul_of_pos_left hwlt (Nat.pow_pos (by omega))
      _ = 2 ^ (s₁ + t₂ + 1 + M) :=
          (Nat.pow_add 2 (s₁ + t₂ + 1) M).symm
  have hs₁pow : 1 ≤ 2 ^ s₁ := Nat.one_le_pow s₁ 2 (by omega)
  refine ⟨w + 2 ^ M * k', ?_, ?_, ?_⟩
  · have heven : (2 ^ M * k') % 2 = 0 := even_pow_two_mul hM k'
    omega
  · have hexp : 2 ^ (s₁ + t₂ + 1) * (w + 2 ^ M * k')
        = 2 ^ (s₁ + t₂ + 1) * w
          + 2 ^ (s₁ + t₂ + 1 + M) * k' := by
      rw [hfact]; ring
    have hexpK : 2 ^ (s₁ + t₂ + 1 + M) * (k' + 1)
        = 2 ^ (s₁ + t₂ + 1 + M) * k'
          + 2 ^ (s₁ + t₂ + 1 + M) := by ring
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwlt]

/-! ## The generic two-block residue class -/

/-- **Generic two-block class.**  Given `s₁ ≥ 1`, `M ≥ 1` and one
odd cofactor `u₂₀` satisfying the second block's divisibility,
`TwoBlocksGen t₁ s₁ t₂ M d₂ x` holds iff `x` lies in a single odd
residue class modulo `2 ^ (t₁ + 1 + (s₁ + t₂ + 1 + M))`. -/
theorem twoBlocksGen_residue_class {t₁ s₁ t₂ M d₂ : Nat}
    (hs₁ : 1 ≤ s₁) (hM : 1 ≤ M)
    (hex : ∃ u₂₀ : Nat, u₂₀ % 2 = 1
      ∧ 2 ^ M ∣ 3 ^ (t₂ + 1) * u₂₀ + d₂) :
    ∃ c : Nat, c < 2 ^ (t₁ + 1 + (s₁ + t₂ + 1 + M)) ∧ c % 2 = 1
      ∧ ∀ x : Nat, TwoBlocksGen t₁ s₁ t₂ M d₂ x
          ↔ x % 2 ^ (t₁ + 1 + (s₁ + t₂ + 1 + M)) = c := by
  obtain ⟨u₂₀, hu₂₀odd, hdvd₂₀⟩ := hex
  have hwlt : u₂₀ % 2 ^ M < 2 ^ M :=
    Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hwodd : (u₂₀ % 2 ^ M) % 2 = 1 := by
    have h := mod_two_of_mod_pow_two (x := u₂₀) hM
    omega
  -- The pulled-back affine divisibility has odd constant term, so
  -- `exists_odd_dvd_odd_mul_add` supplies a representative `u₁₀`.
  have hd_odd : ((2 ^ s₁ - 1)
      + (2 ^ (s₁ + t₂ + 1 + M)
        - 2 ^ (s₁ + t₂ + 1) * (u₂₀ % 2 ^ M))) % 2 = 1 := by
    have hodd1 : (2 ^ s₁ - 1) % 2 = 1 := by
      have he := even_pow_two_of_one_le hs₁
      have h2 : 2 ≤ 2 ^ s₁ := two_le_pow_two_of_one_le hs₁
      omega
    have hevenK : (2 ^ (s₁ + t₂ + 1 + M)) % 2 = 0 :=
      even_pow_two_of_one_le (by omega)
    have hevenprod :
        (2 ^ (s₁ + t₂ + 1) * (u₂₀ % 2 ^ M)) % 2 = 0 :=
      even_pow_two_mul (by omega) _
    have hlt : 2 ^ (s₁ + t₂ + 1) * (u₂₀ % 2 ^ M)
        < 2 ^ (s₁ + t₂ + 1 + M) := by
      calc 2 ^ (s₁ + t₂ + 1) * (u₂₀ % 2 ^ M)
          < 2 ^ (s₁ + t₂ + 1) * 2 ^ M :=
            Nat.mul_lt_mul_of_pos_left hwlt
              (Nat.pow_pos (by omega))
        _ = 2 ^ (s₁ + t₂ + 1 + M) :=
          (Nat.pow_add 2 (s₁ + t₂ + 1) M).symm
    omega
  obtain ⟨u₁₀, hu₁₀odd, hu₁₀dvd⟩ :=
    exists_odd_dvd_odd_mul_add (A := 3 ^ (t₁ + 1))
      (three_pow_odd (t₁ + 1)) hd_odd (s₁ + t₂ + M)
  have hu₁₀dvd' : 2 ^ (s₁ + t₂ + 1 + M)
      ∣ 3 ^ (t₁ + 1) * u₁₀
        + ((2 ^ s₁ - 1)
          + (2 ^ (s₁ + t₂ + 1 + M)
            - 2 ^ (s₁ + t₂ + 1) * (u₂₀ % 2 ^ M))) := by
    have h := hu₁₀dvd
    rwa [show s₁ + t₂ + M + 1 = s₁ + t₂ + 1 + M by omega] at h
  obtain ⟨u₂₀', hu₂₀'odd, heq₀, hmod₀⟩ :=
    exists_u2_of_affine_dvd hs₁ hM hwodd hwlt hu₁₀dvd'
  have hdvd₂₀' : 2 ^ M ∣ 3 ^ (t₂ + 1) * u₂₀' + d₂ :=
    dvd_add_of_mod_eq hdvd₂₀ hmod₀.symm
  -- Representative starting value `x₀ = 2 ^ (t₁ + 1) * u₁₀ - 1`.
  have hu₁₀1 : 1 ≤ u₁₀ := by omega
  have hprod_ge : 2 ≤ 2 ^ (t₁ + 1) * u₁₀ := by
    have h1 : 2 * 1 ≤ 2 ^ (t₁ + 1) * u₁₀ :=
      Nat.mul_le_mul (two_le_pow_two_of_one_le (by omega)) hu₁₀1
    omega
  have hxu₀ : (2 ^ (t₁ + 1) * u₁₀ - 1) + 1
      = 2 ^ (t₁ + 1) * u₁₀ := by omega
  obtain ⟨hx₀odd, _hx₀pos⟩ := odd_pos_of_odd_cofactor hu₁₀odd hxu₀
  have _hgen₀ : TwoBlocksGen t₁ s₁ t₂ M d₂
      (2 ^ (t₁ + 1) * u₁₀ - 1) :=
    (twoBlocksGen_iff_exists hs₁).mpr
      ⟨u₁₀, u₂₀', hu₁₀odd, hxu₀, hu₂₀'odd, heq₀, hdvd₂₀'⟩
  refine ⟨(2 ^ (t₁ + 1) * u₁₀ - 1)
      % 2 ^ (t₁ + 1 + (s₁ + t₂ + 1 + M)),
    Nat.mod_lt _ (Nat.pow_pos (by omega)), ?_, ?_⟩
  · rw [mod_two_of_mod_pow_two (by omega :
      1 ≤ t₁ + 1 + (s₁ + t₂ + 1 + M))]
    exact hx₀odd
  · intro x
    constructor
    · intro h
      obtain ⟨u₁, u₂, _hu₁odd, hxu, _hu₂odd, heq, hdvd₂⟩ :=
        (twoBlocksGen_iff_exists hs₁).mp h
      have hmod₂ : u₂ % 2 ^ M = u₂₀ % 2 ^ M :=
        u_unique_mod_of_dvd hdvd₂ hdvd₂₀
      have haff := affine_dvd_of_two_block_eq hwlt heq hmod₂
      have humod : u₁ % 2 ^ (s₁ + t₂ + 1 + M)
          = u₁₀ % 2 ^ (s₁ + t₂ + 1 + M) :=
        u_unique_mod_of_dvd haff hu₁₀dvd'
      exact x_mod_eq_of_u_mod_eq hxu hxu₀ humod
    · intro hx
      obtain ⟨u₁, hxu⟩ := exists_cofactor_of_mod_eq hxu₀ hx
      have humod : u₁ % 2 ^ (s₁ + t₂ + 1 + M)
          = u₁₀ % 2 ^ (s₁ + t₂ + 1 + M) :=
        u_mod_eq_of_x_mod_eq hxu hxu₀ hx
      have hu₁odd : u₁ % 2 = 1 := by
        have h1 := mod_two_of_mod_pow_two (x := u₁)
          (show 1 ≤ s₁ + t₂ + 1 + M by omega)
        have h2 := mod_two_of_mod_pow_two (x := u₁₀)
          (show 1 ≤ s₁ + t₂ + 1 + M by omega)
        omega
      have haff := dvd_add_of_mod_eq hu₁₀dvd' humod.symm
      obtain ⟨u₂, hu₂odd, heq, hmod₂⟩ :=
        exists_u2_of_affine_dvd hs₁ hM hwodd hwlt haff
      have hdvd₂ : 2 ^ M ∣ 3 ^ (t₂ + 1) * u₂ + d₂ :=
        dvd_add_of_mod_eq hdvd₂₀ hmod₂.symm
      exact (twoBlocksGen_iff_exists hs₁).mpr
        ⟨u₁, u₂, hu₁odd, hxu, hu₂odd, heq, hdvd₂⟩

/-! ## Instantiations: at-least and exact second block -/

/-- **Two-block class, at-least form.**  For `s₁, s₂ ≥ 1` there is
a single odd residue `c` modulo `2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 3)`
such that `x` realizes blocks `(t₁, s₁, t₂)` then `(t₂, s₂, r₂)`
(next run at least `r₂`) iff `x % 2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 3)
= c`. -/
theorem twoBlocksAtLeast_residue_class (t₁ s₁ t₂ s₂ r₂ : Nat)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    ∃ c : Nat, c < 2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 3) ∧ c % 2 = 1
      ∧ ∀ x : Nat, TwoBlocksAtLeast t₁ s₁ t₂ s₂ r₂ x
          ↔ x % 2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 3) = c := by
  have hiff : ∀ x : Nat, TwoBlocksAtLeast t₁ s₁ t₂ s₂ r₂ x
      ↔ TwoBlocksGen t₁ s₁ t₂ (r₂ + 1 + s₂) (2 ^ s₂ - 1) x := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨u₂, hu₂odd, hyu, hdvd⟩ :=
        (blockAtLeast_iff_exists_dvd hs₂).mp h2
      refine ⟨h1, u₂, hu₂odd, hyu, ?_⟩
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      have hs₂pow : 1 ≤ 2 ^ s₂ := Nat.one_le_pow s₂ 2 (by omega)
      omega
    · rintro ⟨h1, u₂, hu₂odd, hyu, hdvd⟩
      refine ⟨h1, (blockAtLeast_iff_exists_dvd hs₂).mpr
        ⟨u₂, hu₂odd, hyu, ?_⟩⟩
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      have hs₂pow : 1 ≤ 2 ^ s₂ := Nat.one_le_pow s₂ 2 (by omega)
      omega
  have hex : ∃ u₂₀ : Nat, u₂₀ % 2 = 1
      ∧ 2 ^ (r₂ + 1 + s₂) ∣ 3 ^ (t₂ + 1) * u₂₀ + (2 ^ s₂ - 1) := by
    obtain ⟨y, hy⟩ := exists_blockAtLeast t₂ s₂ r₂ hs₂
    obtain ⟨u₂₀, hu₂₀odd, _hyu, hdvd⟩ :=
      (blockAtLeast_iff_exists_dvd hs₂).mp hy
    refine ⟨u₂₀, hu₂₀odd, ?_⟩
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have hs₂pow : 1 ≤ 2 ^ s₂ := Nat.one_le_pow s₂ 2 (by omega)
    omega
  obtain ⟨c, hc, hcodd, hclass⟩ :=
    twoBlocksGen_residue_class hs₁ (by omega) hex
  have hexp : t₁ + 1 + (s₁ + t₂ + 1 + (r₂ + 1 + s₂))
      = t₁ + s₁ + t₂ + s₂ + r₂ + 3 := by omega
  rw [hexp] at hc hclass
  exact ⟨c, hc, hcodd, fun x => (hiff x).trans (hclass x)⟩

/-- **Two-block class, exact form.**  For `s₁, s₂ ≥ 1` there is a
single odd residue `c` modulo `2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 4)`
such that `x` realizes blocks `(t₁, s₁, t₂)` then `(t₂, s₂, r₂)`
(next run exactly `r₂`) iff `x % 2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 4)
= c`. -/
theorem twoBlocksExact_residue_class (t₁ s₁ t₂ s₂ r₂ : Nat)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    ∃ c : Nat, c < 2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 4) ∧ c % 2 = 1
      ∧ ∀ x : Nat, TwoBlocksExact t₁ s₁ t₂ s₂ r₂ x
          ↔ x % 2 ^ (t₁ + s₁ + t₂ + s₂ + r₂ + 4) = c := by
  have hiff : ∀ x : Nat, TwoBlocksExact t₁ s₁ t₂ s₂ r₂ x
      ↔ TwoBlocksGen t₁ s₁ t₂ (r₂ + 1 + s₂ + 1)
          (2 ^ s₂ + 2 ^ (r₂ + 1 + s₂) - 1) x := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨u₂, hu₂odd, hyu, hdvd⟩ :=
        (blockExact_iff_exists_shifted_dvd hs₂).mp h2
      exact ⟨h1, u₂, hu₂odd, hyu, hdvd⟩
    · rintro ⟨h1, u₂, hu₂odd, hyu, hdvd⟩
      exact ⟨h1, (blockExact_iff_exists_shifted_dvd hs₂).mpr
        ⟨u₂, hu₂odd, hyu, hdvd⟩⟩
  have hex : ∃ u₂₀ : Nat, u₂₀ % 2 = 1
      ∧ 2 ^ (r₂ + 1 + s₂ + 1)
          ∣ 3 ^ (t₂ + 1) * u₂₀
            + (2 ^ s₂ + 2 ^ (r₂ + 1 + s₂) - 1) := by
    obtain ⟨y, hy⟩ := exists_blockExact t₂ s₂ r₂ hs₂
    obtain ⟨u₂₀, hu₂₀odd, _hyu, hdvd⟩ :=
      (blockExact_iff_exists_shifted_dvd hs₂).mp hy
    exact ⟨u₂₀, hu₂₀odd, hdvd⟩
  obtain ⟨c, hc, hcodd, hclass⟩ :=
    twoBlocksGen_residue_class hs₁ (by omega) hex
  have hexp : t₁ + 1 + (s₁ + t₂ + 1 + (r₂ + 1 + s₂ + 1))
      = t₁ + s₁ + t₂ + s₂ + r₂ + 4 := by omega
  rw [hexp] at hc hclass
  exact ⟨c, hc, hcodd, fun x => (hiff x).trans (hclass x)⟩

/-! ## Finite counts for two blocks (via `BlockCount.lean`) -/

open Classical in
/-- Exactly `2 ^ (N - (t₁ + s₁ + t₂ + s₂ + r₂ + 3))` residues
`x < 2 ^ N` realize two at-least blocks, for
`N ≥ t₁ + s₁ + t₂ + s₂ + r₂ + 3`. -/
theorem twoBlocksAtLeast_count_range {t₁ s₁ t₂ s₂ r₂ N : Nat}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hN : t₁ + s₁ + t₂ + s₂ + r₂ + 3 ≤ N) :
    ((Finset.range (2 ^ N)).filter
        (TwoBlocksAtLeast t₁ s₁ t₂ s₂ r₂)).card
      = 2 ^ (N - (t₁ + s₁ + t₂ + s₂ + r₂ + 3)) := by
  obtain ⟨c, hc, _hcodd, hclass⟩ :=
    twoBlocksAtLeast_residue_class t₁ s₁ t₂ s₂ r₂ hs₁ hs₂
  exact card_range_filter_of_residue_class hN hc hclass

open Classical in
/-- Exactly `2 ^ (N - (t₁ + s₁ + t₂ + s₂ + r₂ + 4))` residues
`x < 2 ^ N` realize two blocks with exact second next run, for
`N ≥ t₁ + s₁ + t₂ + s₂ + r₂ + 4`. -/
theorem twoBlocksExact_count_range {t₁ s₁ t₂ s₂ r₂ N : Nat}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hN : t₁ + s₁ + t₂ + s₂ + r₂ + 4 ≤ N) :
    ((Finset.range (2 ^ N)).filter
        (TwoBlocksExact t₁ s₁ t₂ s₂ r₂)).card
      = 2 ^ (N - (t₁ + s₁ + t₂ + s₂ + r₂ + 4)) := by
  obtain ⟨c, hc, _hcodd, hclass⟩ :=
    twoBlocksExact_residue_class t₁ s₁ t₂ s₂ r₂ hs₁ hs₂
  exact card_range_filter_of_residue_class hN hc hclass

/-! ## Concrete sanity example: `(2, 1, 2, 1, 0)`, class `231 mod 1024`

`x = 231` has block `(2, 1, 2)` (`block_class_concrete`) and lands
at `391`, which has block `(2, 1, 0)` exactly: `391 + 1 = 8 * 49`
and the shifted divisibility `8 ∣ 27 * 49 + (2 + 4 - 1) = 1328`.
So the exact two-block class is `231` modulo
`2 ^ (2 + 1 + 2 + 1 + 0 + 4) = 1024`. -/

theorem twoBlocksExact_class_concrete :
    ∀ x : Nat, TwoBlocksExact 2 1 2 1 0 x ↔ x % 2 ^ 10 = 231 := by
  obtain ⟨c, _hc, _hcodd, hclass⟩ :=
    twoBlocksExact_residue_class 2 1 2 1 0 (by decide) (by decide)
  have h231 : TwoBlocksExact 2 1 2 1 0 231 := by
    refine ⟨(block_class_concrete.1 231).mpr (by decide), ?_⟩
    obtain ⟨_ha7, _hq7, _hnot7, _ha231, hq231, _hnext231,
      _hnot231⟩ := next_run_not_determined_concrete
    rw [hq231]
    exact (blockExact_iff_exists_shifted_dvd
      (show 1 ≤ 1 by decide)).mpr
      ⟨49, by decide, by decide, by decide⟩
  have hc_eq : c = 231 := by
    have h := (hclass 231).mp h231
    have hmod : 231 % 2 ^ (2 + 1 + 2 + 1 + 0 + 4) = 231 := by decide
    omega
  intro x
  have h := hclass x
  rw [hc_eq] at h
  exact h

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear.
#print axioms CollatzFormal.even_pow_two_mul
#print axioms CollatzFormal.even_pow_two_of_one_le
#print axioms CollatzFormal.twoBlocksGen_iff_exists
#print axioms CollatzFormal.affine_dvd_of_two_block_eq
#print axioms CollatzFormal.exists_u2_of_affine_dvd
#print axioms CollatzFormal.twoBlocksGen_residue_class
#print axioms CollatzFormal.twoBlocksAtLeast_residue_class
#print axioms CollatzFormal.twoBlocksExact_residue_class
#print axioms CollatzFormal.twoBlocksAtLeast_count_range
#print axioms CollatzFormal.twoBlocksExact_count_range
#print axioms CollatzFormal.twoBlocksExact_class_concrete
