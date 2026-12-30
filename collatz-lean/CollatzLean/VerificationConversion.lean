/-
Track B, 30 December 2026 (extra session requested by מישאל):
conversion of the cited computational verification from the
standard Collatz map to the accelerated form `CitedVerification`
(`PredVerification.lean`), which is what the `m_loc ≥ 92` chain
consumes at `X0 = 2 ^ 71`.

What is proved here, and what is not:

* The standard map is defined below (`collatz`): halve if even,
  `3 * n + 1` if odd.
* The cited verification is stated as the explicit hypothesis
  `StandardVerification (2 ^ 71)`, in exactly the literature form:
  every `0 < n < 2 ^ 71` reaches `1` under iteration of `collatz`.
  This file does NOT prove that verification; it remains the cited
  external input.
* The conversion IS proved:
  `citedVerification_two_pow_71_of_standard` derives
  `CitedVerification (2 ^ 71)` (every odd `0 < y ≤ 2 ^ 71` reaches
  `1` under iteration of `accel`) from
  `StandardVerification (2 ^ 71)`, with no other hypothesis.

Boundary check (adversarial): the accelerated form allows
`y ≤ 2 ^ 71` while the standard form requires `n < 2 ^ 71`.  There
is no gap: `2 ^ 71` itself is even (`two_pow_71_even`), so an odd
`y ≤ 2 ^ 71` automatically satisfies `y < 2 ^ 71`
(`odd_lt_two_pow_71_of_le`).  The general form of the conversion
needs exactly this: `citedVerification_of_standardVerification`
assumes `X0 % 2 = 0`, and that hypothesis cannot be dropped in
general (for odd `X0`, the point `y = X0` is in the accelerated
statement but outside the standard one).

Conversion idea.  For odd positive `y`, one accelerated step is
`accelExp y + 1` standard steps: `y ↦ 3 * y + 1 = 2 ^ a * accel y`
followed by `a = accelExp y` halvings
(`collatz_iterate_accel`).  If the standard orbit of `y` reaches
`1` in `t` steps, strong induction on `t` extracts an accelerated
orbit reaching `1` (`accel_reaches_one_of_collatz`): if
`t ≥ a + 1`, peel off the first accelerated step and recurse on
`accel y` with `t - (a + 1) < t` standard steps remaining; if
`t < a + 1` and `t ≥ 1`, the orbit would have to hit `1` during
the initial halvings, i.e. `2 ^ (a - u) * accel y = 1` with
`a - u ≥ 1` and `accel y ≥ 1`, impossible; and `t = 0` means
`y = 1`, already done.  So no standard orbit can "sneak past"
the accelerated values: it passes through every `accel` iterate,
and reaching `1` standardly forces reaching `1` acceleratedly.

Imports: `CollatzLean.PredVerification` only (hence `Bridge`,
`Connection`, ... transitively); never all of Mathlib.
-/

import CollatzLean.PredVerification

namespace CollatzFormal

/-! ## The standard Collatz map -/

/-- The standard Collatz map: halve if even, `3 * n + 1` if odd.
(`collatz 0 = 0`; only positive inputs matter below.) -/
def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatz_of_even {n : ℕ} (hn : n % 2 = 0) :
    collatz n = n / 2 := by
  simp [collatz, hn]

theorem collatz_of_odd {n : ℕ} (hn : n % 2 = 1) :
    collatz n = 3 * n + 1 := by
  unfold collatz
  rw [ite_eq_right (by omega)]

/-- Sanity checks on the definition (adversarial: the map really is
the standard one, including the `1 ↦ 4 ↦ 2 ↦ 1` cycle). -/
theorem collatz_sanity :
    collatz 3 = 10 ∧ collatz^[2] 3 = 5 ∧ collatz 1 = 4
      ∧ collatz^[3] 1 = 1 ∧ accel 3 = 5 := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  exact (accel_unique (x := 3) (a := 1) (y := 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.symm

/-! ## Halvings, and one accelerated step as standard steps -/

/-- `k` standard steps halve away a factor `2 ^ k` exactly:
`collatz^[k] (2 ^ k * z) = z` for every `z`. -/
theorem collatz_iterate_pow_two_mul (k z : ℕ) :
    collatz^[k] (2 ^ k * z) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hstep : collatz (2 ^ (k + 1) * z) = 2 ^ k * z := by
        have heq : 2 ^ (k + 1) * z = 2 * (2 ^ k * z) := by
          rw [pow_succ]; ring
        rw [heq, collatz_of_even (by simp)]
        simp
      rw [hstep, ih]

/-- One accelerated step is `accelExp y + 1` standard steps:
`y ↦ 3 * y + 1 = 2 ^ (accelExp y) * accel y`, then `accelExp y`
halvings land on `accel y`. -/
theorem collatz_iterate_accel {y : ℕ} (hyodd : y % 2 = 1)
    (hypos : 0 < y) :
    collatz^[accelExp y + 1] y = accel y := by
  obtain ⟨-, -, -, hspec⟩ := accel_spec hyodd hypos
  calc collatz^[accelExp y + 1] y
      = collatz^[accelExp y] (collatz y) := by
        rw [Function.iterate_add_apply, Function.iterate_one]
    _ = collatz^[accelExp y] (2 ^ (accelExp y) * accel y) := by
        rw [collatz_of_odd hyodd, ← hspec]
    _ = accel y := collatz_iterate_pow_two_mul _ _

/-! ## Standard reaching `1` forces accelerated reaching `1` -/

/-- Core conversion lemma.  If the standard orbit of an odd
positive `y` reaches `1` (in some number `t` of steps), then the
accelerated orbit of `y` reaches `1`.  Strong induction on `t`,
peeling off one accelerated step (`accelExp y + 1` standard steps)
at a time; reaching `1` strictly inside the first block of
halvings is impossible, as shown in the `t < accelExp y + 1`
branch. -/
theorem accel_reaches_one_of_collatz :
    ∀ (t y : ℕ), y % 2 = 1 → 0 < y → collatz^[t] y = 1 →
      ∃ s, accel^[s] y = 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
      intro y hyodd hypos h
      by_cases hy1 : y = 1
      · exact ⟨0, by simp [hy1]⟩
      obtain ⟨ha, hzodd, hzpos, hspec⟩ := accel_spec hyodd hypos
      by_cases hle : accelExp y + 1 ≤ t
      · -- Peel off the first accelerated step and recurse.
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + (accelExp y + 1) :=
          ⟨t - (accelExp y + 1), by omega⟩
        have h' : collatz^[t'] (accel y) = 1 := by
          have hh := h
          rwa [Function.iterate_add_apply,
            collatz_iterate_accel hyodd hypos] at hh
        obtain ⟨s, hs⟩ := ih t' (by omega) (accel y) hzodd hzpos h'
        exact ⟨s + 1, by rw [Function.iterate_succ_apply, hs]⟩
      · -- `t < accelExp y + 1`: `t = 0` gives `y = 1` (excluded);
        -- `t = u + 1` would hit `1` during the initial halvings.
        have hle : t < accelExp y + 1 := by omega
        cases t with
        | zero => simp at h; exact absurd h hy1
        | succ u =>
            have hu : u < accelExp y := by omega
            have h1 : collatz^[u]
                (2 ^ (accelExp y) * accel y) = 1 := by
              have hh := h
              rwa [Function.iterate_succ_apply,
                collatz_of_odd hyodd, ← hspec] at hh
            have hdecomp : 2 ^ (accelExp y) * accel y
                = 2 ^ u * (2 ^ (accelExp y - u) * accel y) := by
              calc 2 ^ (accelExp y) * accel y
                  = 2 ^ (u + (accelExp y - u)) * accel y := by
                    rw [show u + (accelExp y - u) = accelExp y by omega]
                _ = 2 ^ u * (2 ^ (accelExp y - u) * accel y) := by
                    rw [pow_add]; ring
            rw [hdecomp, collatz_iterate_pow_two_mul] at h1
            have hpow : 2 ≤ 2 ^ (accelExp y - u) := by
              calc (2 : ℕ) = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (accelExp y - u) :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
            have hge : 2 * 1 ≤ 2 ^ (accelExp y - u) * accel y :=
              Nat.mul_le_mul hpow hzpos
            omega

/-! ## The cited verification: standard form, and the conversion -/

/-- The cited computational verification in standard form, as an
explicit hypothesis: every `0 < n < N` reaches `1` under iteration
of the standard map `collatz`.  At `N = 2 ^ 71` this is exactly
the literature statement; it is NOT proved here. -/
def StandardVerification (N : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n < N → ∃ t, collatz^[t] n = 1

/-- `StandardVerification` unfolds to exactly the literature form;
no weakening. -/
theorem standardVerification_iff (N : ℕ) :
    StandardVerification N ↔
      ∀ n : ℕ, 0 < n → n < N → ∃ t, collatz^[t] n = 1 :=
  Iff.rfl

/-- General conversion: for even `X0`, the standard verification
below `X0` implies the accelerated verification up to `X0`
(`CitedVerification X0`).  Evenness of `X0` is exactly what closes
the `<` versus `≤` boundary: an odd `y ≤ X0` cannot equal the
even `X0`, so `y < X0` and the standard hypothesis applies. -/
theorem citedVerification_of_standardVerification {X0 : ℕ}
    (hX0even : X0 % 2 = 0) (hstd : StandardVerification X0) :
    CitedVerification X0 := by
  intro y hyodd hypos hyle
  have hyne : y ≠ X0 := by
    intro he
    subst he
    omega
  have hylt : y < X0 := by omega
  obtain ⟨t, ht⟩ := hstd y hypos hylt
  exact accel_reaches_one_of_collatz t y hyodd hypos ht

/-- Boundary fact: `2 ^ 71` is even, so it is not itself an odd
point of the accelerated statement. -/
theorem two_pow_71_even : (2 ^ 71) % 2 = 0 := by
  have h : (2 : ℕ) ^ 71 = 2 * 2 ^ 70 := by
    rw [show 71 = 70 + 1 from rfl, pow_succ]; ring
  rw [h]; simp

/-- Boundary, stated explicitly: odd `y ≤ 2 ^ 71` implies
`y < 2 ^ 71`.  No gap between the accelerated `≤` and the
standard `<`. -/
theorem odd_lt_two_pow_71_of_le {y : ℕ} (hyodd : y % 2 = 1)
    (hyle : y ≤ 2 ^ 71) : y < 2 ^ 71 := by
  have hyne : y ≠ 2 ^ 71 := by
    intro he
    subst he
    rw [two_pow_71_even] at hyodd
    exact absurd hyodd (by norm_num)
  omega

/-- Main theorem: the cited standard verification
(`StandardVerification (2 ^ 71)`: every `0 < n < 2 ^ 71` reaches
`1` under the standard map) implies the accelerated form consumed
by the `m_loc ≥ 92` chain, `CitedVerification (2 ^ 71)` (every odd
`0 < y ≤ 2 ^ 71` reaches `1` under `accel`).  The standard
verification itself remains the cited external hypothesis; the
conversion is fully formalized. -/
theorem citedVerification_two_pow_71_of_standard
    (hstd : StandardVerification (2 ^ 71)) :
    CitedVerification (2 ^ 71) :=
  citedVerification_of_standardVerification two_pow_71_even hstd

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.collatz_of_even
#print axioms CollatzFormal.collatz_of_odd
#print axioms CollatzFormal.collatz_sanity
#print axioms CollatzFormal.collatz_iterate_pow_two_mul
#print axioms CollatzFormal.collatz_iterate_accel
#print axioms CollatzFormal.accel_reaches_one_of_collatz
#print axioms CollatzFormal.standardVerification_iff
#print axioms CollatzFormal.citedVerification_of_standardVerification
#print axioms CollatzFormal.two_pow_71_even
#print axioms CollatzFormal.odd_lt_two_pow_71_of_le
#print axioms CollatzFormal.citedVerification_two_pow_71_of_standard
