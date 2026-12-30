/-
Track C, 29 December 2026 (midday session): affine closed form and
descent criterion for a prescribed finite list of blocks, building on
`BlockList.lean`.

For a block list `L = [(t₁, s₁), …, (tₙ, sₙ)]` in the exact semantics
of `BlocksAtLeast` / `BlocksExact` (`BlockList.lean`, on top of
`BlockAtLeast` from `JointClass.lean`), define explicitly, by recursion
on `L`:

* `blockOddSteps L = Σᵢ (tᵢ + 1)` — total accelerated (odd) steps `K`;
* `blockDivisions L = Σᵢ (tᵢ + sᵢ + 1)` — total divisions by `2`, `M`
  (this is `blockCost L`; also `M = K + Σᵢ sᵢ`);
* `blockAffineConst L = C`, where one block `(t, s)` contributes
  `3 ^ (t + 1) - 2 ^ (t + 1)` and composition is
  `C = 3 ^ K_rest * C_head + 2 ^ M_head * C_rest`;
* `blockLanding L x`, the value after the whole list, which is
  `accel ^ [K] x` for every `x` (`blockLanding_eq_accel_iterate`).

Main result (`blocksAtLeast_affine`, `blocksExact_affine`): every start
`x` realizing `L` (with any final next-run condition `r`, at-least or
exact) satisfies the division-free affine identity

  `2 ^ M * blockLanding L x = 3 ^ K * x + C`,

i.e. `blockLanding L x = (3 ^ K * x + C) / 2 ^ M` in `Nat` division
and over `ℚ`.  One block is the case
`2 ^ (t + s + 1) * accel ^ [t + 1] x
  = 3 ^ (t + 1) * x + (3 ^ (t + 1) - 2 ^ (t + 1))`
(`blockAtLeast_affine`), from the run closed form packaged in
`run_end_step_add_one_eq`; the list case is induction composing the
affine maps.  `C > 0` iff `L` is nonempty
(`blockAffineConst_pos_of_ne_nil`, `blockAffineConst_eq_zero_iff`).

Descent criterion: if `3 ^ K < 2 ^ M`, then exactly
(`blocksAtLeast_landing_lt_iff` and the `=` / `>` companions)

  `blockLanding L x < x ↔ C < (2 ^ M - 3 ^ K) * x`
  `↔ (C : ℚ) / (2 ^ M - 3 ^ K) < x`

(`blocksAtLeast_landing_lt_iff_rat`), so all sufficiently large
realizing starts descend (`blocksAtLeast_landing_lt_of_const_lt`;
some realizing start descends, via the residue class of
`BlockList.lean`, in `exists_blocksAtLeast_landing_lt_of_pow_lt`).
Otherwise, if `2 ^ M ≤ 3 ^ K` and `L` is nonempty (so `C > 0`),
descent and equality are both impossible: every realizing start
strictly ascends (`blocksAtLeast_landing_gt_of_pow_le`).  The empty
list has `K = M = C = 0` and landing `x` itself.

Concrete example: `L = [(2, 1), (2, 1), (0, 5)]` has `K = 7`,
`M = 14`, `C = 2707`; every exact realization with `r = 4` satisfies
`2 ^ 14 * landing = 3 ^ 7 * x + 2707` and descends, and the
representative `231` of `blocksExact_three_concrete` lands at `31`.
Ascent example: one block `(2, 1)` has `K = 3`, `M = 4`, `3 ^ 3 > 2 ^ 4`,
so every realization strictly ascends.

The residue-class representative `c` of `BlockList.lean` remains
existential (no closed form for `c` is claimed here; the closed form
is for the landing value), and density as a limit is still not
formalized.  Imports: only `CollatzLean.BlockList` (specific Mathlib
modules transitively, never all of Mathlib).  Infrastructure about
finite prescribed block itineraries; not a proof of Collatz.
-/

import CollatzLean.BlockList

namespace CollatzFormal

/-! ## Explicit affine data of a block list -/

/-- Total number of accelerated (odd) steps of a block list:
`K = Σᵢ (tᵢ + 1)`.  Also the number of `accel` iterates to the
landing value. -/
def blockOddSteps : List (Nat × Nat) → Nat
  | [] => 0
  | (t, _) :: rest => (t + 1) + blockOddSteps rest

/-- Total number of divisions by `2` of a block list:
`M = Σᵢ (tᵢ + sᵢ + 1)`.  This is `blockCost L`
(`blockDivisions_eq_blockCost`). -/
def blockDivisions : List (Nat × Nat) → Nat
  | [] => 0
  | (t, s) :: rest => (t + s + 1) + blockDivisions rest

/-- Sum of the second block parameters, `Σᵢ sᵢ`; the excess of
divisions over odd steps. -/
def blockSecondSum : List (Nat × Nat) → Nat
  | [] => 0
  | (_, s) :: rest => s + blockSecondSum rest

/-- The affine constant `C` of a block list.  One block `(t, s)`
contributes `3 ^ (t + 1) - 2 ^ (t + 1)`; composing a head block with
the tail list `rest` gives
`3 ^ (blockOddSteps rest) * C_head
  + 2 ^ (t + s + 1) * blockAffineConst rest`. -/
def blockAffineConst : List (Nat × Nat) → Nat
  | [] => 0
  | (t, s) :: rest =>
      3 ^ blockOddSteps rest * (3 ^ (t + 1) - 2 ^ (t + 1))
        + 2 ^ (t + s + 1) * blockAffineConst rest

/-- The landing value after a block list: apply `accel ^ [t + 1]` for
each block `(t, s)` in order.  Equals `accel ^ [blockOddSteps L] x`
for every `x` (`blockLanding_eq_accel_iterate`). -/
noncomputable def blockLanding : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (t, _) :: rest, x => blockLanding rest (accel^[t + 1] x)

/-- Total divisions is the block cost of `BlockList.lean`. -/
theorem blockDivisions_eq_blockCost (L : List (Nat × Nat)) :
    blockDivisions L = blockCost L := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨t, s⟩ := p
    simp only [blockDivisions, blockCost_cons, ih]

/-- Total divisions = total odd steps + `Σᵢ sᵢ`: each block `(t, s)`
divides `s` more times than it has odd steps. -/
theorem blockDivisions_eq_oddSteps_add (L : List (Nat × Nat)) :
    blockDivisions L = blockOddSteps L + blockSecondSum L := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨t, s⟩ := p
    simp only [blockDivisions, blockOddSteps, blockSecondSum, ih]
    omega

/-- The landing value is `accel` iterated `K = blockOddSteps L`
times, for every starting value `x` (no realization hypothesis). -/
theorem blockLanding_eq_accel_iterate (L : List (Nat × Nat)) (x : Nat) :
    blockLanding L x = accel^[blockOddSteps L] x := by
  induction L generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨t, s⟩ := p
    show blockLanding rest (accel^[t + 1] x)
      = accel^[(t + 1) + blockOddSteps rest] x
    rw [ih, ← Function.iterate_add_apply,
      Nat.add_comm (blockOddSteps rest) (t + 1)]

/-- `2 ^ n < 3 ^ n` for `n ≥ 1`. -/
theorem pow_two_lt_pow_three {n : Nat} (hn : n ≠ 0) :
    2 ^ n < 3 ^ n :=
  Nat.pow_lt_pow_left (by omega) hn

/-- The affine constant of a nonempty block list is positive: the
head block contributes `3 ^ (t + 1) - 2 ^ (t + 1) > 0`, scaled by a
power of `3`. -/
theorem blockAffineConst_pos_of_ne_nil {L : List (Nat × Nat)}
    (hL : L ≠ []) : 0 < blockAffineConst L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons p rest =>
    obtain ⟨t, s⟩ := p
    have hlt : 2 ^ (t + 1) < 3 ^ (t + 1) :=
      pow_two_lt_pow_three (by omega)
    have hpos : 0 < 3 ^ blockOddSteps rest
        * (3 ^ (t + 1) - 2 ^ (t + 1)) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    show 0 < 3 ^ blockOddSteps rest * (3 ^ (t + 1) - 2 ^ (t + 1))
      + 2 ^ (t + s + 1) * blockAffineConst rest
    omega

/-- The affine constant is `0` exactly for the empty list. -/
theorem blockAffineConst_eq_zero_iff {L : List (Nat × Nat)} :
    blockAffineConst L = 0 ↔ L = [] := by
  constructor
  · intro h
    by_contra hL
    have hpos := blockAffineConst_pos_of_ne_nil hL
    omega
  · intro h
    rw [h]
    rfl

/-! ## One block is affine -/

/-- **One block, affine form.**  A block transition `(t, s, r)`
(any next-run condition `r`) lands at
`accel ^ [t + 1] x = (3 ^ (t + 1) * x + (3 ^ (t + 1) - 2 ^ (t + 1)))
  / 2 ^ (t + s + 1)`, in division-free form.  Here `K = t + 1` odd
steps and `M = t + s + 1` divisions. -/
theorem blockAtLeast_affine {t s r x : Nat}
    (h : BlockAtLeast t s r x) :
    2 ^ (t + s + 1) * accel^[t + 1] x
      = 3 ^ (t + 1) * x + (3 ^ (t + 1) - 2 ^ (t + 1)) := by
  obtain ⟨hxodd, hxpos, ⟨u, huodd, hxu⟩, ha, _hnext⟩ := h
  have hstep : 2 ^ s * accel^[t + 1] x + 1 = 3 ^ (t + 1) * u := by
    have h := run_end_step_add_one_eq hxodd hxpos huodd hxu
    rw [ha] at h
    simpa using h
  have hkey : 2 ^ (t + s + 1) * accel^[t + 1] x + 2 ^ (t + 1)
      = 3 ^ (t + 1) * (x + 1) := by
    calc 2 ^ (t + s + 1) * accel^[t + 1] x + 2 ^ (t + 1)
        = 2 ^ (t + 1) * (2 ^ s * accel^[t + 1] x + 1) := by
          rw [show t + s + 1 = (t + 1) + s by omega, Nat.pow_add]
          ring
      _ = 2 ^ (t + 1) * (3 ^ (t + 1) * u) := by rw [hstep]
      _ = 3 ^ (t + 1) * (2 ^ (t + 1) * u) := by ring
      _ = 3 ^ (t + 1) * (x + 1) := by rw [← hxu]
  have hexp : 3 ^ (t + 1) * (x + 1) = 3 ^ (t + 1) * x + 3 ^ (t + 1) := by
    ring
  have hle : 2 ^ (t + 1) ≤ 3 ^ (t + 1) :=
    le_of_lt (pow_two_lt_pow_three (by omega))
  omega

/-! ## A list of blocks is affine -/

/-- Exact realizations are at-least realizations with the same final
`r` (the exact form only adds the failure of one more run step). -/
theorem blocksExact_blocksAtLeast (L : List (Nat × Nat)) :
    ∀ r x : Nat, BlocksExact L r x → BlocksAtLeast L r x := by
  induction L with
  | nil =>
    intro r x h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  | cons p rest ih =>
    obtain ⟨t, s⟩ := p
    intro r x h
    exact ⟨h.1, ih r _ h.2⟩

/-- **Affine closed form, at-least form.**  Every start `x` realizing
the block list `L` with final next run length at least `r` satisfies
`2 ^ M * blockLanding L x = 3 ^ K * x + C` with the explicit
`K = blockOddSteps L`, `M = blockDivisions L = blockCost L`,
`C = blockAffineConst L`.  No hypothesis on the `sᵢ` is needed: the
affine identity holds for every realized list. -/
theorem blocksAtLeast_affine (L : List (Nat × Nat)) :
    ∀ r x : Nat, BlocksAtLeast L r x
      → 2 ^ blockDivisions L * blockLanding L x
          = 3 ^ blockOddSteps L * x + blockAffineConst L := by
  induction L with
  | nil =>
    intro r x _h
    rfl
  | cons p rest ih =>
    obtain ⟨t, s⟩ := p
    intro r x h
    have hhead := blockAtLeast_affine h.1
    have htail := ih r _ h.2
    show 2 ^ ((t + s + 1) + blockDivisions rest)
          * blockLanding rest (accel^[t + 1] x)
        = 3 ^ ((t + 1) + blockOddSteps rest) * x
          + (3 ^ blockOddSteps rest * (3 ^ (t + 1) - 2 ^ (t + 1))
            + 2 ^ (t + s + 1) * blockAffineConst rest)
    calc 2 ^ ((t + s + 1) + blockDivisions rest)
            * blockLanding rest (accel^[t + 1] x)
        = 2 ^ (t + s + 1)
            * (2 ^ blockDivisions rest
              * blockLanding rest (accel^[t + 1] x)) := by
          rw [Nat.pow_add]; ring
      _ = 2 ^ (t + s + 1)
            * (3 ^ blockOddSteps rest * accel^[t + 1] x
              + blockAffineConst rest) := by rw [htail]
      _ = 3 ^ blockOddSteps rest
            * (2 ^ (t + s + 1) * accel^[t + 1] x)
          + 2 ^ (t + s + 1) * blockAffineConst rest := by ring
      _ = 3 ^ blockOddSteps rest
            * (3 ^ (t + 1) * x + (3 ^ (t + 1) - 2 ^ (t + 1)))
          + 2 ^ (t + s + 1) * blockAffineConst rest := by rw [hhead]
      _ = 3 ^ ((t + 1) + blockOddSteps rest) * x
          + (3 ^ blockOddSteps rest * (3 ^ (t + 1) - 2 ^ (t + 1))
            + 2 ^ (t + s + 1) * blockAffineConst rest) := by
          rw [Nat.pow_add]; ring

/-- **Affine closed form, exact form.**  Same identity for starts
realizing `L` with final next run length exactly `r`. -/
theorem blocksExact_affine {L : List (Nat × Nat)} {r x : Nat}
    (h : BlocksExact L r x) :
    2 ^ blockDivisions L * blockLanding L x
      = 3 ^ blockOddSteps L * x + blockAffineConst L :=
  blocksAtLeast_affine L r x (blocksExact_blocksAtLeast L r x h)

/-! ## Division and rational forms of the affine identity -/

/-- The affine identity solved for the landing value, in `Nat`
division: `y = (3 ^ K * x + C) / 2 ^ M` (exact division). -/
theorem affine_eq_div {K M C x y : Nat}
    (h : 2 ^ M * y = 3 ^ K * x + C) :
    y = (3 ^ K * x + C) / 2 ^ M := by
  rw [← h, Nat.mul_div_cancel_left y (Nat.pow_pos (by omega))]

/-- The affine identity solved for the landing value over `ℚ`:
`(y : ℚ) = (3 ^ K * x + C) / 2 ^ M`. -/
theorem affine_eq_rat {K M C x y : Nat}
    (h : 2 ^ M * y = 3 ^ K * x + C) :
    (y : ℚ) = ((3 : ℚ) ^ K * x + C) / (2 : ℚ) ^ M := by
  have hq : (2 : ℚ) ^ M * y = (3 : ℚ) ^ K * x + C := by
    exact_mod_cast h
  rw [eq_div_iff (pow_ne_zero M (by norm_num : (2 : ℚ) ≠ 0)),
    mul_comm]
  exact hq

/-- Landing value of a realized block list, `Nat` division form. -/
theorem blocksAtLeast_landing_eq_div {L : List (Nat × Nat)} {r x : Nat}
    (h : BlocksAtLeast L r x) :
    blockLanding L x
      = (3 ^ blockOddSteps L * x + blockAffineConst L)
          / 2 ^ blockDivisions L :=
  affine_eq_div (blocksAtLeast_affine L r x h)

/-- Landing value of a realized block list, rational form. -/
theorem blocksAtLeast_landing_eq_rat {L : List (Nat × Nat)} {r x : Nat}
    (h : BlocksAtLeast L r x) :
    (blockLanding L x : ℚ)
      = ((3 : ℚ) ^ blockOddSteps L * x + blockAffineConst L)
          / (2 : ℚ) ^ blockDivisions L :=
  affine_eq_rat (blocksAtLeast_affine L r x h)

/-! ## Descent criterion for an abstract affine step

For `2 ^ M * y = 3 ^ K * x + C`: if `3 ^ K < 2 ^ M` the comparison
of `y` with `x` is exactly the comparison of `C` with
`(2 ^ M - 3 ^ K) * x`; if `2 ^ M ≤ 3 ^ K` and `C > 0` then `x < y`
always. -/

/-- Descent, abstract form: if `3 ^ K < 2 ^ M` and
`2 ^ M * y = 3 ^ K * x + C`, then `y < x ↔ C < (2 ^ M - 3 ^ K) * x`. -/
theorem affine_lt_iff_of_pow_lt {K M C x y : Nat}
    (hpow : 3 ^ K < 2 ^ M) (h : 2 ^ M * y = 3 ^ K * x + C) :
    y < x ↔ C < (2 ^ M - 3 ^ K) * x := by
  have hpos : 0 < 2 ^ M := Nat.pow_pos (by omega)
  have hdist : (2 ^ M - 3 ^ K) * x = 2 ^ M * x - 3 ^ K * x := by
    rw [Nat.sub_mul]
  have hle : 3 ^ K * x ≤ 2 ^ M * x :=
    Nat.mul_le_mul_right x (le_of_lt hpow)
  constructor
  · intro hyx
    have hmul : 2 ^ M * y < 2 ^ M * x :=
      (Nat.mul_lt_mul_left hpos).mpr hyx
    omega
  · intro hC
    have hmul : 2 ^ M * y < 2 ^ M * x := by omega
    exact (Nat.mul_lt_mul_left hpos).mp hmul

/-- Equality, abstract form: if `3 ^ K < 2 ^ M` and
`2 ^ M * y = 3 ^ K * x + C`, then `y = x ↔ C = (2 ^ M - 3 ^ K) * x`. -/
theorem affine_eq_iff_of_pow_lt {K M C x y : Nat}
    (hpow : 3 ^ K < 2 ^ M) (h : 2 ^ M * y = 3 ^ K * x + C) :
    y = x ↔ C = (2 ^ M - 3 ^ K) * x := by
  have hpos : 0 < 2 ^ M := Nat.pow_pos (by omega)
  have hdist : (2 ^ M - 3 ^ K) * x = 2 ^ M * x - 3 ^ K * x := by
    rw [Nat.sub_mul]
  have hle : 3 ^ K * x ≤ 2 ^ M * x :=
    Nat.mul_le_mul_right x (le_of_lt hpow)
  constructor
  · intro hyx
    have hmul : 2 ^ M * y = 2 ^ M * x := by rw [hyx]
    omega
  · intro hC
    have hmul : 2 ^ M * y = 2 ^ M * x := by omega
    exact Nat.mul_left_cancel hpos hmul

/-- Ascent, abstract form: if `3 ^ K < 2 ^ M` and
`2 ^ M * y = 3 ^ K * x + C`, then `x < y ↔ (2 ^ M - 3 ^ K) * x < C`. -/
theorem affine_gt_iff_of_pow_lt {K M C x y : Nat}
    (hpow : 3 ^ K < 2 ^ M) (h : 2 ^ M * y = 3 ^ K * x + C) :
    x < y ↔ (2 ^ M - 3 ^ K) * x < C := by
  have hpos : 0 < 2 ^ M := Nat.pow_pos (by omega)
  have hdist : (2 ^ M - 3 ^ K) * x = 2 ^ M * x - 3 ^ K * x := by
    rw [Nat.sub_mul]
  have hle : 3 ^ K * x ≤ 2 ^ M * x :=
    Nat.mul_le_mul_right x (le_of_lt hpow)
  constructor
  · intro hxy
    have hmul : 2 ^ M * x < 2 ^ M * y :=
      (Nat.mul_lt_mul_left hpos).mpr hxy
    omega
  · intro hC
    have hmul : 2 ^ M * x < 2 ^ M * y := by omega
    exact (Nat.mul_lt_mul_left hpos).mp hmul

/-- No descent (indeed strict ascent) when divisions do not beat odd
steps: if `2 ^ M ≤ 3 ^ K`, `C > 0` and `2 ^ M * y = 3 ^ K * x + C`,
then `x < y`.  In particular `y < x` and `y = x` are impossible. -/
theorem affine_gt_of_pow_le_of_const_pos {K M C x y : Nat}
    (hpow : 2 ^ M ≤ 3 ^ K) (hC : 0 < C)
    (h : 2 ^ M * y = 3 ^ K * x + C) :
    x < y := by
  by_contra hnot
  have hyx : y ≤ x := by omega
  have h1 : 2 ^ M * y ≤ 2 ^ M * x := Nat.mul_le_mul_left _ hyx
  have h2 : 2 ^ M * x ≤ 3 ^ K * x := Nat.mul_le_mul_right x hpow
  omega

/-- Descent threshold over `ℚ`, abstract form: if `3 ^ K < 2 ^ M`
and `2 ^ M * y = 3 ^ K * x + C`, then
`y < x ↔ (C : ℚ) / (2 ^ M - 3 ^ K) < x`. -/
theorem affine_lt_iff_rat_threshold {K M C x y : Nat}
    (hpow : 3 ^ K < 2 ^ M) (h : 2 ^ M * y = 3 ^ K * x + C) :
    y < x ↔ (C : ℚ) / ((2 : ℚ) ^ M - (3 : ℚ) ^ K) < x := by
  have hpowq : (3 : ℚ) ^ K < (2 : ℚ) ^ M := by exact_mod_cast hpow
  have hden : 0 < (2 : ℚ) ^ M - (3 : ℚ) ^ K := sub_pos.mpr hpowq
  have hcast : (((2 ^ M - 3 ^ K : Nat) : ℚ))
      = (2 : ℚ) ^ M - (3 : ℚ) ^ K := by
    rw [Nat.cast_sub (le_of_lt hpow)]
    push_cast
    ring
  rw [affine_lt_iff_of_pow_lt hpow h, div_lt_iff₀ hden]
  constructor
  · intro hC
    have hCq : (C : ℚ) < ((2 ^ M - 3 ^ K) * x : Nat) := by
      exact_mod_cast hC
    push_cast at hCq
    rw [hcast, mul_comm] at hCq
    exact hCq
  · intro hCq
    have hCq' : (C : ℚ) < ((2 ^ M - 3 ^ K) * x : Nat) := by
      push_cast
      rw [hcast, mul_comm]
      exact hCq
    exact_mod_cast hCq'

/-! ## Descent criterion for a block list -/

/-- **Descent criterion, at-least form.**  If
`3 ^ blockOddSteps L < 2 ^ blockDivisions L`, a realizing start `x`
descends over the list `L` iff
`blockAffineConst L < (2 ^ M - 3 ^ K) * x`. -/
theorem blocksAtLeast_landing_lt_iff {L : List (Nat × Nat)} {r x : Nat}
    (hpow : 3 ^ blockOddSteps L < 2 ^ blockDivisions L)
    (h : BlocksAtLeast L r x) :
    blockLanding L x < x
      ↔ blockAffineConst L
          < (2 ^ blockDivisions L - 3 ^ blockOddSteps L) * x :=
  affine_lt_iff_of_pow_lt hpow (blocksAtLeast_affine L r x h)

/-- Equality criterion, at-least form. -/
theorem blocksAtLeast_landing_eq_iff {L : List (Nat × Nat)} {r x : Nat}
    (hpow : 3 ^ blockOddSteps L < 2 ^ blockDivisions L)
    (h : BlocksAtLeast L r x) :
    blockLanding L x = x
      ↔ blockAffineConst L
          = (2 ^ blockDivisions L - 3 ^ blockOddSteps L) * x :=
  affine_eq_iff_of_pow_lt hpow (blocksAtLeast_affine L r x h)

/-- Ascent criterion, at-least form. -/
theorem blocksAtLeast_landing_gt_iff {L : List (Nat × Nat)} {r x : Nat}
    (hpow : 3 ^ blockOddSteps L < 2 ^ blockDivisions L)
    (h : BlocksAtLeast L r x) :
    x < blockLanding L x
      ↔ (2 ^ blockDivisions L - 3 ^ blockOddSteps L) * x
          < blockAffineConst L :=
  affine_gt_iff_of_pow_lt hpow (blocksAtLeast_affine L r x h)

/-- **Descent criterion, exact form.** -/
theorem blocksExact_landing_lt_iff {L : List (Nat × Nat)} {r x : Nat}
    (hpow : 3 ^ blockOddSteps L < 2 ^ blockDivisions L)
    (h : BlocksExact L r x) :
    blockLanding L x < x
      ↔ blockAffineConst L
          < (2 ^ blockDivisions L - 3 ^ blockOddSteps L) * x :=
  affine_lt_iff_of_pow_lt hpow (blocksExact_affine h)

/-- **Descent threshold over `ℚ`.**  If
`3 ^ blockOddSteps L < 2 ^ blockDivisions L`, a realizing start `x`
descends over `L` iff `x` exceeds the explicit rational threshold
`C / (2 ^ M - 3 ^ K)`. -/
theorem blocksAtLeast_landing_lt_iff_rat {L : List (Nat × Nat)}
    {r x : Nat}
    (hpow : 3 ^ blockOddSteps L < 2 ^ blockDivisions L)
    (h : BlocksAtLeast L r x) :
    blockLanding L x < x
      ↔ (blockAffineConst L : ℚ)
          / ((2 : ℚ) ^ blockDivisions L
            - (3 : ℚ) ^ blockOddSteps L) < x :=
  affine_lt_iff_rat_threshold hpow (blocksAtLeast_affine L r x h)

/-- **No descent when `2 ^ M ≤ 3 ^ K`.**  For a nonempty block list
with `2 ^ blockDivisions L ≤ 3 ^ blockOddSteps L`, every realizing
start strictly ascends over `L`; descent and equality are
impossible. -/
theorem blocksAtLeast_landing_gt_of_pow_le {L : List (Nat × Nat)}
    {r x : Nat} (hL : L ≠ [])
    (hpow : 2 ^ blockDivisions L ≤ 3 ^ blockOddSteps L)
    (h : BlocksAtLeast L r x) :
    x < blockLanding L x :=
  affine_gt_of_pow_le_of_const_pos hpow
    (blockAffineConst_pos_of_ne_nil hL) (blocksAtLeast_affine L r x h)

/-- Exact form of no-descent when `2 ^ M ≤ 3 ^ K`. -/
theorem blocksExact_landing_gt_of_pow_le {L : List (Nat × Nat)}
    {r x : Nat} (hL : L ≠ [])
    (hpow : 2 ^ blockDivisions L ≤ 3 ^ blockOddSteps L)
    (h : BlocksExact L r x) :
    x < blockLanding L x :=
  affine_gt_of_pow_le_of_const_pos hpow
    (blockAffineConst_pos_of_ne_nil hL) (blocksExact_affine h)

/-- Sufficient descent: if `3 ^ K < 2 ^ M` and the realizing start
exceeds the affine constant `C`, it descends over `L` (the threshold
`C / (2 ^ M - 3 ^ K)` is at most `C`). -/
theorem blocksAtLeast_landing_lt_of_const_lt {L : List (Nat × Nat)}
    {r x : Nat}
    (hpow : 3 ^ blockOddSteps L < 2 ^ blockDivisions L)
    (h : BlocksAtLeast L r x) (hx : blockAffineConst L < x) :
    blockLanding L x < x := by
  rw [blocksAtLeast_landing_lt_iff hpow h]
  have hdiff : 0 < 2 ^ blockDivisions L - 3 ^ blockOddSteps L := by
    omega
  have hle : x ≤ (2 ^ blockDivisions L - 3 ^ blockOddSteps L) * x :=
    Nat.le_mul_of_pos_left x hdiff
  omega

/-- On the realizing residue class of `BlockList.lean`, descent
actually occurs when `3 ^ K < 2 ^ M`: some start realizing `L`
(with all `sᵢ ≥ 1`, final next run at least `r`) descends over `L`.
The witness is a large member `c + 2 ^ E * (C + 1)` of the class. -/
theorem exists_blocksAtLeast_landing_lt_of_pow_lt
    {L : List (Nat × Nat)} {r : Nat}
    (hs : ∀ p ∈ L, 1 ≤ p.2)
    (hpow : 3 ^ blockOddSteps L < 2 ^ blockDivisions L) :
    ∃ x : Nat, BlocksAtLeast L r x ∧ blockLanding L x < x := by
  obtain ⟨c, hc, _hcodd, hclass⟩ := blocksAtLeast_residue_class L r hs
  refine ⟨c + 2 ^ (blockCost L + r + 1) * (blockAffineConst L + 1),
    ?_, ?_⟩
  · rw [hclass, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · apply blocksAtLeast_landing_lt_of_const_lt hpow
    · rw [hclass, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    · have hle : blockAffineConst L + 1
          ≤ 2 ^ (blockCost L + r + 1) * (blockAffineConst L + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      omega

/-! ## Concrete examples -/

/-- The three-block list of `blocksExact_three_concrete` has
`K = 7` odd steps, `M = 14` divisions and affine constant
`C = 2707` (threshold `2707 / (2 ^ 14 - 3 ^ 7) = 2707 / 14197 < 1`,
so every positive realizing start descends). -/
theorem blocks_three_affine_data :
    blockOddSteps [(2, 1), (2, 1), (0, 5)] = 7
      ∧ blockDivisions [(2, 1), (2, 1), (0, 5)] = 14
      ∧ blockAffineConst [(2, 1), (2, 1), (0, 5)] = 2707 := by
  decide

/-- Every exact realization of `[(2, 1), (2, 1), (0, 5)]` with final
next run exactly `4` satisfies
`2 ^ 14 * landing = 3 ^ 7 * x + 2707` and descends. -/
theorem blocksExact_three_affine {x : Nat}
    (h : BlocksExact [(2, 1), (2, 1), (0, 5)] 4 x) :
    2 ^ 14 * blockLanding [(2, 1), (2, 1), (0, 5)] x
        = 3 ^ 7 * x + 2707
      ∧ blockLanding [(2, 1), (2, 1), (0, 5)] x < x := by
  obtain ⟨hK, hM, hC⟩ := blocks_three_affine_data
  have hEq := blocksExact_affine h
  rw [hK, hM, hC] at hEq
  refine ⟨hEq, ?_⟩
  have hxpos : 0 < x := h.1.2.1
  have hlt := (blocksExact_landing_lt_iff
    (L := [(2, 1), (2, 1), (0, 5)]) (r := 4) (x := x)
    (by rw [hK, hM]; decide) h).mpr (by
      rw [hK, hM, hC]
      have h1 : (2 ^ 14 - 3 ^ 7) * 1 ≤ (2 ^ 14 - 3 ^ 7) * x :=
        Nat.mul_le_mul_left _ hxpos
      norm_num at h1
      omega)
  exact hlt

/-- The representative `231` of the exact three-block class lands at
`31`: `(3 ^ 7 * 231 + 2707) / 2 ^ 14 = 507904 / 16384 = 31 < 231`. -/
theorem blocksExact_three_landing_231 :
    blockLanding [(2, 1), (2, 1), (0, 5)] 231 = 31
      ∧ blockLanding [(2, 1), (2, 1), (0, 5)] 231 < 231 := by
  have h231 : BlocksExact [(2, 1), (2, 1), (0, 5)] 4 231 :=
    (blocksExact_three_concrete 231).mpr (by decide)
  obtain ⟨hEq, hlt⟩ := blocksExact_three_affine h231
  norm_num at hEq
  exact ⟨by omega, hlt⟩

/-- Ascent example: one block `(2, 1)` has `K = 3`, `M = 4` and
`2 ^ 4 ≤ 3 ^ 3`, so every realization (any next-run condition `r`)
strictly ascends: `x < accel ^ [3] x`. -/
theorem block_two_one_ascent {r x : Nat}
    (h : BlockAtLeast 2 1 r x) : x < accel^[3] x := by
  have hlist : BlocksAtLeast [(2, 1)] r x :=
    blocksAtLeast_singleton_iff.mpr h
  have hgt := blocksAtLeast_landing_gt_of_pow_le
    (L := [(2, 1)]) (r := r) (x := x) (by decide) (by decide) hlist
  have hland : blockLanding [(2, 1)] x = accel^[3] x := by
    rw [blockLanding_eq_accel_iterate]
    norm_num [blockOddSteps]
  rw [hland] at hgt
  exact hgt

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear.
#print axioms CollatzFormal.blockOddSteps
#print axioms CollatzFormal.blockDivisions
#print axioms CollatzFormal.blockSecondSum
#print axioms CollatzFormal.blockAffineConst
#print axioms CollatzFormal.blockLanding
#print axioms CollatzFormal.blockDivisions_eq_blockCost
#print axioms CollatzFormal.blockDivisions_eq_oddSteps_add
#print axioms CollatzFormal.blockLanding_eq_accel_iterate
#print axioms CollatzFormal.pow_two_lt_pow_three
#print axioms CollatzFormal.blockAffineConst_pos_of_ne_nil
#print axioms CollatzFormal.blockAffineConst_eq_zero_iff
#print axioms CollatzFormal.blockAtLeast_affine
#print axioms CollatzFormal.blocksExact_blocksAtLeast
#print axioms CollatzFormal.blocksAtLeast_affine
#print axioms CollatzFormal.blocksExact_affine
#print axioms CollatzFormal.affine_eq_div
#print axioms CollatzFormal.affine_eq_rat
#print axioms CollatzFormal.blocksAtLeast_landing_eq_div
#print axioms CollatzFormal.blocksAtLeast_landing_eq_rat
#print axioms CollatzFormal.affine_lt_iff_of_pow_lt
#print axioms CollatzFormal.affine_eq_iff_of_pow_lt
#print axioms CollatzFormal.affine_gt_iff_of_pow_lt
#print axioms CollatzFormal.affine_gt_of_pow_le_of_const_pos
#print axioms CollatzFormal.affine_lt_iff_rat_threshold
#print axioms CollatzFormal.blocksAtLeast_landing_lt_iff
#print axioms CollatzFormal.blocksAtLeast_landing_eq_iff
#print axioms CollatzFormal.blocksAtLeast_landing_gt_iff
#print axioms CollatzFormal.blocksExact_landing_lt_iff
#print axioms CollatzFormal.blocksAtLeast_landing_lt_iff_rat
#print axioms CollatzFormal.blocksAtLeast_landing_gt_of_pow_le
#print axioms CollatzFormal.blocksExact_landing_gt_of_pow_le
#print axioms CollatzFormal.blocksAtLeast_landing_lt_of_const_lt
#print axioms CollatzFormal.exists_blocksAtLeast_landing_lt_of_pow_lt
#print axioms CollatzFormal.blocks_three_affine_data
#print axioms CollatzFormal.blocksExact_three_affine
#print axioms CollatzFormal.blocksExact_three_landing_231
#print axioms CollatzFormal.block_two_one_ascent
