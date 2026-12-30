/-
Track C, 29 December 2026 (midday session): an arbitrary finite list
of consecutive block transitions as a single residue class,
generalizing `BlockIterate.lean` (two blocks) by induction, and
reusing its generic pullback core `twoBlocksGen_residue_class`.

A list `L = [(t₁, s₁), …, (tₙ, sₙ)]` of block parameters (each
`sᵢ ≥ 1`) together with a final next-run length `r` describes `n`
consecutive blocks: block `i` has maximal run length `tᵢ`, ending
exponent `sᵢ + 1`, and lands at a value whose maximal run length is
`tᵢ₊₁` (resp. at least / exactly `r` after the last block).  This is
`BlocksAtLeast L r x` (resp. `BlocksExact L r x`), defined by
recursion on `L`: the head block is `BlockAtLeast t s t' x` where
`t'` is the next block's run length (or `r` if there is no next
block), and the tail must hold at the landing value
`accel^[t + 1] x`.  The empty list is just a run of length at least
(resp. exactly) `r` at `x` itself, which makes the induction uniform
and the exponent formula exact at `n = 0` as well.

Main results: with `blockCost L = Σᵢ (tᵢ + sᵢ + 1)`,
`blocksAtLeast_residue_class` — one odd class modulo
`2 ^ (blockCost L + r + 1)`; `blocksExact_residue_class` — one odd
class modulo `2 ^ (blockCost L + r + 2)`.  For `n = 1` these are
`t + s + r + 2` / `t + s + r + 3` (`JointClass.lean`); for `n = 2`,
`t₁ + s₁ + t₂ + s₂ + r + 3` / `+ 4` (`BlockIterate.lean`, recovered
here as `blocksAtLeast_two_iff` / `blocksExact_two_iff`).  Each block
costs exactly `tᵢ + sᵢ + 1` bits, no more.  Uniqueness and
realizability of every member are both part of the iff; existence
and uniqueness are also stated separately.  Finite counts in
`range (2 ^ N)` and exact finite proportions follow from
`BlockCount.lean`.

Proof: induction on `L`.  The empty list is the run class
`x ≡ -1 (mod 2 ^ (r + 1))` (resp. the exact-run lift modulo
`2 ^ (r + 2)`); a singleton is `JointClass.lean`; the step peels
the first block and pulls the tail's residue class back through it
via the abstract lemma `blocks_cons_residue_class`, which packages
the tail predicate `P` (single class modulo `2 ^ E`, `E ≥ t₂ + 2`,
every member having odd cofactor form with run length `t₂`) into
the affine divisibility shape `TwoBlocksGen` expects: choosing
`d = (2 ^ M - 1) * (3 ^ (t₂ + 1) * u₀)` for a representative
cofactor `u₀` (with `M = E - (t₂ + 1)`) makes
`2 ^ M ∣ 3 ^ (t₂ + 1) * u + d` hold exactly for `u ≡ u₀ (mod 2 ^ M)`,
by `u_unique_mod_of_dvd` / `dvd_add_of_mod_eq`.  The first block
then adds exactly `t + s + 1` to the exponent.

The class representative `c` is existential, as before; no closed
form is claimed, and density as a limit is not formalized (only the
exact finite counts/proportions).  Imports: only
`CollatzLean.BlockIterate` (specific Mathlib modules transitively,
never all of Mathlib).  Infrastructure about finite prescribed
block itineraries; not a proof of Collatz.
-/

import CollatzLean.BlockIterate

namespace CollatzFormal

/-! ## Lists of consecutive blocks -/

/-- The next-run parameter forced on a block by what follows it: the
head run length of the remaining list, or the final `r` if no block
remains. -/
def nextRunParam : List (Nat × Nat) → Nat → Nat
  | [], r => r
  | (t, _) :: _, _ => t

/-- Total bit cost of a list of blocks: `Σᵢ (tᵢ + sᵢ + 1)`. -/
def blockCost : List (Nat × Nat) → Nat
  | [] => 0
  | (t, s) :: rest => (t + s + 1) + blockCost rest

/-- A finite list of consecutive blocks with final next run length at
least `r`: the head block `(t, s)` must land at a value realizing
the tail list.  The empty list is a run of length at least `r`. -/
def BlocksAtLeast : List (Nat × Nat) → Nat → Nat → Prop
  | [], r, x =>
      x % 2 = 1 ∧ 0 < x ∧ ∀ i < r, accelExp (accel^[i] x) = 1
  | (t, s) :: rest, r, x =>
      BlockAtLeast t s (nextRunParam rest r) x
        ∧ BlocksAtLeast rest r (accel^[t + 1] x)

/-- A finite list of consecutive blocks with final next run length
exactly `r`.  The empty list is a run of length exactly `r`. -/
def BlocksExact : List (Nat × Nat) → Nat → Nat → Prop
  | [], r, x =>
      x % 2 = 1 ∧ 0 < x ∧ (∀ i < r, accelExp (accel^[i] x) = 1)
        ∧ ¬ ∀ i < r + 1, accelExp (accel^[i] x) = 1
  | (t, s) :: rest, r, x =>
      BlockAtLeast t s (nextRunParam rest r) x
        ∧ BlocksExact rest r (accel^[t + 1] x)

/-- Unfolding equation for `BlocksAtLeast` on a cons list. -/
theorem blocksAtLeast_cons {t s r x : Nat} {rest : List (Nat × Nat)} :
    BlocksAtLeast ((t, s) :: rest) r x
      ↔ BlockAtLeast t s (nextRunParam rest r) x
        ∧ BlocksAtLeast rest r (accel^[t + 1] x) :=
  Iff.rfl

/-- Unfolding equation for `BlocksExact` on a cons list. -/
theorem blocksExact_cons {t s r x : Nat} {rest : List (Nat × Nat)} :
    BlocksExact ((t, s) :: rest) r x
      ↔ BlockAtLeast t s (nextRunParam rest r) x
        ∧ BlocksExact rest r (accel^[t + 1] x) :=
  Iff.rfl

/-- `blockCost` on a cons list. -/
theorem blockCost_cons {t s : Nat} {rest : List (Nat × Nat)} :
    blockCost ((t, s) :: rest) = (t + s + 1) + blockCost rest :=
  rfl

/-! ## Singleton lists are the one-block predicates -/

/-- One at-least block as a list is `BlockAtLeast`. -/
theorem blocksAtLeast_singleton_iff {t s r x : Nat} :
    BlocksAtLeast [(t, s)] r x ↔ BlockAtLeast t s r x := by
  constructor
  · intro h
    exact h.1
  · intro h
    obtain ⟨hxodd, hxpos, _hcof, _ha, hnext⟩ := h
    have h' : BlockAtLeast t s r x := ⟨hxodd, hxpos, _hcof, _ha, hnext⟩
    have hy := accel_iterate_odd_pos hxodd hxpos (t + 1)
    exact ⟨h', hy.1, hy.2, hnext⟩

/-- One exact block as a list is `BlockExact`. -/
theorem blocksExact_singleton_iff {t s r x : Nat} :
    BlocksExact [(t, s)] r x ↔ BlockExact t s r x := by
  constructor
  · rintro ⟨h1, _hyodd, _hypos, _hnext, hnot⟩
    exact ⟨h1, hnot⟩
  · rintro ⟨h1, hnot⟩
    obtain ⟨hxodd, hxpos, _hcof, _ha, hnext⟩ := h1
    have h1' : BlockAtLeast t s r x := ⟨hxodd, hxpos, _hcof, _ha, hnext⟩
    have hy := accel_iterate_odd_pos hxodd hxpos (t + 1)
    exact ⟨h1', hy.1, hy.2, hnext, hnot⟩

/-- Two at-least blocks as a list are `TwoBlocksAtLeast` of
`BlockIterate.lean`. -/
theorem blocksAtLeast_two_iff {t₁ s₁ t₂ s₂ r x : Nat} :
    BlocksAtLeast [(t₁, s₁), (t₂, s₂)] r x
      ↔ TwoBlocksAtLeast t₁ s₁ t₂ s₂ r x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, blocksAtLeast_singleton_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, blocksAtLeast_singleton_iff.mpr h2⟩

/-- Two exact blocks as a list are `TwoBlocksExact` of
`BlockIterate.lean`. -/
theorem blocksExact_two_iff {t₁ s₁ t₂ s₂ r x : Nat} :
    BlocksExact [(t₁, s₁), (t₂, s₂)] r x
      ↔ TwoBlocksExact t₁ s₁ t₂ s₂ r x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, blocksExact_singleton_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, blocksExact_singleton_iff.mpr h2⟩

/-! ## The empty list: a bare run is one residue class -/

/-- A residue modulo `2 ^ (E + 1)` is one of the two lifts of the
residue modulo `2 ^ E`. -/
theorem mod_pow_two_succ_cases (E x : Nat) :
    x % 2 ^ (E + 1) = x % 2 ^ E
      ∨ x % 2 ^ (E + 1) = x % 2 ^ E + 2 ^ E := by
  have ha : 0 < 2 ^ E := Nat.pow_pos (by omega)
  have hdiv := Nat.div_add_mod x (2 ^ E)
  have hmodlt : x % 2 ^ E < 2 ^ E := Nat.mod_lt _ ha
  have hq := Nat.div_add_mod (x / 2 ^ E) 2
  have hq0 : (x / 2 ^ E) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hexp : 2 ^ E * (2 * ((x / 2 ^ E) / 2) + (x / 2 ^ E) % 2)
      = (2 * 2 ^ E) * ((x / 2 ^ E) / 2)
        + 2 ^ E * ((x / 2 ^ E) % 2) := by ring
  have hxeq : x = (x % 2 ^ E + 2 ^ E * ((x / 2 ^ E) % 2))
      + (2 * 2 ^ E) * ((x / 2 ^ E) / 2) := by
    have hmul := congrArg (fun n => 2 ^ E * n) hq
    omega
  have hpow : 2 ^ (E + 1) = 2 * 2 ^ E := by
    rw [Nat.pow_succ]; ring
  have hmod_eq : x % 2 ^ (E + 1)
      = (x % 2 ^ E + 2 ^ E * ((x / 2 ^ E) % 2)) % (2 * 2 ^ E) := by
    conv_lhs => rw [hxeq, hpow, Nat.add_mul_mod_self_left]
  rw [hmod_eq]
  have hcases : (x / 2 ^ E) % 2 = 0 ∨ (x / 2 ^ E) % 2 = 1 := by omega
  rcases hcases with h | h
  · left
    rw [h, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · right
    rw [h, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]

/-- **Empty list, at-least form.**  A run of length at least `r` is
the single odd class `2 ^ (r + 1) - 1` modulo `2 ^ (r + 1)`. -/
theorem blocksAtLeast_nil_iff (r : Nat) :
    ∀ x : Nat, BlocksAtLeast [] r x
      ↔ x % 2 ^ (r + 1) = 2 ^ (r + 1) - 1 := by
  have h2 : 2 ≤ 2 ^ (r + 1) := two_le_pow_two_of_one_le (by omega)
  have hcodd : (2 ^ (r + 1) - 1) % 2 = 1 := by
    have he := even_pow_two_of_one_le (show 1 ≤ r + 1 by omega)
    omega
  intro x
  constructor
  · rintro ⟨hxodd, hxpos, hrun⟩
    obtain ⟨k, hk⟩ :=
      (accel_run_iff_dvd r x hxodd hxpos).mp hrun
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0, Nat.mul_zero] at hk; omega
      · exact hkpos
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hxeq : x = (2 ^ (r + 1) - 1) + 2 ^ (r + 1) * k' := by
      have hexp : 2 ^ (r + 1) * (k' + 1)
          = 2 ^ (r + 1) * k' + 2 ^ (r + 1) := by ring
      omega
    rw [hxeq, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : 2 ^ (r + 1) - 1 < 2 ^ (r + 1))]
  · intro hxmod
    have hxodd : x % 2 = 1 := by
      have h := mod_two_of_mod_pow_two (x := x)
        (show 1 ≤ r + 1 by omega)
      rw [hxmod] at h
      omega
    have hxpos : 0 < x := by
      rcases Nat.eq_zero_or_pos x with hx0 | hxpos
      · rw [hx0] at hxmod
        simp at hxmod
        omega
      · exact hxpos
    refine ⟨hxodd, hxpos, (accel_run_iff_dvd r x hxodd hxpos).mpr ?_⟩
    have hdiv := Nat.div_add_mod x (2 ^ (r + 1))
    refine ⟨x / 2 ^ (r + 1) + 1, ?_⟩
    have hexp : 2 ^ (r + 1) * (x / 2 ^ (r + 1) + 1)
        = 2 ^ (r + 1) * (x / 2 ^ (r + 1)) + 2 ^ (r + 1) := by ring
    omega

/-- **Empty list, exact form.**  A run of length exactly `r` is the
single odd class `2 ^ (r + 1) - 1` modulo `2 ^ (r + 2)`: the other
lift `2 ^ (r + 2) - 1` is a run of length at least `r + 1`. -/
theorem blocksExact_nil_iff (r : Nat) :
    ∀ x : Nat, BlocksExact [] r x
      ↔ x % 2 ^ (r + 2) = 2 ^ (r + 1) - 1 := by
  have h2 : 2 ≤ 2 ^ (r + 1) := two_le_pow_two_of_one_le (by omega)
  have hpow : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
    rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ]; ring
  intro x
  constructor
  · rintro ⟨hxodd, hxpos, hrun, hnot⟩
    have hmod : x % 2 ^ (r + 1) = 2 ^ (r + 1) - 1 :=
      (blocksAtLeast_nil_iff r x).mp ⟨hxodd, hxpos, hrun⟩
    have hcases := mod_pow_two_succ_cases (r + 1) x
    rw [show r + 1 + 1 = r + 2 by omega] at hcases
    rcases hcases with h | h
    · rw [h, hmod]
    · exfalso
      apply hnot
      have hmem : BlocksAtLeast [] (r + 1) x := by
        rw [blocksAtLeast_nil_iff (r + 1) x]
        rw [show r + 1 + 1 = r + 2 by omega, h, hmod]
        omega
      exact hmem.2.2
  · intro hxmod
    have hmod : x % 2 ^ (r + 1) = 2 ^ (r + 1) - 1 := by
      have h := Nat.mod_mod_of_dvd x
        (show 2 ^ (r + 1) ∣ 2 ^ (r + 2) from
          ⟨2, by rw [hpow]; ring⟩)
      rw [hxmod, Nat.mod_eq_of_lt (by omega)] at h
      exact h.symm
    obtain ⟨hxodd, hxpos, hrun⟩ :=
      (blocksAtLeast_nil_iff r x).mpr hmod
    refine ⟨hxodd, hxpos, hrun, ?_⟩
    intro hrun1
    have hmod2 : x % 2 ^ (r + 2) = 2 ^ (r + 2) - 1 := by
      have h := (blocksAtLeast_nil_iff (r + 1) x).mp
        ⟨hxodd, hxpos, hrun1⟩
      rwa [show r + 1 + 1 = r + 2 by omega] at h
    omega

/-! ## Pulling a tail class back through one block

The induction step, abstracted over the tail predicate `P`: if `P`
is a single odd residue class modulo `2 ^ E` with `E ≥ t₂ + 2`, and
every `y` satisfying `P` has odd-cofactor form `y + 1 = 2 ^ (t₂ + 1)
* u`, then prepending a block `(t, s)` (whose next run length is
forced to be `t₂`) gives a single odd class modulo
`2 ^ (t + s + 1 + E)`: the block adds exactly `t + s + 1` bits.
The bridge to `TwoBlocksGen` is the affine divisibility
`2 ^ M ∣ 3 ^ (t₂ + 1) * u + d` with `M = E - (t₂ + 1)` and
`d = (2 ^ M - 1) * (3 ^ (t₂ + 1) * u₀)` for a representative
cofactor `u₀`, which holds exactly for `u ≡ u₀ (mod 2 ^ M)`. -/

theorem blocks_cons_residue_class {t s t₂ E : Nat} {P : Nat → Prop}
    (hs : 1 ≤ s) (hE : t₂ + 2 ≤ E)
    (hPclass : ∃ c : Nat, c < 2 ^ E ∧ c % 2 = 1
      ∧ ∀ y : Nat, P y ↔ y % 2 ^ E = c)
    (hPhead : ∀ y : Nat, P y
      → ∃ u : Nat, u % 2 = 1 ∧ y + 1 = 2 ^ (t₂ + 1) * u) :
    ∃ c : Nat, c < 2 ^ (t + s + 1 + E) ∧ c % 2 = 1
      ∧ ∀ x : Nat, (BlockAtLeast t s t₂ x ∧ P (accel^[t + 1] x))
          ↔ x % 2 ^ (t + s + 1 + E) = c := by
  obtain ⟨c₀, hc₀lt, _hc₀odd, hclass₀⟩ := hPclass
  have hPc₀ : P c₀ := (hclass₀ c₀).mpr (Nat.mod_eq_of_lt hc₀lt)
  obtain ⟨u₀, hu₀odd, hc₀u⟩ := hPhead c₀ hPc₀
  set M := E - (t₂ + 1) with hMdef
  have hM : 1 ≤ M := by omega
  have hEM : t₂ + 1 + M = E := by omega
  set d := (2 ^ M - 1) * (3 ^ (t₂ + 1) * u₀) with hddef
  have hdvd₀ : 2 ^ M ∣ 3 ^ (t₂ + 1) * u₀ + d := by
    refine ⟨3 ^ (t₂ + 1) * u₀, ?_⟩
    have hle : 3 ^ (t₂ + 1) * u₀
        ≤ 2 ^ M * (3 ^ (t₂ + 1) * u₀) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have hexp : (2 ^ M - 1) * (3 ^ (t₂ + 1) * u₀)
        = 2 ^ M * (3 ^ (t₂ + 1) * u₀) - 3 ^ (t₂ + 1) * u₀ := by
      rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hiff : ∀ x : Nat,
      (BlockAtLeast t s t₂ x ∧ P (accel^[t + 1] x))
        ↔ TwoBlocksGen t s t₂ M d x := by
    intro x
    constructor
    · rintro ⟨h1, hP⟩
      obtain ⟨u₂, hu₂odd, hyu⟩ := hPhead _ hP
      have hymod : accel^[t + 1] x % 2 ^ E = c₀ :=
        (hclass₀ _).mp hP
      have humod : u₂ % 2 ^ M = u₀ % 2 ^ M := by
        have h := u_mod_eq_of_x_mod_eq hyu hc₀u
          (x₁ := accel^[t + 1] x) (x₂ := c₀) (N := M) (by
            rw [hEM, hymod, Nat.mod_eq_of_lt hc₀lt])
        exact h
      exact ⟨h1, u₂, hu₂odd, hyu,
        dvd_add_of_mod_eq hdvd₀ humod.symm⟩
    · rintro ⟨h1, u₂, hu₂odd, hyu, hdvd⟩
      refine ⟨h1, (hclass₀ _).mpr ?_⟩
      have humod : u₂ % 2 ^ M = u₀ % 2 ^ M :=
        u_unique_mod_of_dvd hdvd hdvd₀
      have hxmod := x_mod_eq_of_u_mod_eq hyu hc₀u humod
      rw [hEM, Nat.mod_eq_of_lt hc₀lt] at hxmod
      exact hxmod
  obtain ⟨c, hc, hcodd, hclass⟩ :=
    twoBlocksGen_residue_class hs hM ⟨u₀, hu₀odd, hdvd₀⟩
  have hexp : t + 1 + (s + t₂ + 1 + M) = t + s + 1 + E := by omega
  rw [hexp] at hc hclass
  exact ⟨c, hc, hcodd, fun x => (hiff x).trans (hclass x)⟩

/-! ## Main theorems: a list of blocks is one residue class -/

/-- **List of blocks, at-least form.**  For every finite list `L` of
block parameters `(tᵢ, sᵢ)` with all `sᵢ ≥ 1` and every final
next-run length `r`, there is a single odd residue `c` modulo
`2 ^ (blockCost L + r + 1)`, where `blockCost L = Σᵢ (tᵢ + sᵢ + 1)`,
such that `x` realizes the blocks of `L` in order with final next
run length at least `r` iff `x % 2 ^ (blockCost L + r + 1) = c`.
Uniqueness and realizability of every member are both included. -/
theorem blocksAtLeast_residue_class (L : List (Nat × Nat)) (r : Nat)
    (hs : ∀ p ∈ L, 1 ≤ p.2) :
    ∃ c : Nat, c < 2 ^ (blockCost L + r + 1) ∧ c % 2 = 1
      ∧ ∀ x : Nat, BlocksAtLeast L r x
          ↔ x % 2 ^ (blockCost L + r + 1) = c := by
  induction L with
  | nil =>
    have h2 : 2 ≤ 2 ^ (r + 1) := two_le_pow_two_of_one_le (by omega)
    have hcodd : (2 ^ (r + 1) - 1) % 2 = 1 := by
      have he := even_pow_two_of_one_le (show 1 ≤ r + 1 by omega)
      omega
    have hexp : blockCost ([] : List (Nat × Nat)) + r + 1 = r + 1 := by
      show 0 + r + 1 = r + 1; omega
    refine ⟨2 ^ (r + 1) - 1, by rw [hexp]; omega, hcodd, ?_⟩
    intro x
    rw [hexp]
    exact blocksAtLeast_nil_iff r x
  | cons p rest ih =>
    obtain ⟨t, s⟩ := p
    have hs_head : 1 ≤ s := hs (t, s) (by simp)
    have hs_rest : ∀ q ∈ rest, 1 ≤ q.2 :=
      fun q hq => hs q (List.mem_cons_of_mem _ hq)
    cases rest with
    | nil =>
      obtain ⟨c, hc, hcodd, hclass⟩ :=
        blockAtLeast_residue_class t s r hs_head
      have hexp : blockCost [(t, s)] + r + 1 = t + s + r + 2 := by
        rw [blockCost_cons]
        show (t + s + 1) + 0 + r + 1 = t + s + r + 2; omega
      refine ⟨c, by rw [hexp]; exact hc, hcodd, ?_⟩
      intro x
      rw [hexp]
      exact blocksAtLeast_singleton_iff.trans (hclass x)
    | cons p₂ tail =>
      obtain ⟨t₂, s₂⟩ := p₂
      have hs₂ : 1 ≤ s₂ := hs_rest (t₂, s₂) (by simp)
      have ih' := ih hs_rest
      have hPhead : ∀ y : Nat,
          BlocksAtLeast ((t₂, s₂) :: tail) r y
            → ∃ u : Nat, u % 2 = 1 ∧ y + 1 = 2 ^ (t₂ + 1) * u := by
        intro y hy
        exact hy.1.2.2.1
      have hE : t₂ + 2 ≤ blockCost ((t₂, s₂) :: tail) + r + 1 := by
        rw [blockCost_cons]
        have hnn : 0 ≤ blockCost tail := Nat.zero_le _
        omega
      obtain ⟨c, hc, hcodd, hclass⟩ :=
        blocks_cons_residue_class hs_head hE ih' hPhead
      have hexp : blockCost ((t, s) :: (t₂, s₂) :: tail) + r + 1
          = t + s + 1 + (blockCost ((t₂, s₂) :: tail) + r + 1) := by
        rw [blockCost_cons]; omega
      refine ⟨c, by rw [hexp]; exact hc, hcodd, ?_⟩
      intro x
      rw [hexp]
      exact hclass x

/-- **List of blocks, exact form.**  For every finite list `L` of
block parameters `(tᵢ, sᵢ)` with all `sᵢ ≥ 1` and every final
next-run length `r`, there is a single odd residue `c` modulo
`2 ^ (blockCost L + r + 2)` such that `x` realizes the blocks of
`L` in order with final next run length exactly `r` iff
`x % 2 ^ (blockCost L + r + 2) = c`. -/
theorem blocksExact_residue_class (L : List (Nat × Nat)) (r : Nat)
    (hs : ∀ p ∈ L, 1 ≤ p.2) :
    ∃ c : Nat, c < 2 ^ (blockCost L + r + 2) ∧ c % 2 = 1
      ∧ ∀ x : Nat, BlocksExact L r x
          ↔ x % 2 ^ (blockCost L + r + 2) = c := by
  induction L with
  | nil =>
    have h2 : 2 ≤ 2 ^ (r + 1) := two_le_pow_two_of_one_le (by omega)
    have hpow : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
      rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ]; ring
    have hcodd : (2 ^ (r + 1) - 1) % 2 = 1 := by
      have he := even_pow_two_of_one_le (show 1 ≤ r + 1 by omega)
      omega
    have hexp : blockCost ([] : List (Nat × Nat)) + r + 2 = r + 2 := by
      show 0 + r + 2 = r + 2; omega
    refine ⟨2 ^ (r + 1) - 1, by rw [hexp, hpow]; omega, hcodd, ?_⟩
    intro x
    rw [hexp]
    exact blocksExact_nil_iff r x
  | cons p rest ih =>
    obtain ⟨t, s⟩ := p
    have hs_head : 1 ≤ s := hs (t, s) (by simp)
    have hs_rest : ∀ q ∈ rest, 1 ≤ q.2 :=
      fun q hq => hs q (List.mem_cons_of_mem _ hq)
    cases rest with
    | nil =>
      obtain ⟨c, hc, hcodd, hclass⟩ :=
        blockExact_residue_class t s r hs_head
      have hexp : blockCost [(t, s)] + r + 2 = t + s + r + 3 := by
        rw [blockCost_cons]
        show (t + s + 1) + 0 + r + 2 = t + s + r + 3; omega
      refine ⟨c, by rw [hexp]; exact hc, hcodd, ?_⟩
      intro x
      rw [hexp]
      exact blocksExact_singleton_iff.trans (hclass x)
    | cons p₂ tail =>
      obtain ⟨t₂, s₂⟩ := p₂
      have hs₂ : 1 ≤ s₂ := hs_rest (t₂, s₂) (by simp)
      have ih' := ih hs_rest
      have hPhead : ∀ y : Nat,
          BlocksExact ((t₂, s₂) :: tail) r y
            → ∃ u : Nat, u % 2 = 1 ∧ y + 1 = 2 ^ (t₂ + 1) * u := by
        intro y hy
        exact hy.1.2.2.1
      have hE : t₂ + 2 ≤ blockCost ((t₂, s₂) :: tail) + r + 2 := by
        rw [blockCost_cons]
        have hnn : 0 ≤ blockCost tail := Nat.zero_le _
        omega
      obtain ⟨c, hc, hcodd, hclass⟩ :=
        blocks_cons_residue_class hs_head hE ih' hPhead
      have hexp : blockCost ((t, s) :: (t₂, s₂) :: tail) + r + 2
          = t + s + 1 + (blockCost ((t₂, s₂) :: tail) + r + 2) := by
        rw [blockCost_cons]; omega
      refine ⟨c, by rw [hexp]; exact hc, hcodd, ?_⟩
      intro x
      rw [hexp]
      exact hclass x

/-! ## Existence and uniqueness, stated directly -/

/-- Every list of blocks with all `sᵢ ≥ 1` and every final `r` is
realized (at-least form). -/
theorem exists_blocksAtLeast (L : List (Nat × Nat)) (r : Nat)
    (hs : ∀ p ∈ L, 1 ≤ p.2) :
    ∃ x : Nat, BlocksAtLeast L r x := by
  obtain ⟨c, hc, _hcodd, hclass⟩ := blocksAtLeast_residue_class L r hs
  exact ⟨c, (hclass c).mpr (Nat.mod_eq_of_lt hc)⟩

/-- Every list of blocks with all `sᵢ ≥ 1` and every final `r` is
realized (exact form). -/
theorem exists_blocksExact (L : List (Nat × Nat)) (r : Nat)
    (hs : ∀ p ∈ L, 1 ≤ p.2) :
    ∃ x : Nat, BlocksExact L r x := by
  obtain ⟨c, hc, _hcodd, hclass⟩ := blocksExact_residue_class L r hs
  exact ⟨c, (hclass c).mpr (Nat.mod_eq_of_lt hc)⟩

/-- Uniqueness, at-least form: any two starting values realizing the
same list of blocks with final next run at least `r` are congruent
modulo `2 ^ (blockCost L + r + 1)`. -/
theorem blocksAtLeast_x_unique_mod {L : List (Nat × Nat)} {r x₁ x₂ : Nat}
    (hs : ∀ p ∈ L, 1 ≤ p.2)
    (h₁ : BlocksAtLeast L r x₁) (h₂ : BlocksAtLeast L r x₂) :
    x₁ % 2 ^ (blockCost L + r + 1)
      = x₂ % 2 ^ (blockCost L + r + 1) := by
  obtain ⟨c, _hc, _hcodd, hclass⟩ := blocksAtLeast_residue_class L r hs
  rw [(hclass x₁).mp h₁, (hclass x₂).mp h₂]

/-- Uniqueness, exact form: any two starting values realizing the
same list of blocks with final next run exactly `r` are congruent
modulo `2 ^ (blockCost L + r + 2)`. -/
theorem blocksExact_x_unique_mod {L : List (Nat × Nat)} {r x₁ x₂ : Nat}
    (hs : ∀ p ∈ L, 1 ≤ p.2)
    (h₁ : BlocksExact L r x₁) (h₂ : BlocksExact L r x₂) :
    x₁ % 2 ^ (blockCost L + r + 2)
      = x₂ % 2 ^ (blockCost L + r + 2) := by
  obtain ⟨c, _hc, _hcodd, hclass⟩ := blocksExact_residue_class L r hs
  rw [(hclass x₁).mp h₁, (hclass x₂).mp h₂]

/-! ## Finite counts for a list of blocks (via `BlockCount.lean`) -/

open Classical in
/-- Exactly `2 ^ (N - (blockCost L + r + 1))` residues `x < 2 ^ N`
realize the list `L` of blocks with final next run at least `r`,
for `N ≥ blockCost L + r + 1`. -/
theorem blocksAtLeast_count_range {L : List (Nat × Nat)} {r N : Nat}
    (hs : ∀ p ∈ L, 1 ≤ p.2) (hN : blockCost L + r + 1 ≤ N) :
    ((Finset.range (2 ^ N)).filter (BlocksAtLeast L r)).card
      = 2 ^ (N - (blockCost L + r + 1)) := by
  obtain ⟨c, hc, _hcodd, hclass⟩ := blocksAtLeast_residue_class L r hs
  exact card_range_filter_of_residue_class hN hc hclass

open Classical in
/-- Exactly `2 ^ (N - (blockCost L + r + 2))` residues `x < 2 ^ N`
realize the list `L` of blocks with final next run exactly `r`,
for `N ≥ blockCost L + r + 2`. -/
theorem blocksExact_count_range {L : List (Nat × Nat)} {r N : Nat}
    (hs : ∀ p ∈ L, 1 ≤ p.2) (hN : blockCost L + r + 2 ≤ N) :
    ((Finset.range (2 ^ N)).filter (BlocksExact L r)).card
      = 2 ^ (N - (blockCost L + r + 2)) := by
  obtain ⟨c, hc, _hcodd, hclass⟩ := blocksExact_residue_class L r hs
  exact card_range_filter_of_residue_class hN hc hclass

open Classical in
/-- Finite proportion, at-least form: the count in `range (2 ^ N)`
times `2 ^ (blockCost L + r + 1)` is all of `2 ^ N`, i.e. the
proportion is exactly `2 ^ (-(blockCost L + r + 1))` at every finite
scale `N ≥ blockCost L + r + 1`. -/
theorem blocksAtLeast_count_mul {L : List (Nat × Nat)} {r N : Nat}
    (hs : ∀ p ∈ L, 1 ≤ p.2) (hN : blockCost L + r + 1 ≤ N) :
    ((Finset.range (2 ^ N)).filter (BlocksAtLeast L r)).card
        * 2 ^ (blockCost L + r + 1)
      = 2 ^ N := by
  rw [blocksAtLeast_count_range hs hN, ← Nat.pow_add,
    Nat.sub_add_cancel hN]

open Classical in
/-- Finite proportion, exact form: proportion exactly
`2 ^ (-(blockCost L + r + 2))` at every finite scale
`N ≥ blockCost L + r + 2`. -/
theorem blocksExact_count_mul {L : List (Nat × Nat)} {r N : Nat}
    (hs : ∀ p ∈ L, 1 ≤ p.2) (hN : blockCost L + r + 2 ≤ N) :
    ((Finset.range (2 ^ N)).filter (BlocksExact L r)).card
        * 2 ^ (blockCost L + r + 2)
      = 2 ^ N := by
  rw [blocksExact_count_range hs hN, ← Nat.pow_add,
    Nat.sub_add_cancel hN]

/-! ## Concrete sanity example: three blocks from `x = 231`

`231` has block `(2, 1)` landing at `391`, which has block `(2, 1)`
landing at `661`, which has block `(0, 5)` landing at `31`, whose
run length is exactly `4`.  So the exact three-block class for
`[(2, 1), (2, 1), (0, 5)]` with `r = 4` is `231` modulo
`2 ^ (4 + 4 + 6 + 4 + 2) = 2 ^ 20`. -/

theorem blocksExact_three_concrete :
    ∀ x : Nat, BlocksExact [(2, 1), (2, 1), (0, 5)] 4 x
      ↔ x % 2 ^ 20 = 231 := by
  obtain ⟨c, _hc, _hcodd, hclass⟩ :=
    blocksExact_residue_class [(2, 1), (2, 1), (0, 5)] 4 (by decide)
  have hexp : blockCost [(2, 1), (2, 1), (0, 5)] + 4 + 2 = 20 := by
    decide
  rw [hexp] at hclass
  obtain ⟨_ha7, _hq7, _hnot7, _ha231, hq231, _hnext231, _hnot231⟩ :=
    next_run_not_determined_concrete
  obtain ⟨_ha391, hq391⟩ := run_end_unique (x := 391) (t := 2)
    (u := 49) (s := 1) (y := 661)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h231 : BlocksExact [(2, 1), (2, 1), (0, 5)] 4 231 := by
    refine ⟨(block_class_concrete.1 231).mpr (by decide), ?_⟩
    rw [hq231]
    refine ⟨(blockAtLeast_iff_exists_dvd
      (show 1 ≤ 1 by decide)).mpr ⟨49, by decide, by decide, by decide⟩,
      ?_⟩
    rw [hq391]
    exact blocksExact_singleton_iff.mpr
      ((blockExact_iff_exists_shifted_dvd
        (show 1 ≤ 5 by decide)).mpr
        ⟨331, by decide, by decide, by decide⟩)
  have hc_eq : c = 231 := by
    have h := (hclass 231).mp h231
    have hmod : 231 % 2 ^ 20 = 231 := by decide
    omega
  intro x
  have h := hclass x
  rw [hc_eq] at h
  exact h

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear.
#print axioms CollatzFormal.nextRunParam
#print axioms CollatzFormal.blockCost
#print axioms CollatzFormal.BlocksAtLeast
#print axioms CollatzFormal.BlocksExact
#print axioms CollatzFormal.blocksAtLeast_cons
#print axioms CollatzFormal.blocksExact_cons
#print axioms CollatzFormal.blockCost_cons
#print axioms CollatzFormal.blocksAtLeast_singleton_iff
#print axioms CollatzFormal.blocksExact_singleton_iff
#print axioms CollatzFormal.blocksAtLeast_two_iff
#print axioms CollatzFormal.blocksExact_two_iff
#print axioms CollatzFormal.mod_pow_two_succ_cases
#print axioms CollatzFormal.blocksAtLeast_nil_iff
#print axioms CollatzFormal.blocksExact_nil_iff
#print axioms CollatzFormal.blocks_cons_residue_class
#print axioms CollatzFormal.blocksAtLeast_residue_class
#print axioms CollatzFormal.blocksExact_residue_class
#print axioms CollatzFormal.exists_blocksAtLeast
#print axioms CollatzFormal.exists_blocksExact
#print axioms CollatzFormal.blocksAtLeast_x_unique_mod
#print axioms CollatzFormal.blocksExact_x_unique_mod
#print axioms CollatzFormal.blocksAtLeast_count_range
#print axioms CollatzFormal.blocksExact_count_range
#print axioms CollatzFormal.blocksAtLeast_count_mul
#print axioms CollatzFormal.blocksExact_count_mul
#print axioms CollatzFormal.blocksExact_three_concrete
