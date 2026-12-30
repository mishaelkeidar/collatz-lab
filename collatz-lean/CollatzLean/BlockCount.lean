/-
Track C, 29 December 2026 (extra session 7): finite residue counting
for a full block transition, building on `JointClass.lean`.

`JointClass.lean` proves `BlockAtLeast t s r x` is exactly one
residue class modulo `2 ^ (t + s + r + 2)` (and `BlockExact` one
class modulo `2 ^ (t + s + r + 3)`), but does not formalize any
counting or density.  Here that gap is closed in finite form: for
every `N ≥ t + s + r + 2`, exactly `2 ^ (N - (t + s + r + 2))` of
the residues `0 ≤ x < 2 ^ N` realize `BlockAtLeast t s r`, and
exactly `2 ^ (N - (t + s + r + 3))` realize `BlockExact t s r`.
Equivalently (the `*_count_mul` corollaries) the count times
`2 ^ (t + s + r + 2)`, resp. `2 ^ (t + s + r + 3)`, is `2 ^ N`:
the finite proportion is exactly `2 ^ (-(t + s + r + 2))`, resp.
`2 ^ (-(t + s + r + 3))`.  No limit/density notion is introduced;
this is the exact finite count from which a density would follow.

The counting is honest `Finset.card` over `Finset.range (2 ^ N)`
filtered by the predicate.  `BlockAtLeast`/`BlockExact` are not
decidable (they quantify over a cofactor), so those statements use
`open Classical in` to supply `Classical.propDecidable` for the
filter; the count itself is independent of that choice because the
filter is proved equal, as a `Finset`, to the decidable congruence
filter.  The generic engine is `card_range_filter_mod_pow_two`:
one residue class `c < 2 ^ m` has exactly `2 ^ (N - m)` lifts to
`range (2 ^ N)` for `m ≤ N`, via the explicit parametrization
`j ↦ c + 2 ^ m * j`.  `card_range_filter_of_residue_class`
packages this for any predicate that is a single residue class;
`BlockIterate.lean` reuses it for two consecutive blocks.

Imports: `CollatzLean.JointClass` and the specific Mathlib module
`Mathlib.Data.Finset.Card` (never all of Mathlib).  Infrastructure
about one full block transition; not a proof of Collatz.
-/

import CollatzLean.JointClass
import Mathlib.Data.Finset.Card

namespace CollatzFormal

/-! ## One residue class lifts to `2 ^ (N - m)` residues -/

/-- Exactly `2 ^ (N - m)` numbers in `range (2 ^ N)` lie in a given
residue class `c < 2 ^ m` modulo `2 ^ m`, for `m ≤ N`: they are
`c + 2 ^ m * j` for `j < 2 ^ (N - m)`. -/
theorem card_range_filter_mod_pow_two {m N c : Nat}
    (hmN : m ≤ N) (hc : c < 2 ^ m) :
    ((Finset.range (2 ^ N)).filter (fun x => x % 2 ^ m = c)).card
      = 2 ^ (N - m) := by
  have hpow : 2 ^ N = 2 ^ m * 2 ^ (N - m) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hmN]
  have hfilter : (Finset.range (2 ^ N)).filter (fun x => x % 2 ^ m = c)
      = (Finset.range (2 ^ (N - m))).image (fun j => c + 2 ^ m * j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hxlt, hxmod⟩
      refine ⟨x / 2 ^ m, ?_, ?_⟩
      · -- `x / 2 ^ m < 2 ^ (N - m)` since `x < 2 ^ m * 2 ^ (N - m)`.
        by_contra hge
        have hge : 2 ^ (N - m) ≤ x / 2 ^ m := Nat.le_of_not_lt hge
        have hle : 2 ^ m * 2 ^ (N - m) ≤ 2 ^ m * (x / 2 ^ m) :=
          Nat.mul_le_mul (Nat.le_refl _) hge
        have hdiv := Nat.div_add_mod x (2 ^ m)
        omega
      · have hdiv := Nat.div_add_mod x (2 ^ m)
        omega
    · rintro ⟨j, hjlt, rfl⟩
      constructor
      · have hle : 2 ^ m * (j + 1) ≤ 2 ^ m * 2 ^ (N - m) :=
          Nat.mul_le_mul (Nat.le_refl _) hjlt
        have hexp : 2 ^ m * (j + 1) = 2 ^ m * j + 2 ^ m := by ring
        omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  rw [hfilter, Finset.card_image_of_injOn, Finset.card_range]
  intro a _ b _ hab
  simp only at hab
  have hmul : 2 ^ m * a = 2 ^ m * b := Nat.add_left_cancel hab
  exact Nat.mul_left_cancel (Nat.pow_pos (by omega)) hmul

open Classical in
/-- Counting from a residue-class characterization: any predicate
that holds exactly on one class `c < 2 ^ m` modulo `2 ^ m` has
exactly `2 ^ (N - m)` realizations in `range (2 ^ N)`, `m ≤ N`.
The filter uses the classical decidability instance; the proof
identifies it with the decidable congruence filter. -/
theorem card_range_filter_of_residue_class {P : Nat → Prop}
    {m N c : Nat} (hmN : m ≤ N) (hc : c < 2 ^ m)
    (hclass : ∀ x : Nat, P x ↔ x % 2 ^ m = c) :
    ((Finset.range (2 ^ N)).filter P).card = 2 ^ (N - m) := by
  have hfilter : (Finset.range (2 ^ N)).filter P
      = (Finset.range (2 ^ N)).filter (fun x => x % 2 ^ m = c) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => hclass x
  rw [hfilter]
  exact card_range_filter_mod_pow_two hmN hc

/-! ## Exact finite counts for one block -/

open Classical in
/-- **Finite count, at-least form.**  For `s ≥ 1` and
`N ≥ t + s + r + 2`, exactly `2 ^ (N - (t + s + r + 2))` residues
`x < 2 ^ N` realize `BlockAtLeast t s r`. -/
theorem blockAtLeast_count_range {t s r N : Nat} (hs : 1 ≤ s)
    (hN : t + s + r + 2 ≤ N) :
    ((Finset.range (2 ^ N)).filter (BlockAtLeast t s r)).card
      = 2 ^ (N - (t + s + r + 2)) := by
  obtain ⟨c, hc, _hcodd, hclass⟩ := blockAtLeast_residue_class t s r hs
  exact card_range_filter_of_residue_class hN hc hclass

open Classical in
/-- **Finite count, exact form.**  For `s ≥ 1` and
`N ≥ t + s + r + 3`, exactly `2 ^ (N - (t + s + r + 3))` residues
`x < 2 ^ N` realize `BlockExact t s r`. -/
theorem blockExact_count_range {t s r N : Nat} (hs : 1 ≤ s)
    (hN : t + s + r + 3 ≤ N) :
    ((Finset.range (2 ^ N)).filter (BlockExact t s r)).card
      = 2 ^ (N - (t + s + r + 3)) := by
  obtain ⟨c, hc, _hcodd, hclass⟩ := blockExact_residue_class t s r hs
  exact card_range_filter_of_residue_class hN hc hclass

open Classical in
/-- Finite proportion, at-least form: the count in `range (2 ^ N)`
times `2 ^ (t + s + r + 2)` is all of `2 ^ N`, i.e. the proportion
is exactly `2 ^ (-(t + s + r + 2))` at every finite scale
`N ≥ t + s + r + 2`. -/
theorem blockAtLeast_count_mul {t s r N : Nat} (hs : 1 ≤ s)
    (hN : t + s + r + 2 ≤ N) :
    ((Finset.range (2 ^ N)).filter (BlockAtLeast t s r)).card
        * 2 ^ (t + s + r + 2)
      = 2 ^ N := by
  rw [blockAtLeast_count_range hs hN, ← Nat.pow_add,
    Nat.sub_add_cancel hN]

open Classical in
/-- Finite proportion, exact form: proportion exactly
`2 ^ (-(t + s + r + 3))` at every finite scale `N ≥ t + s + r + 3`. -/
theorem blockExact_count_mul {t s r N : Nat} (hs : 1 ≤ s)
    (hN : t + s + r + 3 ≤ N) :
    ((Finset.range (2 ^ N)).filter (BlockExact t s r)).card
        * 2 ^ (t + s + r + 3)
      = 2 ^ N := by
  rw [blockExact_count_range hs hN, ← Nat.pow_add,
    Nat.sub_add_cancel hN]

/-! ## Concrete sanity example: `t = 2`, `s = 1`, `r = 2`, `N = 10`

The at-least class is `103` modulo `128` and the exact class is
`231` modulo `256` (`block_class_concrete`), so among `x < 1024`
there are `2 ^ 3 = 8` at-least and `2 ^ 2 = 4` exact realizations. -/

open Classical in
theorem block_count_concrete :
    ((Finset.range (2 ^ 10)).filter (BlockAtLeast 2 1 2)).card = 8
      ∧ ((Finset.range (2 ^ 10)).filter (BlockExact 2 1 2)).card
          = 4 := by
  constructor
  · have h := blockAtLeast_count_range (t := 2) (s := 1) (r := 2)
      (N := 10) (by decide) (by decide)
    rw [h]
    decide
  · have h := blockExact_count_range (t := 2) (s := 1) (r := 2)
      (N := 10) (by decide) (by decide)
    rw [h]
    decide

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear.
#print axioms CollatzFormal.card_range_filter_mod_pow_two
#print axioms CollatzFormal.card_range_filter_of_residue_class
#print axioms CollatzFormal.blockAtLeast_count_range
#print axioms CollatzFormal.blockExact_count_range
#print axioms CollatzFormal.blockAtLeast_count_mul
#print axioms CollatzFormal.blockExact_count_mul
#print axioms CollatzFormal.block_count_concrete
