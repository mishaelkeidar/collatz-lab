/-
Track C, 29 December 2026 (extra session 11): connection lemma for the
integer Collatz map `collatzInt` (`NegativeCycles.lean`) to the abstract
cycle equation / sign reversal / bound of `NegativeCycleEq.lean`.

The abstract results there assume periodic sequences `x a : Nat → _`
with `2 ^ (a i) * x (i + 1) = 3 * x i + 1`; the connection to an actual
`collatzInt` cycle was explicitly not proved.  This file proves it,
mirroring how `Connection.lean` connected the positive accelerated map
to `CycleBound.lean`:

* `accelInt` / `accelIntExp`: the accelerated (odd-to-odd) map on odd
  integers, by classical choice from the 2-adic decomposition of
  `3x + 1`; uniqueness (`accelInt_unique`) makes the choice immaterial.
  Sign is preserved: odd negative `x` maps to odd negative `accelInt x`
  (and odd positive to odd positive).
* One accelerated step is `accelIntExp x + 1` steps of `collatzInt`
  (`collatzInt_iterate_accelInt`), and conversely any odd-to-odd run
  `collatzInt^[t] u = v` with `t ≥ 1` decomposes into `m ≥ 1`
  accelerated steps whose lengths sum to exactly `t`
  (`exists_accelInt_iterate_of_collatzInt_iterate`).
* Main data theorem `collatzInt_cycle_accel_data`: a nonzero periodic
  point `z` of `collatzInt` (period `p ≥ 1`) yields `m ≥ 1` and
  sequences `x a` satisfying every hypothesis of `NegativeCycleEq.lean`
  (odd terms, `1 ≤ a i`, step equation, `m`-periodicity, all terms of
  the same sign as `z`, every `x i` an actual point of the `collatzInt`
  orbit of `z`), with `∑ i < m, (a i + 1) = p` exactly.
* Payoffs: `neg_collatzInt_cycle` — a genuine negative cycle satisfies
  the cycle equation `x 0 * (2 ^ A - 3 ^ m) = C > 0`, the reversed
  inequality `2 ^ A < 3 ^ m`, and the bound `min |x i| ≤ m * 3 ^ (m - 1)`
  (at an actual orbit point), with `2 * m ≤ p`.  `pos_collatzInt_cycle`
  is the positive analogue, giving `3 ^ m < 2 ^ A`.
* Sanity checks against the three known negative cycles: the values of
  `accelInt` / `accelIntExp` on their odd terms, their accelerated
  periods `m = 1, 2, 7` with `A = 1, 3, 11`, the bound numerically, and
  the main theorem applied to `-1`, `-5`, `-17`.

This does not prove that the three known negative cycles are the only
ones, nor anything about divergent trajectories, nor the Collatz
conjecture.  Imports: the three project files only (which import
specific Mathlib modules, never all of Mathlib).
-/

import CollatzLean.NegativeCycles
import CollatzLean.NegativeCycleEq
import CollatzLean.Connection

namespace CollatzFormal

open Finset

/-! ## The accelerated map on odd integers -/

/-- Every nonzero integer factors as `2 ^ a * y` with `y` odd and of the
same sign as `n`.  From the natural-number decomposition of `n.natAbs`
(`exists_pow_two_mul_odd` in `Connection.lean`). -/
theorem exists_pow_two_mul_odd_int {n : Int} (hn : n ≠ 0) :
    ∃ a : Nat, ∃ y : Int, Odd y ∧ (2 : Int) ^ a * y = n ∧
      (0 < n → 0 < y) ∧ (n < 0 → y < 0) := by
  obtain ⟨a, yNat, hyodd, hypos, hfact⟩ :=
    exists_pow_two_mul_odd n.natAbs (by omega)
  obtain ⟨k, hk⟩ : ∃ k : Nat, yNat = 2 * k + 1 := ⟨yNat / 2, by omega⟩
  have hyNat_pos : (0 : Int) < (yNat : Int) := by exact_mod_cast hypos
  have hcast : (2 : Int) ^ a * (yNat : Int) = |(n : Int)| := by
    have h1 : ((2 ^ a * yNat : Nat) : Int) = ((n.natAbs : Nat) : Int) := by
      rw [hfact]
    push_cast at h1
    exact h1
  by_cases hpos : 0 < n
  · refine ⟨a, (yNat : Int), ⟨(k : Int), by rw [hk]; push_cast; ring⟩,
      ?_, fun _ => hyNat_pos, fun h => by omega⟩
    rw [abs_of_pos hpos] at hcast
    exact hcast
  · have hneg : n < 0 := by omega
    refine ⟨a, -(yNat : Int), ⟨-(k : Int) - 1, by rw [hk]; push_cast; ring⟩,
      ?_, fun h => by omega, fun _ => by omega⟩
    rw [abs_of_neg hneg] at hcast
    have h2 : (2 : Int) ^ a * (-(yNat : Int))
        = -((2 : Int) ^ a * (yNat : Int)) := by ring
    omega

/-- Uniqueness of the 2-adic decomposition over `Int`: if
`2 ^ a * y = 2 ^ b * z` with `y, z` odd, then `a = b` and `y = z`.
Via `natAbs` and the natural-number uniqueness in `Connection.lean`. -/
theorem pow_two_mul_odd_int_unique {a b : Nat} {y z : Int}
    (hy : Odd y) (hz : Odd z)
    (h : (2 : Int) ^ a * y = (2 : Int) ^ b * z) : a = b ∧ y = z := by
  have hnat : 2 ^ a * y.natAbs = 2 ^ b * z.natAbs := by
    have h2 := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
  have hyodd : y.natAbs % 2 = 1 := by
    obtain ⟨k, hk⟩ := hy
    omega
  have hzodd : z.natAbs % 2 = 1 := by
    obtain ⟨k, hk⟩ := hz
    omega
  obtain ⟨hab, hyz⟩ := pow_two_mul_odd_unique hyodd hzodd hnat
  refine ⟨hab, ?_⟩
  have hor : y = z ∨ y = -z := by omega
  rcases hor with rfl | hneg
  · rfl
  · subst hab
    have hz_eq : z = -y := by omega
    rw [hz_eq] at h
    obtain ⟨k, hk⟩ := hy
    have hpos : (0 : Int) < (2 : Int) ^ a := by positivity
    have hzero : (2 : Int) ^ a * y = 0 := by
      have h2 : (2 : Int) ^ a * (-y) = -((2 : Int) ^ a * y) := by ring
      omega
    have hy0 : y = 0 := by
      rcases mul_eq_zero.mp hzero with h' | h'
      · omega
      · exact h'
    omega

/-- For odd `x` there exist `a ≥ 1` and odd `y` of the same sign as `x`
with `2 ^ a * y = 3 * x + 1`.  (Odd negative `x` has `x ≤ -1`, so
`3 * x + 1 ≤ -2 < 0` and `y < 0`.) -/
theorem exists_accelInt_step {x : Int} (hx : Odd x) :
    ∃ a : Nat, ∃ y : Int, 1 ≤ a ∧ Odd y ∧ (2 : Int) ^ a * y = 3 * x + 1 ∧
      (0 < x → 0 < y) ∧ (x < 0 → y < 0) := by
  obtain ⟨k, hk⟩ := hx
  have hne : 3 * x + 1 ≠ 0 := by omega
  obtain ⟨a, y, hy, heq, hpos, hneg⟩ := exists_pow_two_mul_odd_int hne
  refine ⟨a, y, ?_, hy, heq, fun hxpos => hpos (by omega),
    fun hxneg => hneg (by omega)⟩
  by_contra ha
  have ha0 : a = 0 := by omega
  subst ha0
  simp at heq
  obtain ⟨j, hj⟩ := hy
  omega

/-- Choice form of `exists_accelInt_step`, total in `x` (trivial pair
off the odd inputs), used to define the accelerated map. -/
theorem exists_accelInt_pair (x : Int) :
    ∃ a : Nat, ∃ y : Int, Odd x →
      1 ≤ a ∧ Odd y ∧ (2 : Int) ^ a * y = 3 * x + 1 ∧
        (0 < x → 0 < y) ∧ (x < 0 → y < 0) := by
  by_cases hx : Odd x
  · obtain ⟨a, y, ha, hy, heq, hpos, hneg⟩ := exists_accelInt_step hx
    exact ⟨a, y, fun _ => ⟨ha, hy, heq, hpos, hneg⟩⟩
  · exact ⟨0, 1, fun h => absurd h hx⟩

/-- The exponent `a = v₂(3x + 1)` of the accelerated step at odd `x`
(meaningful for odd `x`; see `accelInt_spec`). -/
noncomputable def accelIntExp (x : Int) : Nat :=
  Classical.choose (exists_accelInt_pair x)

/-- The accelerated Collatz map on odd integers,
`T(x) = (3x + 1) / 2 ^ v₂(3x + 1)` (meaningful for odd `x`). -/
noncomputable def accelInt (x : Int) : Int :=
  Classical.choose (Classical.choose_spec (exists_accelInt_pair x))

/-- Defining property of `accelIntExp` and `accelInt` on odd inputs. -/
theorem accelInt_spec {x : Int} (hx : Odd x) :
    1 ≤ accelIntExp x ∧ Odd (accelInt x) ∧
      (2 : Int) ^ accelIntExp x * accelInt x = 3 * x + 1 ∧
      (0 < x → 0 < accelInt x) ∧ (x < 0 → accelInt x < 0) :=
  Classical.choose_spec (Classical.choose_spec (exists_accelInt_pair x)) hx

/-- The accelerated step is the unique odd decomposition: any
`2 ^ a * y = 3 * x + 1` with `x, y` odd has `a = accelIntExp x` and
`y = accelInt x`. -/
theorem accelInt_unique {x y : Int} {a : Nat} (hx : Odd x) (hy : Odd y)
    (h : (2 : Int) ^ a * y = 3 * x + 1) :
    a = accelIntExp x ∧ y = accelInt x := by
  obtain ⟨-, hy', heq, -, -⟩ := accelInt_spec hx
  exact pow_two_mul_odd_int_unique hy hy' (h.trans heq.symm)

/-- Convenient form of `accelInt_unique` for concrete values. -/
theorem accelInt_of_eq {x y : Int} {a : Nat} (hx : Odd x) (hy : Odd y)
    (h : (2 : Int) ^ a * y = 3 * x + 1) :
    accelInt x = y ∧ accelIntExp x = a :=
  ⟨(accelInt_unique hx hy h).2.symm, (accelInt_unique hx hy h).1.symm⟩

/-! ## Accelerated steps as `collatzInt` runs -/

/-- One halving: `collatzInt (2 ^ (a + 1) * y) = 2 ^ a * y`. -/
theorem collatzInt_pow_two_mul_succ (a : Nat) (y : Int) :
    collatzInt ((2 : Int) ^ (a + 1) * y) = (2 : Int) ^ a * y := by
  have heven : Even ((2 : Int) ^ (a + 1) * y) :=
    ⟨(2 : Int) ^ a * y, by ring⟩
  rw [collatzInt_of_even heven]
  have h : (2 : Int) ^ (a + 1) * y = 2 * ((2 : Int) ^ a * y) := by ring
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- `k ≤ a` halvings: `collatzInt^[k] (2 ^ a * y) = 2 ^ (a - k) * y`. -/
theorem collatzInt_iterate_pow_two_mul :
    ∀ (k a : Nat) (y : Int), k ≤ a →
      collatzInt^[k] ((2 : Int) ^ a * y) = (2 : Int) ^ (a - k) * y := by
  intro k
  induction k with
  | zero =>
    intro a y _
    simp
  | succ k ih =>
    intro a y hka
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Function.iterate_succ_apply, collatzInt_pow_two_mul_succ,
      ih b y (by omega)]
    have hexp : b + 1 - (k + 1) = b - k := by omega
    rw [hexp]

/-- All `a` halvings: `collatzInt^[a] (2 ^ a * y) = y`. -/
theorem collatzInt_iterate_pow_two_mul_self (a : Nat) (y : Int) :
    collatzInt^[a] ((2 : Int) ^ a * y) = y := by
  have h := collatzInt_iterate_pow_two_mul a a y (Nat.le_refl a)
  simpa using h

/-- One accelerated step is `accelIntExp x + 1` steps of `collatzInt`:
the odd step `x ↦ 3x + 1` followed by `accelIntExp x` halvings. -/
theorem collatzInt_iterate_accelInt {x : Int} (hx : Odd x) :
    collatzInt^[accelIntExp x + 1] x = accelInt x := by
  obtain ⟨-, -, heq, -, -⟩ := accelInt_spec hx
  rw [Function.iterate_succ_apply, collatzInt_of_odd hx, ← heq]
  exact collatzInt_iterate_pow_two_mul_self _ _

/-- Every nonzero integer reaches an odd integer of the same sign by
iterating `collatzInt` (halving out all factors of `2`). -/
theorem exists_odd_collatzInt_iterate {z : Int} (hz : z ≠ 0) :
    ∃ k : Nat, ∃ y : Int, y = collatzInt^[k] z ∧ Odd y ∧
      (0 < z → 0 < y) ∧ (z < 0 → y < 0) := by
  obtain ⟨k, y, hy, heq, hpos, hneg⟩ := exists_pow_two_mul_odd_int hz
  refine ⟨k, y, ?_, hy, hpos, hneg⟩
  rw [← heq]
  exact (collatzInt_iterate_pow_two_mul_self k y).symm

/-- Decomposition of an odd-to-odd run: if `u, v` are odd, `t ≥ 1`, and
`collatzInt^[t] u = v`, then `v = accelInt^[m] u` for some `m ≥ 1`,
and the accelerated step lengths sum to exactly `t`:
`∑ i < m, (accelIntExp (accelInt^[i] u) + 1) = t`.

Proof by strong induction on `t`.  The first accelerated step has
length `a + 1` with `a = accelIntExp u`; it fits in the run, since a
run shorter than `a + 1` would end at an even number, not at odd `v`.
Peel it off and apply the induction hypothesis to the rest. -/
theorem exists_accelInt_iterate_of_collatzInt_iterate :
    ∀ (t : Nat) (u v : Int), Odd u → Odd v → 0 < t →
      collatzInt^[t] u = v →
      ∃ m : Nat, 1 ≤ m ∧ accelInt^[m] u = v ∧
        ∑ i ∈ range m, (accelIntExp (accelInt^[i] u) + 1) = t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro u v hu hv ht h
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨ha, hy, heq, -, -⟩ := accelInt_spec hu
    -- The first accelerated step fits: `accelIntExp u ≤ s`.
    have has : accelIntExp u ≤ s := by
      by_contra hlt
      have hcalc : collatzInt^[s + 1] u
          = (2 : Int) ^ (accelIntExp u - s) * accelInt u := by
        rw [Function.iterate_succ_apply, collatzInt_of_odd hu, ← heq,
          collatzInt_iterate_pow_two_mul s (accelIntExp u) (accelInt u)
            (by omega)]
      rw [hcalc] at h
      obtain ⟨e, he⟩ : ∃ e, accelIntExp u - s = e + 1 :=
        ⟨accelIntExp u - s - 1, by omega⟩
      rw [he] at h
      have heven : Even v := ⟨(2 : Int) ^ e * accelInt u, by rw [← h]; ring⟩
      obtain ⟨r, hr⟩ := heven
      obtain ⟨j, hj⟩ := hv
      omega
    by_cases hEq : accelIntExp u = s
    · -- The run is exactly one accelerated step.
      refine ⟨1, Nat.le_refl 1, ?_, ?_⟩
      · have hstep := collatzInt_iterate_accelInt hu
        rw [hEq] at hstep
        show accelInt u = v
        omega
      · simp [hEq]
    · -- Peel off the first accelerated step and recurse.
      have hlt : accelIntExp u < s := by omega
      set r := s - accelIntExp u with hr
      have hrpos : 0 < r := by omega
      have hrem : collatzInt^[r] (accelInt u) = v := by
        have hsplit : collatzInt^[r + (accelIntExp u + 1)] u = v := by
          have hlen : r + (accelIntExp u + 1) = s + 1 := by omega
          rw [hlen]
          exact h
        rwa [Function.iterate_add_apply, collatzInt_iterate_accelInt hu]
          at hsplit
      obtain ⟨m, hm, hacc, hsum⟩ :=
        ih r (by omega) (accelInt u) v hy hv hrpos hrem
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        exact hacc
      · rw [sum_range_succ']
        have hterm : (∑ i ∈ range m, (accelIntExp (accelInt^[i + 1] u) + 1))
            = ∑ i ∈ range m, (accelIntExp (accelInt^[i] (accelInt u)) + 1) :=
          Finset.sum_congr rfl
            (fun i _ => by rw [Function.iterate_succ_apply])
        rw [hterm, hsum]
        simp
        omega

/-! ## The connection: a genuine cycle gives the abstract data -/

/-- Main connection theorem.  A nonzero periodic point `z` of
`collatzInt` with period `p ≥ 1` gives rise to data `m ≥ 1`,
`x : Nat → Int`, `a : Nat → Nat` satisfying all hypotheses of
`NegativeCycleEq.lean`: every `x i` is odd, `1 ≤ a i`,
`2 ^ (a i) * x (i + 1) = 3 * x i + 1`, `x` is `m`-periodic (in
particular `x m = x 0`), all `x i` have the sign of `z`, and every
`x i` is an actual point of the `collatzInt` orbit of `z`.  Moreover
the accelerated step lengths sum to the period exactly:
`∑ i < m, (a i + 1) = p`, so `m` is the number of odd terms in one
period. -/
theorem collatzInt_cycle_accel_data {z : Int} {p : Nat} (hz : z ≠ 0)
    (hp : 1 ≤ p) (hper : collatzInt^[p] z = z) :
    ∃ (m : Nat) (x : Nat → Int) (a : Nat → Nat),
      1 ≤ m ∧ (∀ i, Odd (x i)) ∧ (∀ i, 1 ≤ a i) ∧
        (∀ i, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) ∧
        (∀ i, x (i + m) = x i) ∧ x m = x 0 ∧
        (0 < z → ∀ i, 0 < x i) ∧ (z < 0 → ∀ i, x i < 0) ∧
        (∀ i, ∃ t, x i = collatzInt^[t] z) ∧
        ∑ i ∈ range m, (a i + 1) = p := by
  -- Reduce to an odd point `y0` in the cycle, still of period `p`.
  obtain ⟨k, y0, hy0eq, hy0odd, hy0pos, hy0neg⟩ :=
    exists_odd_collatzInt_iterate hz
  have hy0per : collatzInt^[p] y0 = y0 := by
    rw [hy0eq, ← Function.iterate_add_apply, Nat.add_comm p k,
      Function.iterate_add_apply, hper]
  -- Decompose the odd-to-odd run of length `p` from `y0` to `y0`.
  obtain ⟨m, hm, hret, hsum⟩ :=
    exists_accelInt_iterate_of_collatzInt_iterate p y0 y0 hy0odd hy0odd hp
      hy0per
  -- Oddness and sign along the accelerated orbit.
  have hodd_sign : ∀ i, Odd (accelInt^[i] y0) ∧
      (0 < z → 0 < accelInt^[i] y0) ∧ (z < 0 → accelInt^[i] y0 < 0) := by
    intro i
    induction i with
    | zero => simpa using ⟨hy0odd, hy0pos, hy0neg⟩
    | succ i ih =>
      obtain ⟨-, hy, -, hpos, hneg⟩ := accelInt_spec ih.1
      rw [Function.iterate_succ_apply']
      exact ⟨hy, fun hzpos => hpos (ih.2.1 hzpos),
        fun hzneg => hneg (ih.2.2 hzneg)⟩
  -- Every accelerated term is in the `collatzInt` orbit of `z`.
  have horbit : ∀ i, ∃ t, accelInt^[i] y0 = collatzInt^[t] z := by
    intro i
    induction i with
    | zero => exact ⟨k, by simpa using hy0eq⟩
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(accelIntExp (accelInt^[i] y0) + 1) + t, ?_⟩
      calc accelInt^[i + 1] y0 = accelInt (accelInt^[i] y0) :=
            Function.iterate_succ_apply' _ _ _
        _ = collatzInt^[accelIntExp (accelInt^[i] y0) + 1]
              (accelInt^[i] y0) :=
            (collatzInt_iterate_accelInt (hodd_sign i).1).symm
        _ = collatzInt^[accelIntExp (accelInt^[i] y0) + 1]
              (collatzInt^[t] z) := by rw [ht]
        _ = collatzInt^[(accelIntExp (accelInt^[i] y0) + 1) + t] z :=
            (Function.iterate_add_apply _ _ _ _).symm
  refine ⟨m, fun i => accelInt^[i] y0,
    fun i => accelIntExp (accelInt^[i] y0), hm,
    fun i => (hodd_sign i).1,
    fun i => (accelInt_spec (hodd_sign i).1).1, ?_, ?_, ?_,
    fun hzpos i => (hodd_sign i).2.1 hzpos,
    fun hzneg i => (hodd_sign i).2.2 hzneg, horbit, hsum⟩
  · intro i
    obtain ⟨-, -, heq, -, -⟩ := accelInt_spec (hodd_sign i).1
    show (2 : Int) ^ accelIntExp (accelInt^[i] y0) * accelInt^[i + 1] y0
        = 3 * accelInt^[i] y0 + 1
    rw [Function.iterate_succ_apply']
    exact heq
  · intro i
    show accelInt^[i + m] y0 = accelInt^[i] y0
    rw [Function.iterate_add_apply, hret]
  · simpa using hret

/-- Each accelerated step takes at least two `collatzInt` steps. -/
theorem two_mul_le_sum_accel (a : Nat → Nat) (ha : ∀ i, 1 ≤ a i) :
    ∀ m : Nat, 2 * m ≤ ∑ i ∈ range m, (a i + 1)
  | 0 => by simp
  | m + 1 => by
      rw [sum_range_succ]
      have h1 := two_mul_le_sum_accel a ha m
      have h2 := ha m
      omega

/-- Payoff, negative side: a genuine negative cycle of `collatzInt`
(period `p ≥ 1`) satisfies the cycle equation
`x 0 * (2 ^ A - 3 ^ m) = C` with `C = cycleC a m > 0`, the reversed
inequality `2 ^ A < 3 ^ m` (where `A = accelPrefix a m`), and the bound
`min |x i| ≤ m * 3 ^ (m - 1)`, attained at an actual orbit point
`x i = collatzInt^[t] z`.  Here `m` is the number of odd terms in one
period, and `2 * m ≤ p`. -/
theorem neg_collatzInt_cycle {z : Int} {p : Nat} (hz : z < 0)
    (hp : 1 ≤ p) (hper : collatzInt^[p] z = z) :
    ∃ (m : Nat) (x : Nat → Int) (a : Nat → Nat),
      1 ≤ m ∧ (∀ i, Odd (x i)) ∧ (∀ i, x i < 0) ∧ (∀ i, 1 ≤ a i) ∧
        (∀ i, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) ∧
        (∀ i, x (i + m) = x i) ∧
        (∀ i, ∃ t, x i = collatzInt^[t] z) ∧
        ∑ i ∈ range m, (a i + 1) = p ∧ 2 * m ≤ p ∧
        x 0 * ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m)
          = (cycleC a m : Int) ∧ 0 < cycleC a m ∧
        (2 : Int) ^ accelPrefix a m < (3 : Int) ^ m ∧
        ∃ i < m, (x i).natAbs ≤ m * 3 ^ (m - 1) ∧
          ∃ t, x i = collatzInt^[t] z := by
  obtain ⟨m, x, a, hm, hodd, ha, hstep, hperiod, hxm, -, hneg, horbit,
    hsum⟩ := collatzInt_cycle_accel_data (by omega) hp hper
  obtain ⟨heq, hC⟩ := cycle_equation m hm x a hxm (fun i _ => hstep i)
  have hlt : (2 : Int) ^ accelPrefix a m < (3 : Int) ^ m :=
    pow_two_lt_pow_three_of_neg_cycle m hm x a (hneg hz 0) hxm
      (fun i _ => hstep i)
  obtain ⟨i, hi, hib⟩ :=
    neg_cycle_natAbs_le m hm x a (hneg hz) hperiod hstep
  have h2m : 2 * m ≤ p := by
    rw [← hsum]
    exact two_mul_le_sum_accel a ha m
  exact ⟨m, x, a, hm, hodd, hneg hz, ha, hstep, hperiod, horbit, hsum,
    h2m, heq, hC, hlt, i, hi, hib, horbit i⟩

/-- Payoff, positive side: a genuine positive cycle of `collatzInt`
satisfies the same cycle equation, with the opposite inequality
`3 ^ m < 2 ^ A`.  Together with `neg_collatzInt_cycle` this is the sign
reversal `sign x = sign (2 ^ A - 3 ^ m)` for actual cycles. -/
theorem pos_collatzInt_cycle {z : Int} {p : Nat} (hz : 0 < z)
    (hp : 1 ≤ p) (hper : collatzInt^[p] z = z) :
    ∃ (m : Nat) (x : Nat → Int) (a : Nat → Nat),
      1 ≤ m ∧ (∀ i, Odd (x i)) ∧ (∀ i, 0 < x i) ∧ (∀ i, 1 ≤ a i) ∧
        (∀ i, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) ∧
        (∀ i, x (i + m) = x i) ∧
        (∀ i, ∃ t, x i = collatzInt^[t] z) ∧
        ∑ i ∈ range m, (a i + 1) = p ∧ 2 * m ≤ p ∧
        x 0 * ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m)
          = (cycleC a m : Int) ∧ 0 < cycleC a m ∧
        (3 : Int) ^ m < (2 : Int) ^ accelPrefix a m := by
  obtain ⟨m, x, a, hm, hodd, ha, hstep, hperiod, hxm, hpos, -, horbit,
    hsum⟩ := collatzInt_cycle_accel_data (by omega) hp hper
  obtain ⟨heq, hC⟩ := cycle_equation m hm x a hxm (fun i _ => hstep i)
  have hgt : (3 : Int) ^ m < (2 : Int) ^ accelPrefix a m :=
    (cycle_sign m hm x a hxm (fun i _ => hstep i)).1.mp (hpos hz 0)
  have h2m : 2 * m ≤ p := by
    rw [← hsum]
    exact two_mul_le_sum_accel a ha m
  exact ⟨m, x, a, hm, hodd, hpos hz, ha, hstep, hperiod, horbit, hsum,
    h2m, heq, hC, hgt⟩

/-! ## Sanity checks against the three known negative cycles -/

/-- Accelerated data for the `-1` cycle: `accelInt (-1) = -1`,
exponent `1`, so `m = 1`, `A = 1`. -/
theorem accelInt_neg_one : accelInt (-1) = -1 ∧ accelIntExp (-1) = 1 :=
  accelInt_of_eq (by decide) (by decide) (by decide)

/-- Accelerated data for the `-5` cycle: `-5 ↦ -7 ↦ -5`, exponents
`[1, 2]`, so `m = 2`, `A = 3`. -/
theorem accelInt_neg_five_cycle :
    (accelInt (-5) = -7 ∧ accelIntExp (-5) = 1) ∧
      (accelInt (-7) = -5 ∧ accelIntExp (-7) = 2) :=
  ⟨accelInt_of_eq (by decide) (by decide) (by decide),
   accelInt_of_eq (by decide) (by decide) (by decide)⟩

/-- Accelerated data for the `-17` cycle:
`-17 ↦ -25 ↦ -37 ↦ -55 ↦ -41 ↦ -61 ↦ -91 ↦ -17`, exponents
`[1, 1, 1, 2, 1, 1, 4]`, so `m = 7`, `A = 11`. -/
theorem accelInt_neg_seventeen_cycle :
    (accelInt (-17) = -25 ∧ accelIntExp (-17) = 1) ∧
      (accelInt (-25) = -37 ∧ accelIntExp (-25) = 1) ∧
      (accelInt (-37) = -55 ∧ accelIntExp (-37) = 1) ∧
      (accelInt (-55) = -41 ∧ accelIntExp (-55) = 2) ∧
      (accelInt (-41) = -61 ∧ accelIntExp (-41) = 1) ∧
      (accelInt (-61) = -91 ∧ accelIntExp (-61) = 1) ∧
      (accelInt (-91) = -17 ∧ accelIntExp (-91) = 4) :=
  ⟨accelInt_of_eq (by decide) (by decide) (by decide),
   accelInt_of_eq (by decide) (by decide) (by decide),
   accelInt_of_eq (by decide) (by decide) (by decide),
   accelInt_of_eq (by decide) (by decide) (by decide),
   accelInt_of_eq (by decide) (by decide) (by decide),
   accelInt_of_eq (by decide) (by decide) (by decide),
   accelInt_of_eq (by decide) (by decide) (by decide)⟩

/-- The accelerated periods of the three known cycles are `1, 2, 7`,
matching the numbers of odd terms in periods `2, 5, 18`
(step lengths `(1+1) = 2`, `(1+1)+(2+1) = 5`,
`(1+1)+(1+1)+(1+1)+(2+1)+(1+1)+(1+1)+(4+1) = 18`). -/
theorem accelInt_periods :
    accelInt^[1] (-1) = -1 ∧ accelInt^[2] (-5) = -5 ∧
      accelInt^[7] (-17) = -17 := by
  obtain ⟨h1, -⟩ := accelInt_neg_one
  obtain ⟨⟨h5, -⟩, ⟨h7, -⟩⟩ := accelInt_neg_five_cycle
  obtain ⟨⟨h17, -⟩, ⟨h25, -⟩, ⟨h37, -⟩, ⟨h55, -⟩, ⟨h41, -⟩, ⟨h61, -⟩,
    ⟨h91, -⟩⟩ := accelInt_neg_seventeen_cycle
  refine ⟨?_, ?_, ?_⟩
  · show accelInt (-1) = -1
    exact h1
  · show accelInt (accelInt (-5)) = -5
    rw [h5, h7]
  · show accelInt (accelInt (accelInt (accelInt (accelInt
      (accelInt (accelInt (-17))))))) = -17
    rw [h17, h25, h37, h55, h41, h61, h91]

/-- The bound `min |x i| ≤ m * 3 ^ (m - 1)` numerically in the three
known cases: `1 ≤ 1 * 3 ^ 0`, `5 ≤ 2 * 3 ^ 1`, `17 ≤ 7 * 3 ^ 6`; and
`A = accelPrefix a m` is `1, 3, 11` for the exponent lists. -/
theorem negCycles_bound_sanity :
    (-1 : Int).natAbs ≤ 1 * 3 ^ (1 - 1) ∧
      (-5 : Int).natAbs ≤ 2 * 3 ^ (2 - 1) ∧
      (-17 : Int).natAbs ≤ 7 * 3 ^ (7 - 1) ∧
      accelPrefix (fun i => [1].getD i 0) 1 = 1 ∧
      accelPrefix (fun i => [1, 2].getD i 0) 2 = 3 ∧
      accelPrefix (fun i => [1, 1, 1, 2, 1, 1, 4].getD i 0) 7 = 11 := by
  decide

/-- The main theorem applied to the `-1` cycle (period `2`). -/
theorem negCycle1_connection :
    ∃ (m : Nat) (x : Nat → Int) (a : Nat → Nat),
      1 ≤ m ∧ (∀ i, Odd (x i)) ∧ (∀ i, x i < 0) ∧ (∀ i, 1 ≤ a i) ∧
        (∀ i, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) ∧
        (∀ i, x (i + m) = x i) ∧
        (∀ i, ∃ t, x i = collatzInt^[t] (-1)) ∧
        ∑ i ∈ range m, (a i + 1) = 2 ∧ 2 * m ≤ 2 ∧
        x 0 * ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m)
          = (cycleC a m : Int) ∧ 0 < cycleC a m ∧
        (2 : Int) ^ accelPrefix a m < (3 : Int) ^ m ∧
        ∃ i < m, (x i).natAbs ≤ m * 3 ^ (m - 1) ∧
          ∃ t, x i = collatzInt^[t] (-1) :=
  neg_collatzInt_cycle (z := -1) (p := 2) (by decide) (by decide)
    negCycle1_period

/-- The main theorem applied to the `-5` cycle (period `5`). -/
theorem negCycle2_connection :
    ∃ (m : Nat) (x : Nat → Int) (a : Nat → Nat),
      1 ≤ m ∧ (∀ i, Odd (x i)) ∧ (∀ i, x i < 0) ∧ (∀ i, 1 ≤ a i) ∧
        (∀ i, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) ∧
        (∀ i, x (i + m) = x i) ∧
        (∀ i, ∃ t, x i = collatzInt^[t] (-5)) ∧
        ∑ i ∈ range m, (a i + 1) = 5 ∧ 2 * m ≤ 5 ∧
        x 0 * ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m)
          = (cycleC a m : Int) ∧ 0 < cycleC a m ∧
        (2 : Int) ^ accelPrefix a m < (3 : Int) ^ m ∧
        ∃ i < m, (x i).natAbs ≤ m * 3 ^ (m - 1) ∧
          ∃ t, x i = collatzInt^[t] (-5) :=
  neg_collatzInt_cycle (z := -5) (p := 5) (by decide) (by decide)
    negCycle2_period

/-- The main theorem applied to the `-17` cycle (period `18`). -/
theorem negCycle3_connection :
    ∃ (m : Nat) (x : Nat → Int) (a : Nat → Nat),
      1 ≤ m ∧ (∀ i, Odd (x i)) ∧ (∀ i, x i < 0) ∧ (∀ i, 1 ≤ a i) ∧
        (∀ i, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1) ∧
        (∀ i, x (i + m) = x i) ∧
        (∀ i, ∃ t, x i = collatzInt^[t] (-17)) ∧
        ∑ i ∈ range m, (a i + 1) = 18 ∧ 2 * m ≤ 18 ∧
        x 0 * ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m)
          = (cycleC a m : Int) ∧ 0 < cycleC a m ∧
        (2 : Int) ^ accelPrefix a m < (3 : Int) ^ m ∧
        ∃ i < m, (x i).natAbs ≤ m * 3 ^ (m - 1) ∧
          ∃ t, x i = collatzInt^[t] (-17) :=
  neg_collatzInt_cycle (z := -17) (p := 18) (by decide) (by decide)
    negCycle3_period

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.exists_pow_two_mul_odd_int
#print axioms CollatzFormal.pow_two_mul_odd_int_unique
#print axioms CollatzFormal.exists_accelInt_step
#print axioms CollatzFormal.accelInt_spec
#print axioms CollatzFormal.accelInt_unique
#print axioms CollatzFormal.collatzInt_iterate_pow_two_mul
#print axioms CollatzFormal.collatzInt_iterate_accelInt
#print axioms CollatzFormal.exists_odd_collatzInt_iterate
#print axioms CollatzFormal.exists_accelInt_iterate_of_collatzInt_iterate
#print axioms CollatzFormal.collatzInt_cycle_accel_data
#print axioms CollatzFormal.neg_collatzInt_cycle
#print axioms CollatzFormal.pos_collatzInt_cycle
#print axioms CollatzFormal.accelInt_neg_one
#print axioms CollatzFormal.accelInt_neg_five_cycle
#print axioms CollatzFormal.accelInt_neg_seventeen_cycle
#print axioms CollatzFormal.accelInt_periods
#print axioms CollatzFormal.negCycles_bound_sanity
#print axioms CollatzFormal.negCycle1_connection
#print axioms CollatzFormal.negCycle2_connection
#print axioms CollatzFormal.negCycle3_connection
