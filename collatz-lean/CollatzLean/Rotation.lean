/-
Track A, 29 December 2026: cyclic rotation of the cycle system.

For a hypothetical accelerated cycle `2 ^ a i * x (i + 1) = 3 * x i + 1`
with `x`, `a` both `m`-periodic, rotating the starting point by `r`
gives the *same* system relabelled: the exponent sum `A` is unchanged
and the cycle equation at `r` is
`x r * (2 ^ A - 3 ^ m) = cycleC (fun i => a (r + i)) m`.
Rotation therefore adds no new equation; it only permutes the
coordinates.  What it does yield, as a consequence already entailed
by the original system, is the recurrence
`2 ^ a r * C (r + 1) = 3 * C r + (2 ^ A - 3 ^ m)` for
`C r = cycleC (fun i => a (r + i)) m`, and hence (since
`gcd (2 ^ A - 3 ^ m) 6 = 1` when `A, m ≥ 1`) the invariance of
`gcd (C r) |2 ^ A - 3 ^ m|` under rotation: every coordinate of the
rational solution `x r = C r / (2 ^ A - 3 ^ m)` has the same
denominator in lowest terms, so one coordinate is integral iff all are.

The matrix determinant `det M_a = (-1) ^ (m - 1) * (2 ^ A - 3 ^ m)`
for `M_a = -3 • I + diag (2 ^ a i) • shift` is proved on paper in the
track report (two-permutation expansion); it is not formalized here.

Imports: specific Mathlib modules only, never all of Mathlib.
-/

import CollatzLean.NegativeCycleEq
import Mathlib.Data.Nat.Prime.Basic

namespace CollatzFormal

open Finset

/-- Peeling the first exponent off `cycleC`:
`cycleC a (n + 1) = 3 ^ n + 2 ^ a 0 * cycleC (shift a) n`. -/
theorem cycleC_cons (a : Nat → Nat) (n : Nat) :
    cycleC a (n + 1)
      = 3 ^ n + 2 ^ a 0 * cycleC (fun i => a (i + 1)) n := by
  rw [cycleC_eq_sum a (n + 1), sum_range_succ']
  have hrest : (∑ k ∈ range n,
        3 ^ (n + 1 - 1 - (k + 1)) * 2 ^ accelPrefix a (k + 1))
      = 2 ^ a 0 * cycleC (fun i => a (i + 1)) n := by
    rw [cycleC_eq_sum (fun i => a (i + 1)) n, Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' : k < n := mem_range.mp hk
    have hpre : accelPrefix a (k + 1)
        = a 0 + accelPrefix (fun i => a (i + 1)) k := by
      simp only [accelPrefix]
      rw [sum_range_succ']
      omega
    have hexp : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
    rw [hpre, hexp, pow_add]
    ring
  rw [hrest]
  have hf0 : 3 ^ (n + 1 - 1 - 0) * 2 ^ accelPrefix a 0 = 3 ^ n := by
    simp [accelPrefix]
  rw [hf0]
  ring

/-- The rotation recurrence for the cycle constant, for an arbitrary
exponent sequence (no periodicity needed at `r = 0`):
`2 ^ a 0 * C 1 = 3 * C 0 + (2 ^ A - 3 ^ m)`. -/
theorem cycleC_rotate_one (a : Nat → Nat) (m : Nat) (hm : 1 ≤ m) :
    (2 : Int) ^ a 0 * (cycleC (fun i => a (i + 1)) m : Int)
      = 3 * (cycleC a m : Int)
        + ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hcons := cycleC_cons a n
  have hlast : cycleC (fun i => a (i + 1)) (n + 1)
      = 3 * cycleC (fun i => a (i + 1)) n
        + 2 ^ accelPrefix (fun i => a (i + 1)) n := rfl
  have hpre : accelPrefix a (n + 1)
      = a 0 + accelPrefix (fun i => a (i + 1)) n := by
    simp only [accelPrefix]
    rw [sum_range_succ']
    omega
  rw [hpre, pow_add]
  have hcons' : (cycleC a (n + 1) : Int)
      = (3 : Int) ^ n
        + (2 : Int) ^ a 0 * (cycleC (fun i => a (i + 1)) n : Int) := by
    exact_mod_cast hcons
  have hlast' : (cycleC (fun i => a (i + 1)) (n + 1) : Int)
      = 3 * (cycleC (fun i => a (i + 1)) n : Int)
        + (2 : Int) ^ accelPrefix (fun i => a (i + 1)) n := by
    exact_mod_cast hlast
  rw [hlast']
  have h3 : (3 : Int) ^ (n + 1) = 3 * (3 : Int) ^ n := by
    rw [pow_succ']
  linear_combination -3 * hcons' + h3

/-- Shifting a summand by one changes a length-`m` prefix sum only by
the endpoints: `∑ i < m, f (i + 1) + f 0 = ∑ i < m, f i + f m`. -/
theorem accelPrefix_shift_one_add (f : Nat → Nat) (m : Nat) :
    accelPrefix (fun i => f (i + 1)) m + f 0
      = accelPrefix f m + f m := by
  induction m with
  | zero => simp [accelPrefix]
  | succ n ih =>
    have h1 : accelPrefix (fun i => f (i + 1)) (n + 1)
        = accelPrefix (fun i => f (i + 1)) n + f (n + 1) := by
      simp [accelPrefix, sum_range_succ]
    have h2 : accelPrefix f (n + 1) = accelPrefix f n + f n := by
      simp [accelPrefix, sum_range_succ]
    omega

/-- Rotation invariance of the exponent sum: for `m`-periodic `a`,
every length-`m` window has the same sum `A`. -/
theorem accelPrefix_shift_periodic {a : Nat → Nat} {m : Nat}
    (hper : ∀ i, a (i + m) = a i) (r : Nat) :
    accelPrefix (fun i => a (r + i)) m = accelPrefix a m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hshift : (fun i => a (r + 1 + i))
        = (fun i => (fun j => a (r + j)) (i + 1)) := by
      funext i
      congr 1
      omega
    rw [hshift]
    have h := accelPrefix_shift_one_add (fun j => a (r + j)) m
    have hend : a (r + m) = a r := hper r
    show accelPrefix (fun i => a (r + (i + 1))) m = accelPrefix a m
    simp only [Nat.add_zero] at h
    omega

/-- The cycle equation at every starting point `r` of a periodic
cycle, with the *same* `A`: rotation relabels, it does not add an
equation.  In particular `x r = C r / (2 ^ A - 3 ^ m)` rationally,
and the rotated solution tuple is the original tuple shifted. -/
theorem cycle_equation_at (m : Nat) (hm : 1 ≤ m)
    (x : Nat → Int) (a : Nat → Nat)
    (hxper : ∀ i, x (i + m) = x i)
    (haper : ∀ i, a (i + m) = a i)
    (hstep : ∀ i, (2 : Int) ^ (a i) * x (i + 1) = 3 * x i + 1)
    (r : Nat) :
    x r * ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m)
        = (cycleC (fun i => a (r + i)) m : Int)
      ∧ 0 < cycleC (fun i => a (r + i)) m := by
  have h := cycle_equation m hm (fun i => x (r + i))
    (fun i => a (r + i))
    (by show x (r + m) = x (r + 0); rw [hxper r]; simp)
    (fun i _ => by
      have hi := hstep (r + i)
      have heq : r + (i + 1) = (r + i) + 1 := by omega
      rw [heq]
      exact hi)
  rw [accelPrefix_shift_periodic haper r] at h
  simpa using h

/-- `|2 ^ A - 3 ^ m|` is coprime to `6` when `A, m ≥ 1`. -/
theorem coprime_natAbs_two_pow_sub_three_pow {A m : Nat}
    (hA : 1 ≤ A) (hm : 1 ≤ m) :
    Nat.Coprime ((2 : Int) ^ A - (3 : Int) ^ m).natAbs 2
      ∧ Nat.Coprime ((2 : Int) ^ A - (3 : Int) ^ m).natAbs 3 := by
  set D : Int := (2 : Int) ^ A - (3 : Int) ^ m with hD
  have hnot2 : ¬ 2 ∣ D.natAbs := by
    intro hdvd
    have hdvdZ : (2 : Int) ∣ D := by
      rw [← Int.natCast_dvd_natCast] at hdvd
      exact dvd_trans hdvd (Int.natAbs_dvd.mpr dvd_rfl)
    have h2A : (2 : Int) ∣ (2 : Int) ^ A := by
      obtain ⟨k, rfl⟩ : ∃ k, A = k + 1 := ⟨A - 1, by omega⟩
      rw [pow_succ]
      exact dvd_mul_left (2 : Int) _
    have h3m : (2 : Int) ∣ (3 : Int) ^ m := by
      have : (2 : Int) ∣ (2 : Int) ^ A - D := dvd_sub h2A hdvdZ
      simpa [hD] using this
    have h3m' : 2 ∣ 3 ^ m := by exact_mod_cast h3m
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3m'
    norm_num at this
  have hnot3 : ¬ 3 ∣ D.natAbs := by
    intro hdvd
    have hdvdZ : (3 : Int) ∣ D := by
      rw [← Int.natCast_dvd_natCast] at hdvd
      exact dvd_trans hdvd (Int.natAbs_dvd.mpr dvd_rfl)
    have h3m : (3 : Int) ∣ (3 : Int) ^ m := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ]
      exact dvd_mul_left (3 : Int) _
    have h2A : (3 : Int) ∣ (2 : Int) ^ A := by
      have : (3 : Int) ∣ D + (3 : Int) ^ m := dvd_add hdvdZ h3m
      simpa [hD] using this
    have h2A' : 3 ∣ 2 ^ A := by exact_mod_cast h2A
    have hprime3 : Nat.Prime 3 := Nat.prime_three
    have := Nat.Prime.dvd_of_dvd_pow hprime3 h2A'
    norm_num at this
  constructor
  · exact ((Nat.prime_two.coprime_iff_not_dvd).mpr hnot2).symm
  · have hprime3 : Nat.Prime 3 := Nat.prime_three
    exact ((hprime3.coprime_iff_not_dvd).mpr hnot3).symm

/-- Abstract gcd step: if `2 ^ k * C' = 3 * C + D` and `|D|` is
coprime to `6`, then `gcd C' |D| = gcd C |D|`. -/
theorem gcd_eq_of_rotate_recurrence {C C' k : Nat} {D : Int}
    (h2 : Nat.Coprime D.natAbs 2) (h3 : Nat.Coprime D.natAbs 3)
    (heq : (2 : Int) ^ k * (C' : Int) = 3 * (C : Int) + D) :
    Nat.gcd C' D.natAbs = Nat.gcd C D.natAbs := by
  apply Nat.dvd_antisymm
  · -- gcd C' |D| ∣ C, hence ∣ gcd C |D|
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right C' D.natAbs)
    set g := Nat.gcd C' D.natAbs with hg
    have hgC' : g ∣ C' := Nat.gcd_dvd_left C' D.natAbs
    have hgD : g ∣ D.natAbs := Nat.gcd_dvd_right C' D.natAbs
    have hg3 : Nat.Coprime g 3 := h3.coprime_dvd_left hgD
    have hdvd : g ∣ 3 * C := by
      have hdvdZ : (g : Int) ∣ 3 * (C : Int) := by
        have h1 : (g : Int) ∣ (2 : Int) ^ k * (C' : Int) := by
          apply dvd_mul_of_dvd_right _ _
          exact_mod_cast hgC'
        have h2' : (g : Int) ∣ D := by
          rw [← Int.natCast_dvd_natCast] at hgD
          exact dvd_trans hgD (Int.natAbs_dvd.mpr dvd_rfl)
        have := dvd_sub h1 h2'
        rw [heq] at this
        simpa using this
      have : g ∣ 3 * C := by exact_mod_cast hdvdZ
      exact this
    exact hg3.dvd_of_dvd_mul_left hdvd
  · -- gcd C |D| ∣ C', hence ∣ gcd C' |D|
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right C D.natAbs)
    set g := Nat.gcd C D.natAbs with hg
    have hgC : g ∣ C := Nat.gcd_dvd_left C D.natAbs
    have hgD : g ∣ D.natAbs := Nat.gcd_dvd_right C D.natAbs
    have hg2 : Nat.Coprime g (2 ^ k) :=
      (h2.coprime_dvd_left hgD).pow_right k
    have hdvd : g ∣ 2 ^ k * C' := by
      have hdvdZ : (g : Int) ∣ (2 : Int) ^ k * (C' : Int) := by
        rw [heq]
        apply dvd_add
        · apply dvd_mul_of_dvd_right _ _
          exact_mod_cast hgC
        · rw [← Int.natCast_dvd_natCast] at hgD
          exact dvd_trans hgD (Int.natAbs_dvd.mpr dvd_rfl)
      have : g ∣ 2 ^ k * C' := by exact_mod_cast hdvdZ
      exact this
    exact hg2.dvd_of_dvd_mul_left hdvd

/-- Rotation invariance of `gcd (C r) |2 ^ A - 3 ^ m|`: all
coordinates of the rational solution have the same denominator in
lowest terms.  Assumes `a` is `m`-periodic, `m ≥ 1`, and every
exponent in one period is `≥ 1` (so `A ≥ 1`). -/
theorem gcd_cycleC_shift_periodic {a : Nat → Nat} {m : Nat}
    (hm : 1 ≤ m) (haper : ∀ i, a (i + m) = a i)
    (ha1 : ∀ i < m, 1 ≤ a i) (r : Nat) :
    Nat.gcd (cycleC (fun i => a (r + i)) m)
        ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m).natAbs
      = Nat.gcd (cycleC a m)
          ((2 : Int) ^ accelPrefix a m - (3 : Int) ^ m).natAbs := by
  have hA : 1 ≤ accelPrefix a m := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hpre : accelPrefix a (n + 1)
        = a 0 + accelPrefix (fun i => a (i + 1)) n := by
      simp only [accelPrefix]
      rw [sum_range_succ']
      omega
    have h0 := ha1 0 (by omega)
    omega
  obtain ⟨hcop2, hcop3⟩ :=
    coprime_natAbs_two_pow_sub_three_pow hA hm
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec := cycleC_rotate_one (fun i => a (r + i)) m hm
    rw [accelPrefix_shift_periodic haper r] at hrec
    have hshift : (fun i => (fun j => a (r + j)) (i + 1))
        = (fun i => a (r + 1 + i)) := by
      funext i
      show a (r + (i + 1)) = a (r + 1 + i)
      congr 1
      omega
    rw [hshift] at hrec
    have hstep := gcd_eq_of_rotate_recurrence hcop2 hcop3 hrec
    rw [hstep, ih]

/-- Sanity check: the `-5` cycle exponents `[1, 2]` have
`C 0 = 5`, `C 1 = 7`, `2 ^ A - 3 ^ m = -1`, and equal gcds. -/
theorem rotation_negCycle2 :
    cycleC (fun i => [1, 2].getD i 0) 2 = 5
      ∧ cycleC (fun i => [2, 1].getD i 0) 2 = 7 := by
  decide

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.cycleC_cons
#print axioms CollatzFormal.cycleC_rotate_one
#print axioms CollatzFormal.accelPrefix_shift_periodic
#print axioms CollatzFormal.cycle_equation_at
#print axioms CollatzFormal.coprime_natAbs_two_pow_sub_three_pow
#print axioms CollatzFormal.gcd_eq_of_rotate_recurrence
#print axioms CollatzFormal.gcd_cycleC_shift_periodic
