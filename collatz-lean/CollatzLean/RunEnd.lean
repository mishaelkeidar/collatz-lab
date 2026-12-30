/-
Track C, 29 December 2026 (extra session 4): the step that ends a
maximal run, building on `Runs.lean`.

For odd positive `x` with maximal run length `t`, write
`x + 1 = 2 ^ (t + 1) * u` with `u` odd (equivalent to
`2 ^ (t + 1) ∣ x + 1` but `2 ^ (t + 2) ∤ x + 1`; see
`exists_odd_cofactor_of_maximal` and
`not_dvd_pow_succ_of_odd_cofactor`).  Writing `p = accel^[t] x` for
the peak, `a = accelExp p` for the exponent of the ending step and
`q = accel^[t + 1] x`, the journal's formulas are:

* peak form: `p + 1 = 2 * 3 ^ t * u`, i.e. `p = 2 * 3 ^ t * u - 1`
  (`maximal_run_peak`, `maximal_run_peak_eq`);
* ending step: `a ≥ 2` and `2 ^ (a - 1) * q + 1 = 3 ^ (t + 1) * u`,
  the division-free form of `a = 1 + v2 (3 ^ (t + 1) * u - 1)` and
  `q = (3 ^ (t + 1) * u - 1) / 2 ^ (a - 1)`, stated without defining
  `v2` as an existence/uniqueness pair (`run_end_exists`,
  `run_end_unique`): there are `s ≥ 1` and odd `y` with
  `2 ^ s * y = 3 ^ (t + 1) * u - 1`, and any such pair has
  `a = s + 1`, `q = y`;
* descent criterion, in Nat-safe form (no truncated subtraction on
  the wrong side): `q < x` iff
  `3 ^ (t + 1) * u + (2 ^ (a - 1) - 1) < 2 ^ (t + a) * u`
  (`run_end_lt_iff`), with the equality case `run_end_eq_iff` and
  the corollaries: if `2 ^ (t + a) ≤ 3 ^ (t + 1)` then `x < q`
  (`run_end_gt_of_pow_le`), and if `3 ^ (t + 1) < 2 ^ (t + a)` then
  `q ≤ x` (`run_end_le_of_pow_gt`; the parity gap `x + 2 ≤ q` for
  odd `x < q` is what makes the non-strict conclusion work).

Imports: only `CollatzLean.Runs` (which imports specific Mathlib
modules, never all of Mathlib).  This is infrastructure about one
run and its ending step; it does not touch divergent orbits or the
`2 ^ 71` hypothesis, and it is not a proof of Collatz.
-/

import CollatzLean.Runs

namespace CollatzFormal

/-! ## Maximality in odd-cofactor form -/

/-- If `x + 1 = 2 ^ (t + 1) * u` with `u` odd, then
`2 ^ (t + 2) ∤ x + 1`: the run of length `t` is maximal. -/
theorem not_dvd_pow_succ_of_odd_cofactor {x t u : Nat}
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    ¬ 2 ^ (t + 2) ∣ x + 1 := by
  rintro ⟨k, hk⟩
  have h : 2 ^ (t + 1) * u = 2 ^ (t + 1) * (2 * k) := by
    calc 2 ^ (t + 1) * u = x + 1 := hxu.symm
      _ = 2 ^ (t + 2) * k := hk
      _ = 2 ^ (t + 1) * (2 * k) := by
            rw [show t + 2 = (t + 1) + 1 from rfl, Nat.pow_succ]; ring
  have hu : u = 2 * k :=
    Nat.mul_left_cancel (Nat.pow_pos (by omega)) h
  omega

/-- Conversely, maximality in divisibility form gives the odd
cofactor: if `2 ^ (t + 1) ∣ x + 1` but `2 ^ (t + 2) ∤ x + 1`, then
`x + 1 = 2 ^ (t + 1) * u` for some odd `u`. -/
theorem exists_odd_cofactor_of_maximal {x t : Nat}
    (hdvd : 2 ^ (t + 1) ∣ x + 1) (hmax : ¬ 2 ^ (t + 2) ∣ x + 1) :
    ∃ u : Nat, u % 2 = 1 ∧ x + 1 = 2 ^ (t + 1) * u := by
  obtain ⟨a, u, huodd, _hupos, hfact⟩ :=
    exists_pow_two_mul_odd (x + 1) (by omega)
  have ha : a = t + 1 := by
    apply le_antisymm
    · -- `a ≥ t + 2` would give `2 ^ (t + 2) ∣ x + 1`.
      by_contra hnot
      apply hmax
      refine ⟨2 ^ (a - (t + 2)) * u, ?_⟩
      calc x + 1 = 2 ^ a * u := hfact.symm
        _ = 2 ^ (t + 2) * (2 ^ (a - (t + 2)) * u) := by
              conv_lhs => rw [show a = (t + 2) + (a - (t + 2)) by omega,
                Nat.pow_add]
              ring
    · -- `a < t + 1` would make `u` even, via `2 ^ (t + 1) ∣ x + 1`.
      by_contra hnot
      obtain ⟨k, hk⟩ := hdvd
      have h : 2 ^ a * u = 2 ^ (t + 1) * k := hfact.trans hk
      rw [show t + 1 = a + (t - a + 1) by omega, Nat.pow_add] at h
      have hu : u = 2 ^ (t - a + 1) * k := by
        apply Nat.mul_left_cancel (Nat.pow_pos (show 0 < 2 by omega))
        calc 2 ^ a * u = 2 ^ a * 2 ^ (t - a + 1) * k := h
          _ = 2 ^ a * (2 ^ (t - a + 1) * k) := by ring
      obtain ⟨w, hw⟩ : ∃ w, u = 2 * w :=
        ⟨2 ^ (t - a) * k, by
          rw [hu, show t - a + 1 = (t - a) + 1 from rfl, Nat.pow_succ]
          ring⟩
      omega
  exact ⟨u, huodd, by rw [← hfact, ha]⟩

/-! ## Peak form -/

/-- Peak form of a maximal run: if `x + 1 = 2 ^ (t + 1) * u` with
`u` odd, then `accel^[t] x + 1 = 2 * 3 ^ t * u`. -/
theorem maximal_run_peak {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (_huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    accel^[t] x + 1 = 2 * 3 ^ t * u := by
  have hrun : ∀ i < t, accelExp (accel^[i] x) = 1 :=
    (accel_run_iff_dvd t x hxodd hxpos).mpr ⟨u, hxu⟩
  have hclosed := accel_run_closed_form hxodd hxpos t hrun
  have hfact : 3 ^ t * (x + 1) = 2 ^ t * (2 * 3 ^ t * u) := by
    rw [hxu, Nat.pow_succ]; ring
  have h : 2 ^ t * (accel^[t] x + 1) = 2 ^ t * (2 * 3 ^ t * u) := by
    rw [hclosed, hfact]
  exact Nat.mul_left_cancel (Nat.pow_pos (by omega)) h

/-- Peak form, solved for the peak: `accel^[t] x = 2 * 3 ^ t * u - 1`. -/
theorem maximal_run_peak_eq {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    accel^[t] x = 2 * 3 ^ t * u - 1 := by
  have h := maximal_run_peak hxodd hxpos huodd hxu
  omega

/-! ## The ending step -/

/-- The step ending a maximal run has exponent at least `2`
(odd-cofactor form of `accelExp_after_run_ge_two`). -/
theorem accelExp_after_maximal_run_ge_two {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    2 ≤ accelExp (accel^[t] x) := by
  have hrun : ∀ i < t, accelExp (accel^[i] x) = 1 :=
    (accel_run_iff_dvd t x hxodd hxpos).mpr ⟨u, hxu⟩
  exact accelExp_after_run_ge_two hxodd hxpos hrun
    (not_dvd_pow_succ_of_odd_cofactor huodd hxu)

/-- Auxiliary: `2 ≤ 2 ^ s` for `s ≥ 1`. -/
theorem two_le_pow_two_of_one_le {s : Nat} (hs : 1 ≤ s) : 2 ≤ 2 ^ s := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Nat.pow_succ]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  omega

/-- Key equations for the ending step, packaged for reuse:
with `a = accelExp (accel^[t] x)` and `q = accel^[t + 1] x`,
`2 ≤ a`, `2 ^ (a - 1) * q + 1 = 3 ^ (t + 1) * u` (the journal's
`q = (3 ^ (t + 1) * u - 1) / 2 ^ (a - 1)`, division-free), and
`2 ^ (a - 1) * x + 2 ^ (a - 1) = 2 ^ (t + a) * u`
(i.e. `2 ^ (a - 1) * (x + 1) = 2 ^ (t + a) * u`). -/
private theorem run_end_key {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    2 ≤ accelExp (accel^[t] x)
      ∧ 2 ^ (accelExp (accel^[t] x) - 1) * accel^[t + 1] x + 1
          = 3 ^ (t + 1) * u
      ∧ 2 ^ (accelExp (accel^[t] x) - 1) * x
          + 2 ^ (accelExp (accel^[t] x) - 1)
          = 2 ^ (t + accelExp (accel^[t] x)) * u := by
  set p := accel^[t] x with hp
  set a := accelExp p with ha_def
  have ha2 : 2 ≤ a := by
    rw [ha_def, hp]
    exact accelExp_after_maximal_run_ge_two hxodd hxpos huodd hxu
  have hoddpos := accel_iterate_odd_pos hxodd hxpos t
  have hspec : 1 ≤ a ∧ (accel p) % 2 = 1 ∧ 0 < accel p
      ∧ 2 ^ a * accel p = 3 * p + 1 := by
    rw [ha_def, hp]
    exact accel_spec hoddpos.1 hoddpos.2
  have hpeak : p + 1 = 2 * (3 ^ t * u) := by
    have h := maximal_run_peak hxodd hxpos huodd hxu
    rw [← hp] at h
    calc p + 1 = 2 * 3 ^ t * u := h
      _ = 2 * (3 ^ t * u) := by ring
  have hq : accel^[t + 1] x = accel p := by
    rw [Function.iterate_succ_apply', ← hp]
  have h3 : 3 ^ (t + 1) * u = 3 * (3 ^ t * u) := by
    rw [Nat.pow_succ]; ring
  have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
    nth_rewrite 1 [show a = (a - 1) + 1 by omega]
    rw [Nat.pow_succ]
  have hstep : 2 * (2 ^ (a - 1) * accel^[t + 1] x) = 3 * p + 1 := by
    calc 2 * (2 ^ (a - 1) * accel^[t + 1] x)
        = 2 ^ a * accel p := by rw [hq, h2a]; ring
      _ = 3 * p + 1 := hspec.2.2.2
  refine ⟨ha2, ?_, ?_⟩
  · rw [h3]
    omega
  · calc 2 ^ (a - 1) * x + 2 ^ (a - 1)
        = 2 ^ (a - 1) * (x + 1) := by ring
      _ = 2 ^ (a - 1) * (2 ^ (t + 1) * u) := by rw [hxu]
      _ = 2 ^ (t + a) * u := by
            rw [show t + a = (a - 1) + (t + 1) by omega, Nat.pow_add]
            ring

/-- The ending step in division-free form:
`2 ^ (a - 1) * accel^[t + 1] x + 1 = 3 ^ (t + 1) * u` where
`a = accelExp (accel^[t] x)`. -/
theorem run_end_step_add_one_eq {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    2 ^ (accelExp (accel^[t] x) - 1) * accel^[t + 1] x + 1
      = 3 ^ (t + 1) * u :=
  (run_end_key hxodd hxpos huodd hxu).2.1

/-- Existence form of `a = 1 + v2 (3 ^ (t + 1) * u - 1)`:
there exist `s ≥ 1` and odd positive `y` with
`2 ^ s * y = 3 ^ (t + 1) * u - 1`, and the ending step has
exponent `s + 1` and lands on `y`. -/
theorem run_end_exists {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    ∃ s y : Nat, 1 ≤ s ∧ y % 2 = 1 ∧ 0 < y
      ∧ 2 ^ s * y = 3 ^ (t + 1) * u - 1
      ∧ accelExp (accel^[t] x) = s + 1
      ∧ accel^[t + 1] x = y := by
  obtain ⟨ha2, hE1, _hE2⟩ := run_end_key hxodd hxpos huodd hxu
  have hqoddpos := accel_iterate_odd_pos hxodd hxpos (t + 1)
  exact ⟨accelExp (accel^[t] x) - 1, accel^[t + 1] x,
    by omega, hqoddpos.1, hqoddpos.2, by omega, by omega, rfl⟩

/-- Uniqueness form: any `s ≥ 1` and odd `y` with
`2 ^ s * y = 3 ^ (t + 1) * u - 1` must be the ending step's data:
`accelExp (accel^[t] x) = s + 1` and `accel^[t + 1] x = y`.
Together with `run_end_exists` this pins down `s = v2 (3 ^ (t + 1) * u - 1)`
without defining `v2`. -/
theorem run_end_unique {x t u s y : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u)
    (_hs : 1 ≤ s) (hy : y % 2 = 1)
    (h : 2 ^ s * y = 3 ^ (t + 1) * u - 1) :
    accelExp (accel^[t] x) = s + 1 ∧ accel^[t + 1] x = y := by
  have hoddpos := accel_iterate_odd_pos hxodd hxpos t
  have hpeak : accel^[t] x + 1 = 2 * (3 ^ t * u) := by
    have hpeak0 := maximal_run_peak hxodd hxpos huodd hxu
    calc accel^[t] x + 1 = 2 * 3 ^ t * u := hpeak0
      _ = 2 * (3 ^ t * u) := by ring
  have h3 : 3 ^ (t + 1) * u = 3 * (3 ^ t * u) := by
    rw [Nat.pow_succ]; ring
  have hu1 : 1 ≤ u := by omega
  have hCpos : 1 ≤ 3 ^ (t + 1) * u :=
    Nat.mul_pos (Nat.pow_pos (by omega)) hu1
  have hstep : 2 ^ (s + 1) * y = 3 * accel^[t] x + 1 := by
    rw [Nat.pow_succ]
    have heq : (2 ^ s * 2) * y = 2 * (2 ^ s * y) := by ring
    rw [heq]
    omega
  obtain ⟨h1, h2⟩ := accel_unique hoddpos.1 hoddpos.2 hy hstep
  refine ⟨h1.symm, ?_⟩
  rw [Function.iterate_succ_apply']
  exact h2.symm

/-! ## Descent criterion -/

/-- Exact descent criterion for the ending step, Nat-safe form of
the journal's `(2 ^ (t + a) - 3 ^ (t + 1)) * u > 2 ^ (a - 1) - 1`:
with `a = accelExp (accel^[t] x)`, the orbit drops below its start
after the ending step iff
`3 ^ (t + 1) * u + (2 ^ (a - 1) - 1) < 2 ^ (t + a) * u`. -/
theorem run_end_lt_iff {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    accel^[t + 1] x < x
      ↔ 3 ^ (t + 1) * u
          + (2 ^ (accelExp (accel^[t] x) - 1) - 1)
          < 2 ^ (t + accelExp (accel^[t] x)) * u := by
  obtain ⟨ha2, hE1, hE2⟩ := run_end_key hxodd hxpos huodd hxu
  have hS : 2 ≤ 2 ^ (accelExp (accel^[t] x) - 1) :=
    two_le_pow_two_of_one_le (by omega)
  set a := accelExp (accel^[t] x) with _ha_def
  set q := accel^[t + 1] x with _hq_def
  set S := 2 ^ (a - 1) with _hS_def
  constructor
  · intro hlt
    have hmul : S * (q + 1) ≤ S * x :=
      Nat.mul_le_mul (le_refl S) (by omega)
    have hdist : S * (q + 1) = S * q + S := by ring
    rw [hdist] at hmul
    omega
  · intro hcrit
    by_contra hnot
    have hmul : S * x ≤ S * q :=
      Nat.mul_le_mul (le_refl S) (by omega)
    omega

/-- Equality case of the criterion: the ending step returns exactly
to the start (a cycle of `t` rises and one drop) iff
`3 ^ (t + 1) * u + (2 ^ (a - 1) - 1) = 2 ^ (t + a) * u`. -/
theorem run_end_eq_iff {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u) :
    accel^[t + 1] x = x
      ↔ 3 ^ (t + 1) * u
          + (2 ^ (accelExp (accel^[t] x) - 1) - 1)
          = 2 ^ (t + accelExp (accel^[t] x)) * u := by
  obtain ⟨ha2, hE1, hE2⟩ := run_end_key hxodd hxpos huodd hxu
  have hS : 2 ≤ 2 ^ (accelExp (accel^[t] x) - 1) :=
    two_le_pow_two_of_one_le (by omega)
  set a := accelExp (accel^[t] x) with _ha_def
  set q := accel^[t + 1] x with _hq_def
  set S := 2 ^ (a - 1) with _hS_def
  constructor
  · intro heq
    rw [heq] at hE1
    omega
  · intro hcrit
    have hmul : S * q = S * x := by omega
    exact Nat.mul_left_cancel (by omega) hmul

/-- If `2 ^ (t + a) ≤ 3 ^ (t + 1)` then the ending step lands
strictly above the start: no descent. -/
theorem run_end_gt_of_pow_le {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u)
    (hpow : 2 ^ (t + accelExp (accel^[t] x)) ≤ 3 ^ (t + 1)) :
    x < accel^[t + 1] x := by
  obtain ⟨ha2, _hE1, _hE2⟩ := run_end_key hxodd hxpos huodd hxu
  have hS : 2 ≤ 2 ^ (accelExp (accel^[t] x) - 1) :=
    two_le_pow_two_of_one_le (by omega)
  have hmul : 2 ^ (t + accelExp (accel^[t] x)) * u
      ≤ 3 ^ (t + 1) * u :=
    Nat.mul_le_mul hpow (le_refl u)
  by_contra hnot
  rcases Nat.lt_or_eq_of_le (show accel^[t + 1] x ≤ x by omega) with
    hlt | heq
  · have hcrit := (run_end_lt_iff hxodd hxpos huodd hxu).mp hlt
    omega
  · have hcrit := (run_end_eq_iff hxodd hxpos huodd hxu).mp heq
    omega

/-- If `3 ^ (t + 1) < 2 ^ (t + a)` then the ending step lands at or
below the start.  (Non-strict: equality is the cycle case, e.g.
`x = 1`, `t = 0`, `a = 2`.  The proof uses the parity gap: odd
`x < q` would force `x + 2 ≤ q`.) -/
theorem run_end_le_of_pow_gt {x t u : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x)
    (huodd : u % 2 = 1) (hxu : x + 1 = 2 ^ (t + 1) * u)
    (hpow : 3 ^ (t + 1) < 2 ^ (t + accelExp (accel^[t] x))) :
    accel^[t + 1] x ≤ x := by
  obtain ⟨ha2, hE1, hE2⟩ := run_end_key hxodd hxpos huodd hxu
  have hS : 2 ≤ 2 ^ (accelExp (accel^[t] x) - 1) :=
    two_le_pow_two_of_one_le (by omega)
  have hu1 : 1 ≤ u := by omega
  have hqodd : (accel^[t + 1] x) % 2 = 1 :=
    (accel_iterate_odd_pos hxodd hxpos (t + 1)).1
  by_contra hnot
  have hgap : x + 2 ≤ accel^[t + 1] x := by omega
  have hmul : 2 ^ (accelExp (accel^[t] x) - 1) * (x + 2)
      ≤ 2 ^ (accelExp (accel^[t] x) - 1) * accel^[t + 1] x :=
    Nat.mul_le_mul (le_refl _) hgap
  have hdist : 2 ^ (accelExp (accel^[t] x) - 1) * (x + 2)
      = 2 ^ (accelExp (accel^[t] x) - 1) * x
        + 2 * 2 ^ (accelExp (accel^[t] x) - 1) := by ring
  rw [hdist] at hmul
  have hcoeff : 3 ^ (t + 1) * u + u
      ≤ 2 ^ (t + accelExp (accel^[t] x)) * u := by
    have h1 : (3 ^ (t + 1) + 1) * u
        ≤ 2 ^ (t + accelExp (accel^[t] x)) * u :=
      Nat.mul_le_mul (by omega) (le_refl u)
    have h2 : (3 ^ (t + 1) + 1) * u = 3 ^ (t + 1) * u + u := by ring
    rw [h2] at h1
    exact h1
  omega

/-! ## Concrete sanity examples

`x = 7` (`t = 2`, `u = 1`): peak `17`, ending exponent `a = 2`,
lands on `13 > 7` (no descent; `2 ^ (2 + 2) = 16 ≤ 27 = 3 ^ 3`).
`x = 1` (`t = 0`, `u = 1`): the equality/cycle case, `a = 2`,
lands back on `1`.
`x = 15` (`t = 3`, `u = 1`): peak `53`, `a = 5`, lands on `5 < 15`
(strict descent; criterion `81 + 15 = 96 < 256 = 2 ^ 8`). -/

theorem seven_run_end :
    accel^[2] 7 + 1 = 2 * 3 ^ 2 * 1
      ∧ accelExp (accel^[2] 7) = 2
      ∧ accel^[2 + 1] 7 = 13
      ∧ 7 < accel^[2 + 1] 7 := by
  have hpeak := maximal_run_peak (x := 7) (t := 2) (u := 1)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha, hq⟩ := run_end_unique (x := 7) (t := 2) (u := 1)
    (s := 1) (y := 13)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hgt := run_end_gt_of_pow_le (x := 7) (t := 2) (u := 1)
    (by decide) (by decide) (by decide) (by decide) (by rw [ha]; decide)
  exact ⟨hpeak, ha, hq, hgt⟩

theorem one_run_end :
    accel^[0] 1 + 1 = 2 * 3 ^ 0 * 1
      ∧ accelExp (accel^[0] 1) = 2
      ∧ accel^[0 + 1] 1 = 1
      ∧ accel^[0 + 1] 1 ≤ 1 := by
  have hpeak := maximal_run_peak (x := 1) (t := 0) (u := 1)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha, hq⟩ := run_end_unique (x := 1) (t := 0) (u := 1)
    (s := 1) (y := 1)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hle := run_end_le_of_pow_gt (x := 1) (t := 0) (u := 1)
    (by decide) (by decide) (by decide) (by decide) (by rw [ha]; decide)
  exact ⟨hpeak, ha, hq, hle⟩

theorem fifteen_run_end :
    accel^[3] 15 + 1 = 2 * 3 ^ 3 * 1
      ∧ accelExp (accel^[3] 15) = 5
      ∧ accel^[3 + 1] 15 = 5
      ∧ accel^[3 + 1] 15 < 15 := by
  have hpeak := maximal_run_peak (x := 15) (t := 3) (u := 1)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha, hq⟩ := run_end_unique (x := 15) (t := 3) (u := 1)
    (s := 4) (y := 5)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hlt := (run_end_lt_iff (x := 15) (t := 3) (u := 1)
    (by decide) (by decide) (by decide) (by decide)).mpr
    (by rw [ha]; decide)
  exact ⟨hpeak, ha, hq, hlt⟩

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.not_dvd_pow_succ_of_odd_cofactor
#print axioms CollatzFormal.exists_odd_cofactor_of_maximal
#print axioms CollatzFormal.maximal_run_peak
#print axioms CollatzFormal.maximal_run_peak_eq
#print axioms CollatzFormal.accelExp_after_maximal_run_ge_two
#print axioms CollatzFormal.run_end_step_add_one_eq
#print axioms CollatzFormal.run_end_exists
#print axioms CollatzFormal.run_end_unique
#print axioms CollatzFormal.run_end_lt_iff
#print axioms CollatzFormal.run_end_eq_iff
#print axioms CollatzFormal.run_end_gt_of_pow_le
#print axioms CollatzFormal.run_end_le_of_pow_gt
#print axioms CollatzFormal.seven_run_end
#print axioms CollatzFormal.one_run_end
#print axioms CollatzFormal.fifteen_run_end
