/-
Track C, 29 December 2026 (20:00 scheduled session): formalization of
Hercher's Lemma 9 (the merging predecessor, arXiv:2201.00406 §2, as
reproved on paper in `trackA_2026-12-29_1400.md` §1) and of the affine
identity `16 * n (i+1) = 27 * n i + 19` for the tight case
`k i = 3`, `ell i = 1` (ibid. §2), translated to the accelerated map
`accel` / `accelExp` of `Connection.lean` / `Runs.lean` / `RunEnd.lean`.

Translation dictionary.  A Hercher block starting at an odd local
minimum `x` with `k ≥ 1` odd steps and `ell ≥ 1` even steps under the
shortcut map `C` (`shortcutStep` below: `C n = (3n+1)/2` for odd `n`,
`n/2` for even `n`) is, in `accel` terms, a maximal run of length
`k - 1` (the first `k - 1` accelerated steps have exponent `1`)
followed by a terminating step of exponent `ell + 1`.  Writing
`x + 1 = 2^k * a` with `a` odd (Lemma 8 in the paper proof; maximality
of the run), the peak is `accel^[k-1] x` with
`accel^[k-1] x + 1 = 2 * 3^(k-1) * a` (`maximal_run_peak`), and
`ell ≥ 2` iff the terminating exponent is at least `3` iff
`4 ∣ a * 3^k - 1` (`accelExp_peak_ge_three_iff`).

What is proved here, with no `sorry` and only the standard axioms:

* `shortcut_iterate_add_one` (Lemma 8, division-free form):
  `x + 1 = 2^k * a` implies `C^[j] x + 1 = a * 2^(k-j) * 3^j` for
  `j ≤ k`.  No oddness of `a` is needed.
* `hercher_lemma9` (Lemma 9, exact form): if additionally
  `4 ∣ a * 3^k - 1` (i.e. `ell ≥ 2`), then the merging predecessor
  `(x - 1) / 2` is positive and the two shortcut orbits merge at the
  common value `w = (a * 3^k - 1) / 4`:
  `C^[k+2] x = w = C^[k+1] ((x - 1) / 2)`.  The proof follows the
  parity-free paper proof: the condition is exactly
  `a * 3^k ≡ 1 (mod 4)`, which forces `a * 3^(k-1) ≡ 3 (mod 4)`.
* `accel_iterate_merge_predecessor` (Lemma 9 in `accel` terms,
  `k ≥ 2`): the predecessor `(x - 1) / 2` is odd positive, its own
  terminating exponent is exactly `2`, and the accelerated orbits
  merge synchronously: `accel^[k] ((x - 1) / 2) = accel^[k] x`.
  For `k = 1` the predecessor `(x - 1) / 2` is even, so it has no
  `accel` orbit; `accel_merge_predecessor_k_eq_one` gives the
  corresponding statement for its odd half `(x - 1) / 4`:
  `accel ((x - 1) / 4) = accel x`.
* `affine_identity_k_eq_three` and `affine_identity_of_run` (tight
  case): if `x + 1 = 8 * a` and the terminating exponent is `2`
  (`ell = 1`), then `16 * accel^[3] x = 27 * x + 19` and
  `2 * accel^[3] x + 1 = 27 * a`.  Here `accel^[3] x` is the next
  block minimum `n (i+1)`.
* Pointwise (H5)/(H6)-shaped corollaries, in `Nat` and in `ℝ`:
  if the merging predecessor of a block minimum (resp. of the next
  block minimum in the tight case) exceeds `X0`, then
  `2 * X0 + 3 ≤ x` (resp. `32 * X0 + 29 ≤ 27 * x`, i.e.
  `(32/27) * X0 < x`), matching hypotheses (H5) and (H6) of the
  abstract segment bound in `SegmentBound.lean`.

What is NOT proved here (the remaining connection to
(H0)–(H6) / `CycleBlocks.lean`, stated precisely):

* That the merging predecessor exceeds `X0`.  On paper this uses the
  cited verification (every positive integer `≤ X0` reaches the
  trivial cycle) plus nontriviality of the cycle: the predecessor's
  orbit merges into the cycle, so it cannot reach `1`.  The
  verification itself is a cited input (here `X0 = 2^71`), and the
  "merges into a periodic orbit, hence does not reach `1` unless the
  orbit is trivial" step is not formalized in this file.
* That the blocks produced by `cycle_blocks_exist` in
  `CycleBlocks.lean` yield sequences `n k ell T` satisfying
  (H0)–(H6) for `hercher_segment_bound`.  In particular
  `cycle_blocks_exist` does not expose `ell`, the terminating
  exponent `ell + 1`, maximality (`a` odd, i.e. `2^(k+1) ∤ n + 1`;
  only `2^k ∣ n + 1` is stated), the sharp reciprocal bound (H3), or
  the growth bound (H4); and its blocks are indexed modulo the number
  of blocks rather than as an extended periodic sequence.  The
  pointwise results above are exactly the per-block inputs (H5)/(H6)
  need once `ell i ≥ 2` is read as "terminating exponent `≥ 3`" and
  the predecessor bound is supplied.

Imports: only `CollatzLean.RunEnd` (hence `Runs` and `Connection`)
and two specific Mathlib modules for the real corollaries; never all
of Mathlib.  This is one link of the cycle-bound chain; it is not a
proof of the Collatz conjecture and says nothing about divergent
orbits.
-/

import CollatzLean.RunEnd
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CollatzFormal

/-! ## The shortcut map `C` -/

/-- Hercher's shortcut map: `C n = (3n + 1) / 2` for odd `n`,
`n / 2` for even `n`. -/
def shortcutStep (n : Nat) : Nat :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

theorem shortcutStep_of_odd {n : Nat} (h : n % 2 = 1) :
    shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, h]

theorem shortcutStep_of_even {n : Nat} (h : n % 2 = 0) :
    shortcutStep n = n / 2 := by
  simp [shortcutStep, show n % 2 ≠ 1 by omega]


/-- `b^k = b * b^(k-1)` for `k ≥ 1` (avoids rewriting `k` inside
`k - 1`). -/
theorem pow_pred_mul {b k : Nat} (hk : 1 ≤ k) : b ^ k = b * b ^ (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; ring

/-! ## Lemma 8: closed form along a block -/

/-- Lemma 8 (division-free form): if `x + 1 = 2^k * a` then for every
`j ≤ k`, `C^[j] x + 1 = a * 2^(k-j) * 3^j`.  In particular the first
`k` shortcut values `x, C x, …, C^[k-1] x` are odd (their `+1` is
even), and `C^[k] x + 1 = a * 3^k`.  Oddness of `a` is not needed. -/
theorem shortcut_iterate_add_one {x a k : Nat} (hx : x + 1 = 2 ^ k * a) :
    ∀ j ≤ k, shortcutStep^[j] x + 1 = a * 2 ^ (k - j) * 3 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero, pow_zero,
      mul_one]
    rw [hx]; ring
  | succ j ih =>
    intro hjk
    have hform := ih (by omega)
    -- `m = a * 2^(k-j-1) * 3^j`: then `C^[j] x + 1 = 2 * m` (so
    -- `C^[j] x` is odd) and the target value `+1` is `3 * m`.
    set m := a * 2 ^ (k - j - 1) * 3 ^ j with hm
    have h1 : shortcutStep^[j] x + 1 = 2 * m := by
      rw [hform, hm, pow_pred_mul (b := 2) (k := k - j) (by omega)]
      ring
    have hyodd : (shortcutStep^[j] x) % 2 = 1 := by omega
    have hstep : 2 * shortcutStep^[j + 1] x
        = 3 * shortcutStep^[j] x + 1 := by
      rw [Function.iterate_succ_apply', shortcutStep_of_odd hyodd]
      omega
    have h2 : a * 2 ^ (k - (j + 1)) * 3 ^ (j + 1) = 3 * m := by
      rw [hm, show k - (j + 1) = k - j - 1 by omega, pow_succ]
      ring
    omega

/-! ## Lemma 9: the merging predecessor -/

/-- Hercher's Lemma 9, exact form.  Let `x + 1 = 2^k * a` with
`k ≥ 1` (a block with `k` odd steps) and `4 ∣ a * 3^k - 1`
(equivalently `ell ≥ 2`, see `accelExp_peak_ge_three_iff`).  Then
the merging predecessor `(x - 1) / 2` is positive and the shortcut
orbits of `x` and of `(x - 1) / 2` merge at the common value
`w = (a * 3^k - 1) / 4`, where `a * 3^k = 4 * w + 1`:
`C^[k+2] x = w` and `C^[k+1] ((x - 1) / 2) = w`. -/
theorem hercher_lemma9 {x a k : Nat} (hk : 1 ≤ k)
    (hx : x + 1 = 2 ^ k * a) (hℓ : 4 ∣ a * 3 ^ k - 1) :
    ∃ w, a * 3 ^ k = 4 * w + 1 ∧ 1 ≤ (x - 1) / 2 ∧
      shortcutStep^[k + 2] x = w ∧
      shortcutStep^[k + 1] ((x - 1) / 2) = w ∧
      w = (a * 3 ^ k - 1) / 4 := by
  obtain ⟨w, hw⟩ := hℓ
  have ha_pos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    subst ha0
    simp at hx
  have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by omega)
  have ha3 : 1 ≤ a * 3 ^ k := Nat.mul_pos ha_pos h3k_pos
  have haw : a * 3 ^ k = 4 * w + 1 := by omega
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow_pred_mul hk
  have hxodd : x % 2 = 1 := by
    have hxx : x + 1 = 2 * (2 ^ (k - 1) * a) := by rw [hx, h2k]; ring
    omega
  -- `x ≥ 3`, so the predecessor `(x - 1) / 2` is positive: for
  -- `k = 1` the condition `3 * a = 4 * w + 1` excludes `a = 1`
  -- (i.e. `x = 1`); for `k ≥ 2` already `x + 1 = 2^k * a ≥ 4`.
  have hxge : 3 ≤ x := by
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      subst hk1'
      simp only [pow_one] at hx haw
      omega
    · have h4 : 4 ≤ 2 ^ k := by
        rw [show k = (k - 2) + 2 by omega, pow_add]
        have hpos : 0 < 2 ^ (k - 2) := Nat.pow_pos (by omega)
        omega
      have h4a : 4 ≤ 2 ^ k * a := by
        calc (4 : Nat) ≤ 2 ^ k := h4
          _ = 2 ^ k * 1 := by ring
          _ ≤ 2 ^ k * a := Nat.mul_le_mul_left _ ha_pos
      omega
  -- The `x` side: `C^[k] x = 4 * w`, then two halvings.
  have hCk : shortcutStep^[k] x = 4 * w := by
    have h := shortcut_iterate_add_one hx k le_rfl
    rw [Nat.sub_self] at h
    simp only [pow_zero, mul_one] at h
    omega
  have hCk1 : shortcutStep^[k + 1] x = 2 * w := by
    rw [Function.iterate_succ_apply', hCk,
      shortcutStep_of_even (by omega)]
    omega
  have hCk2 : shortcutStep^[k + 2] x = w := by
    rw [show k + 2 = (k + 1) + 1 from rfl, Function.iterate_succ_apply',
      hCk1, shortcutStep_of_even (by omega)]
    omega
  -- The predecessor side: `x' = (x - 1) / 2` satisfies
  -- `x' + 1 = 2^(k-1) * a`, so `C^[k-1] x' + 1 = a * 3^(k-1)`,
  -- and `a * 3^k = 3 * (a * 3^(k-1)) ≡ 1 (mod 4)` forces
  -- `a * 3^(k-1) = 4 * m + 3` for some `m`.
  set x' := (x - 1) / 2 with hx'
  have hx'add : x' + 1 = 2 ^ (k - 1) * a := by
    have hxx : x + 1 = 2 * (2 ^ (k - 1) * a) := by rw [hx, h2k]; ring
    omega
  have hform' := shortcut_iterate_add_one hx'add (k - 1) le_rfl
  rw [Nat.sub_self] at hform'
  simp only [pow_zero, mul_one] at hform'
  have hb : 3 * (a * 3 ^ (k - 1)) = a * 3 ^ k := by
    rw [pow_pred_mul (b := 3) hk]; ring
  obtain ⟨m, hm⟩ : ∃ m, a * 3 ^ (k - 1) = 4 * m + 3 :=
    ⟨(a * 3 ^ (k - 1)) / 4, by omega⟩
  have hy : shortcutStep^[k - 1] x' = 4 * m + 2 := by omega
  have hCk' : shortcutStep^[k] x' = 2 * m + 1 := by
    rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply', hy,
      shortcutStep_of_even (by omega)]
    omega
  have hCk1' : shortcutStep^[k + 1] x' = w := by
    rw [Function.iterate_succ_apply', hCk',
      shortcutStep_of_odd (by omega)]
    omega
  exact ⟨w, haw, by omega, hCk2, hCk1', by omega⟩

/-! ## Translation to `accel` / `accelExp`: the terminating exponent -/

/-- Common setup for a maximal block: `x + 1 = 2^k * a` with `a` odd
and `k ≥ 1` gives `x` odd positive, the peak `accel^[k-1] x` odd
positive with `accel^[k-1] x + 1 = 2 * 3^(k-1) * a`, and terminating
exponent at least `2` (i.e. `ell ≥ 1`). -/
theorem hercher_peak_setup {x a k : Nat} (hk : 1 ≤ k)
    (hx : x + 1 = 2 ^ k * a) (ha : a % 2 = 1) :
    x % 2 = 1 ∧ 0 < x ∧ (accel^[k - 1] x) % 2 = 1 ∧
      0 < accel^[k - 1] x ∧ accel^[k - 1] x + 1 = 2 * 3 ^ (k - 1) * a ∧
      2 ≤ accelExp (accel^[k - 1] x) := by
  have ha_pos : 0 < a := by omega
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow_pred_mul hk
  have hxodd : x % 2 = 1 := by
    have hxx : x + 1 = 2 * (2 ^ (k - 1) * a) := by rw [hx, h2k]; ring
    omega
  have hxpos : 0 < x := by
    have hpos : 0 < 2 ^ k * a :=
      Nat.mul_pos (Nat.pow_pos (by omega)) ha_pos
    omega
  have hxu : x + 1 = 2 ^ (k - 1 + 1) * a := by
    rw [show k - 1 + 1 = k by omega]; exact hx
  obtain ⟨hpodd, hppos⟩ := accel_iterate_odd_pos hxodd hxpos (k - 1)
  exact ⟨hxodd, hxpos, hpodd, hppos,
    maximal_run_peak (t := k - 1) (u := a) hxodd hxpos ha hxu,
    accelExp_after_maximal_run_ge_two (t := k - 1) (u := a)
      hxodd hxpos ha hxu⟩

/-- The condition `ell ≥ 2` in `accel` terms: for a maximal block
`x + 1 = 2^k * a` (`a` odd, `k ≥ 1`), the terminating exponent
`accelExp (accel^[k-1] x)` (which equals `ell + 1`) is at least `3`
iff `4 ∣ a * 3^k - 1`, the hypothesis of `hercher_lemma9`. -/
theorem accelExp_peak_ge_three_iff {x a k : Nat} (hk : 1 ≤ k)
    (hx : x + 1 = 2 ^ k * a) (ha : a % 2 = 1) :
    3 ≤ accelExp (accel^[k - 1] x) ↔ 4 ∣ a * 3 ^ k - 1 := by
  obtain ⟨-, -, hpodd, hppos, hpeak, hge2⟩ := hercher_peak_setup hk hx ha
  obtain ⟨-, hqodd, -, hstep⟩ := accel_spec hpodd hppos
  -- `3 * peak + 1 = 2 * (a * 3^k - 1)`.
  have hb : 3 * (a * 3 ^ (k - 1)) = a * 3 ^ k := by
    rw [pow_pred_mul (b := 3) hk]; ring
  have heq : 2 * 3 ^ (k - 1) * a = 2 * (a * 3 ^ (k - 1)) := by ring
  have h3p : 3 * accel^[k - 1] x + 1 = 2 * (a * 3 ^ k - 1) := by omega
  constructor
  · intro hA
    refine ⟨2 ^ (accelExp (accel^[k - 1] x) - 3) * accel (accel^[k - 1] x),
      ?_⟩
    have hpow : 2 ^ accelExp (accel^[k - 1] x)
        = 8 * 2 ^ (accelExp (accel^[k - 1] x) - 3) := by
      obtain ⟨d, hd⟩ : ∃ d, accelExp (accel^[k - 1] x) = d + 3 :=
        ⟨accelExp (accel^[k - 1] x) - 3, by omega⟩
      rw [hd, Nat.add_sub_cancel, pow_add]
      ring
    have heq2 : 2 ^ accelExp (accel^[k - 1] x) * accel (accel^[k - 1] x)
        = 8 * (2 ^ (accelExp (accel^[k - 1] x) - 3)
            * accel (accel^[k - 1] x)) := by
      rw [hpow]; ring
    omega
  · intro hdvd
    obtain ⟨w, hw⟩ := hdvd
    by_contra hlt
    have hA2 : accelExp (accel^[k - 1] x) = 2 := by omega
    rw [hA2] at hstep
    have heq2 : (2 : Nat) ^ 2 * accel (accel^[k - 1] x)
        = 4 * accel (accel^[k - 1] x) := by ring
    omega

/-- The condition `ell = 1` in `accel` terms: the terminating
exponent equals `2` iff `4 ∤ a * 3^k - 1`. -/
theorem accelExp_peak_eq_two_iff {x a k : Nat} (hk : 1 ≤ k)
    (hx : x + 1 = 2 ^ k * a) (ha : a % 2 = 1) :
    accelExp (accel^[k - 1] x) = 2 ↔ ¬ 4 ∣ a * 3 ^ k - 1 := by
  have hge2 := (hercher_peak_setup hk hx ha).2.2.2.2.2
  have hiff := accelExp_peak_ge_three_iff hk hx ha
  omega

/-! ## Lemma 9 in `accel` terms: synchronous merge -/

/-- Lemma 9 translated to the accelerated map, case `k ≥ 2`: for a
maximal block `x + 1 = 2^k * a` (`a` odd) with `4 ∣ a * 3^k - 1`
(i.e. `ell ≥ 2`), the merging predecessor `(x - 1) / 2` is odd
positive, its own terminating exponent is exactly `2`, and the
accelerated orbits merge synchronously after `k` steps:
`accel^[k] ((x - 1) / 2) = accel^[k] x`. -/
theorem accel_iterate_merge_predecessor {x a k : Nat} (hk : 2 ≤ k)
    (hx : x + 1 = 2 ^ k * a) (ha : a % 2 = 1)
    (hℓ : 4 ∣ a * 3 ^ k - 1) :
    ((x - 1) / 2) % 2 = 1 ∧ 0 < (x - 1) / 2 ∧
      accelExp (accel^[k - 2] ((x - 1) / 2)) = 2 ∧
      accel^[k] ((x - 1) / 2) = accel^[k] x := by
  obtain ⟨hxodd, hxpos, hpodd, hppos, hpeak, -⟩ :=
    hercher_peak_setup (by omega) hx ha
  obtain ⟨w, hw⟩ := hℓ
  have ha3 : 1 ≤ a * 3 ^ k :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have haw : a * 3 ^ k = 4 * w + 1 := by omega
  have hb : 3 * (a * 3 ^ (k - 1)) = a * 3 ^ k := by
    rw [pow_pred_mul (b := 3) (k := k) (by omega)]; ring
  obtain ⟨m, hm⟩ : ∃ m, a * 3 ^ (k - 1) = 4 * m + 3 :=
    ⟨(a * 3 ^ (k - 1)) / 4, by omega⟩
  -- The predecessor `x' = (x - 1) / 2`, with `x' + 1 = 2^(k-1) * a`.
  set x' := (x - 1) / 2 with hx'
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow_pred_mul (by omega)
  have hx'add : x' + 1 = 2 ^ (k - 1) * a := by
    have hxx : x + 1 = 2 * (2 ^ (k - 1) * a) := by rw [hx, h2k]; ring
    omega
  have hx'odd : x' % 2 = 1 := by
    have h2k1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
    have hxx : x' + 1 = 2 * (2 ^ (k - 2) * a) := by
      rw [hx'add, h2k1]; ring
    omega
  have hx'pos : 0 < x' := by omega
  -- Peak of the predecessor: `p' = accel^[k-2] x'`,
  -- `p' + 1 = 2 * 3^(k-2) * a`.  Its terminating step has exponent
  -- exactly `2` and lands on `2 * m + 1 = (a * 3^(k-1) - 1) / 2`,
  -- because `a * 3^(k-1) = 4 * m + 3`.
  obtain ⟨hp'odd, hp'pos⟩ := accel_iterate_odd_pos hx'odd hx'pos (k - 2)
  have hpeak' : accel^[k - 2] x' + 1 = 2 * 3 ^ (k - 2) * a :=
    maximal_run_peak (t := k - 2) (u := a) hx'odd hx'pos ha (by
      rw [show k - 2 + 1 = k - 1 by omega]; exact hx'add)
  have hb2 : 3 * (a * 3 ^ (k - 2)) = a * 3 ^ (k - 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
  have heq' : 2 * 3 ^ (k - 2) * a = 2 * (a * 3 ^ (k - 2)) := by ring
  have huniq' := accel_unique hp'odd hp'pos (a := 2) (y := 2 * m + 1)
    (by omega) (by
      have heq2 : (2 : Nat) ^ 2 * (2 * m + 1) = 8 * m + 4 := by ring
      omega)
  have hmid : accel^[k - 1] x' = 2 * m + 1 := by
    rw [show k - 1 = (k - 2) + 1 by omega, Function.iterate_succ_apply']
    exact huniq'.2.symm
  -- One more accelerated step from `2 * m + 1` lands on
  -- `accel (accel^[k-1] x)`: both are the odd part of
  -- `(a * 3^k - 1) / 2 = 6 * m + 4`, via `accel_unique` with
  -- exponent `accelExp (accel^[k-1] x) - 2`.
  obtain ⟨-, hqodd, -, hstep⟩ := accel_spec hpodd hppos
  have hA : 3 ≤ accelExp (accel^[k - 1] x) :=
    (accelExp_peak_ge_three_iff (by omega) hx ha).mpr ⟨w, hw⟩
  have heq : 2 * 3 ^ (k - 1) * a = 2 * (a * 3 ^ (k - 1)) := by ring
  have h3p : 3 * accel^[k - 1] x + 1 = 2 * (a * 3 ^ k - 1) := by omega
  have huniq := accel_unique (x := 2 * m + 1)
    (a := accelExp (accel^[k - 1] x) - 2) (y := accel (accel^[k - 1] x))
    (by omega) (by omega) hqodd (by
      have hpow : 2 ^ accelExp (accel^[k - 1] x)
          = 4 * 2 ^ (accelExp (accel^[k - 1] x) - 2) := by
        obtain ⟨d, hd⟩ : ∃ d, accelExp (accel^[k - 1] x) = d + 2 :=
          ⟨accelExp (accel^[k - 1] x) - 2, by omega⟩
        rw [hd, Nat.add_sub_cancel, pow_add]
        ring
      have heq2 : 2 ^ accelExp (accel^[k - 1] x)
            * accel (accel^[k - 1] x)
          = 4 * (2 ^ (accelExp (accel^[k - 1] x) - 2)
              * accel (accel^[k - 1] x)) := by
        rw [hpow]; ring
      omega)
  refine ⟨hx'odd, hx'pos, huniq'.1.symm, ?_⟩
  rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply', hmid,
    Function.iterate_succ_apply']
  exact huniq.2.symm

/-- Lemma 9 in `accel` terms, case `k = 1`: here the merging
predecessor `(x - 1) / 2` is even, and its odd half `(x - 1) / 4`
(which is `(a - 1) / 2`, using `a ≡ 3 (mod 4)`) merges in one
accelerated step: `accel ((x - 1) / 4) = accel x`. -/
theorem accel_merge_predecessor_k_eq_one {x a : Nat}
    (hx : x + 1 = 2 * a) (ha : a % 2 = 1) (hℓ : 4 ∣ a * 3 - 1) :
    ((x - 1) / 4) % 2 = 1 ∧ 0 < (x - 1) / 4 ∧
      accel ((x - 1) / 4) = accel x := by
  obtain ⟨w, hw⟩ := hℓ
  obtain ⟨m, hm⟩ : ∃ m, a = 4 * m + 3 := ⟨a / 4, by omega⟩
  have hxodd : x % 2 = 1 := by omega
  have hxpos : 0 < x := by omega
  have hquarter : (x - 1) / 4 = 2 * m + 1 := by omega
  obtain ⟨-, hqodd, -, hstep⟩ := accel_spec hxodd hxpos
  have hA : 3 ≤ accelExp x := by
    have h := (accelExp_peak_ge_three_iff (x := x) (a := a) (k := 1)
      le_rfl (by simpa using hx) ha).mpr (⟨w, by simpa using hw⟩ : 4 ∣ a * 3 ^ 1 - 1)
    simpa using h
  have huniq := accel_unique (x := 2 * m + 1) (a := accelExp x - 2)
    (y := accel x) (by omega) (by omega) hqodd (by
      have hpow : 2 ^ accelExp x = 4 * 2 ^ (accelExp x - 2) := by
        obtain ⟨d, hd⟩ : ∃ d, accelExp x = d + 2 :=
          ⟨accelExp x - 2, by omega⟩
        rw [hd, Nat.add_sub_cancel, pow_add]
        ring
      have heq2 : 2 ^ accelExp x * accel x
          = 4 * (2 ^ (accelExp x - 2) * accel x) := by
        rw [hpow]; ring
      omega)
  exact ⟨by omega, by omega, by rw [hquarter]; exact huniq.2.symm⟩

/-! ## The affine identity in the tight case `k = 3`, `ell = 1` -/

/-- Affine identity, tight case: if `x + 1 = 8 * a` with `a` odd
(block length exactly `k = 3`) and the terminating exponent is `2`
(`ell = 1`), then the next block minimum `accel^[3] x` satisfies
`16 * accel^[3] x = 27 * x + 19` and `2 * accel^[3] x + 1 = 27 * a`. -/
theorem affine_identity_k_eq_three {x a : Nat} (hx : x + 1 = 8 * a)
    (ha : a % 2 = 1) (hℓ : accelExp (accel^[2] x) = 2) :
    16 * accel^[3] x = 27 * x + 19 ∧ 2 * accel^[3] x + 1 = 27 * a := by
  have hxodd : x % 2 = 1 := by omega
  have hxpos : 0 < x := by omega
  obtain ⟨hpodd, hppos⟩ := accel_iterate_odd_pos hxodd hxpos 2
  have hpeak : accel^[2] x + 1 = 18 * a := by
    have h := maximal_run_peak (t := 2) (u := a) hxodd hxpos ha (by
      rw [hx]; ring)
    have heq : 2 * 3 ^ 2 * a = 18 * a := by ring
    omega
  obtain ⟨-, -, -, hstep⟩ := accel_spec hpodd hppos
  rw [hℓ] at hstep
  have heq2 : (2 : Nat) ^ 2 * accel (accel^[2] x)
      = 4 * accel (accel^[2] x) := by ring
  rw [show (3 : Nat) = 2 + 1 from rfl, Function.iterate_succ_apply']
  omega

/-- Affine identity in run language: if the first two accelerated
steps from odd positive `x` have exponent `1` (run of length at
least `2`, i.e. `k ≥ 3`) and the third step has exponent exactly
`2` (the run ends there with `ell = 1`; in particular this forces
`k = 3`), then `16 * accel^[3] x = 27 * x + 19`. -/
theorem affine_identity_of_run {x : Nat} (hxodd : x % 2 = 1)
    (hxpos : 0 < x) (h0 : accelExp x = 1)
    (h1 : accelExp (accel x) = 1) (h2 : accelExp (accel^[2] x) = 2) :
    16 * accel^[3] x = 27 * x + 19 := by
  have hrun : ∀ i < 2, accelExp (accel^[i] x) = 1 := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · simpa using h0
    · simpa using h1
  have hclosed := accel_run_closed_form hxodd hxpos 2 hrun
  obtain ⟨hpodd, hppos⟩ := accel_iterate_odd_pos hxodd hxpos 2
  obtain ⟨-, -, -, hstep⟩ := accel_spec hpodd hppos
  rw [h2] at hstep
  have e1 : (2 : Nat) ^ 2 * (accel^[2] x + 1) = 4 * (accel^[2] x + 1) := by
    ring
  have e2 : (3 : Nat) ^ 2 * (x + 1) = 9 * (x + 1) := by ring
  have e3 : (2 : Nat) ^ 2 * accel (accel^[2] x)
      = 4 * accel (accel^[2] x) := by ring
  rw [show (3 : Nat) = 2 + 1 from rfl, Function.iterate_succ_apply']
  omega

/-! ## Pointwise (H5) / (H6) corollaries

These are the per-block arithmetic consequences used for hypotheses
(H5) and (H6) of `hercher_segment_bound` in `SegmentBound.lean`,
*assuming* the merging predecessor exceeds `X0`.  Deriving that
assumption from the cited verification and nontriviality of the
cycle is not formalized here (see the file header). -/

/-- (H5) arithmetic, `Nat` form: if the merging predecessor of an
odd block minimum `x` exceeds `X0`, then `2 * X0 + 3 ≤ x`
(in particular `2 * X0 ≤ x`). -/
theorem two_mul_add_three_le_of_predecessor_gt {x X0 : Nat}
    (hxodd : x % 2 = 1) (h : X0 < (x - 1) / 2) :
    2 * X0 + 3 ≤ x := by omega

/-- (H6) arithmetic, `Nat` form: in the tight case
`16 * nnext = 27 * x + 19`, if the merging predecessor of the next
block minimum `nnext` exceeds `X0`, then `32 * X0 + 29 ≤ 27 * x`
(in particular `32 * X0 < 27 * x`). -/
theorem tight_case_lower_bound {x nnext X0 : Nat}
    (hodd : nnext % 2 = 1) (haff : 16 * nnext = 27 * x + 19)
    (h : X0 < (nnext - 1) / 2) :
    32 * X0 + 29 ≤ 27 * x := by omega

/-- (H5) arithmetic, real form matching `SegmentBound.lean`: if
`X0 < ((x - 1) / 2 : ℕ)` as reals, then `2 * X0 ≤ (x : ℝ)`. -/
theorem hercher_H5_of_predecessor_gt {x : Nat} {X0 : ℝ}
    (hxodd : x % 2 = 1) (h : X0 < (((x - 1) / 2 : Nat) : ℝ)) :
    2 * X0 ≤ (x : ℝ) := by
  have hnat : x = 2 * ((x - 1) / 2) + 1 := by omega
  have hcast : (x : ℝ) = 2 * (((x - 1) / 2 : Nat) : ℝ) + 1 := by
    have h2 := congrArg (fun n : Nat => (n : ℝ)) hnat
    push_cast at h2
    linarith
  linarith

/-- (H6) arithmetic, real form matching `SegmentBound.lean`: in the
tight case `16 * nnext = 27 * x + 19`, if the merging predecessor
of `nnext` is at least `X0 + 1` as reals (as it is when `X0` is an
integer exceeded by the predecessor), then `(32 / 27) * X0 < (x : ℝ)`.
The weaker `X0 < predecessor` does not suffice for real `X0`. -/
theorem hercher_H6_of_predecessor_gt {x nnext : Nat} {X0 : ℝ}
    (hodd : nnext % 2 = 1) (haff : 16 * nnext = 27 * x + 19)
    (h : X0 + 1 ≤ (((nnext - 1) / 2 : Nat) : ℝ)) :
    (32 / 27) * X0 < (x : ℝ) := by
  have hnat : nnext = 2 * ((nnext - 1) / 2) + 1 := by omega
  have haffR : (16 : ℝ) * (nnext : ℝ) = 27 * (x : ℝ) + 19 := by
    exact_mod_cast haff
  have hcast : (nnext : ℝ) = 2 * (((nnext - 1) / 2 : Nat) : ℝ) + 1 := by
    have h2 := congrArg (fun n : Nat => (n : ℝ)) hnat
    push_cast at h2
    linarith
  linarith

/-! ## Sanity checks -/

/-- Lemma 9 at `x = 23` (`23 + 1 = 2^3 * 3`, `a * 3^k = 81`,
`w = 20`): the shortcut orbits of `23` and of its merging
predecessor `11` meet at `20`. -/
theorem hercher_lemma9_twentythree :
    ∃ w, 3 * 3 ^ 3 = 4 * w + 1 ∧ shortcutStep^[5] 23 = w ∧
      shortcutStep^[4] 11 = w := by
  obtain ⟨w, hw, -, h1, h2, -⟩ := hercher_lemma9 (x := 23) (a := 3)
    (k := 3) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨w, hw, h1, h2⟩

/-- The same merge in `accel` terms: `accel^[3] 11 = accel^[3] 23`
(both equal `5`), as `accel_iterate_merge_predecessor` predicts. -/
theorem accel_merge_eleven_twentythree :
    accel^[3] 11 = accel^[3] 23 := by
  have h13 : accel 13 = 5 :=
    (accel_unique (x := 13) (a := 3) (y := 5)
      (by decide) (by decide) (by decide) (by decide)).2.symm
  have h23 : accel 23 = 35 :=
    (accel_unique (x := 23) (a := 1) (y := 35)
      (by decide) (by decide) (by decide) (by decide)).2.symm
  have h35 : accel 35 = 53 :=
    (accel_unique (x := 35) (a := 1) (y := 53)
      (by decide) (by decide) (by decide) (by decide)).2.symm
  have h53 : accel 53 = 5 :=
    (accel_unique (x := 53) (a := 5) (y := 5)
      (by decide) (by decide) (by decide) (by decide)).2.symm
  have e11 : accel^[3] 11 = 5 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2 : Nat) = 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_one, accel_eleven, accel_seventeen, h13]
  have e23 : accel^[3] 23 = 5 := by
    rw [show (3 : Nat) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2 : Nat) = 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_one, h23, h35, h53]
  rw [e11, e23]

/-- The affine identity at `x = 7` (run `7 → 11 → 17 → 13`,
exponents `1, 1, 2`): `16 * 13 = 27 * 7 + 19`. -/
theorem affine_identity_seven : 16 * accel^[3] 7 = 27 * 7 + 19 :=
  affine_identity_of_run (by decide) (by decide) accelExp_seven
    (by rw [accel_seven]; exact accelExp_eleven)
    (by rw [seven_run_two.2.1]; exact accelExp_seventeen)

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.shortcut_iterate_add_one
#print axioms CollatzFormal.hercher_lemma9
#print axioms CollatzFormal.hercher_peak_setup
#print axioms CollatzFormal.accelExp_peak_ge_three_iff
#print axioms CollatzFormal.accelExp_peak_eq_two_iff
#print axioms CollatzFormal.accel_iterate_merge_predecessor
#print axioms CollatzFormal.accel_merge_predecessor_k_eq_one
#print axioms CollatzFormal.affine_identity_k_eq_three
#print axioms CollatzFormal.affine_identity_of_run
#print axioms CollatzFormal.two_mul_add_three_le_of_predecessor_gt
#print axioms CollatzFormal.tight_case_lower_bound
#print axioms CollatzFormal.hercher_H5_of_predecessor_gt
#print axioms CollatzFormal.hercher_H6_of_predecessor_gt
#print axioms CollatzFormal.hercher_lemma9_twentythree
#print axioms CollatzFormal.accel_merge_eleven_twentythree
#print axioms CollatzFormal.affine_identity_seven
