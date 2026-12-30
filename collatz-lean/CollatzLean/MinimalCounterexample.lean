/-
Track C, 30 December 2026 (evening): normal form of a minimal
counterexample, formalizing section 1 of
`reports/synthesis_2026-12-30.md` (finding 3 of
`reports/synthesis_trackC_2026-12-30.md`).

Setting.  `ReachesOne n` (`HistoryMerge.lean`) says the ordinary
Collatz orbit of `n` reaches `1`.  A minimal counterexample `x0` is a
positive integer not reaching `1` such that every smaller positive
integer does.  Nothing here proves that no counterexample exists, and
no novelty is claimed: the ingredients are Hercher's Lemma 9 in
accelerated form (`HercherLemma9.lean`), merge transfer
(`HistoryMerge.lean`), and minimality.

The key step is the generalization of `gt_of_merge_into_cycle`
(`PredVerification.lean`) suggested in the synthesis: there, an odd
positive `q` merging into a nontrivial cycle exceeds the cited
verification bound `X0`, because `q ≤ X0` would reach `1` and drag the
cycle to `1`.  Here the cited verification plus nontriviality are
replaced by minimality itself: an odd positive `q` whose accelerated
orbit merges with that of a minimal counterexample `x0` is itself a
counterexample (`not_reachesOne_of_accel_merge`, via tail equivalence
of the ordinary orbits), hence `x0 ≤ q`
(`le_of_merge_into_minimal_counterexample`).  No cited input is used.

What is proved:

* `minimalCounterexample_mod_four`: `x0 % 4 = 3` (even starts halve to
  a smaller counterexample; `x0 ≡ 1 (mod 4)`, `x0 > 1`, has
  `accel x0 < x0`, again a smaller counterexample).
* `exists_merging_predecessor_of_terminating_ge_three`: a block
  `n + 1 = 2^k * a` (`a` odd, `k ≥ 1`) whose terminating exponent
  `accelExp (accel^[k-1] n)` is at least `3` (i.e. `ell ≥ 2`) has an
  odd positive merging predecessor `q ≤ (n - 1) / 2` with
  `accel^[s] q = accel^[s] n` for some `s` (`q = (n-1)/2`, `s = k` if
  `k ≥ 2`; `q = (n-1)/4`, `s = 1` if `k = 1`).  This is the same
  construction as in `pred_gt_of_verification`, extracted.
* `accelExp_peak_eq_two_of_below_threshold` (the core): if `n` is a
  counterexample block (`¬ ReachesOne n`) with `n < 2 * x0 + 1`, then
  its terminating exponent is exactly `2`, i.e. `ell = 1`.
  Contrapositive `threshold_le_of_terminating_ge_three`: `ell ≥ 2`
  forces `2 * x0 + 1 ≤ n`.
* `minimalCounterexample_first_block`: the first block of `x0` itself
  has `k ≥ 2`, `ell = 1`, and `a % 4` is determined by the parity of
  `k` (`a % 4 = 1` if `k` odd, `a % 4 = 3` if `k` even).
* `second_block_ell_eq_one_of_first_k_le_three`: if the first block
  length `k ∈ {2, 3}`, the next block start `accel^[k] x0` is still
  below the threshold `2 * x0 + 1`, so its block also has `ell = 1`
  (with its own block parameters, possibly `k₂ = 1`).
* `nine_mul_lt_eight_mul_accel_iterate_of_ell_eq_one`: an `ell = 1`
  block with `k ≥ 2` grows strictly by more than `9 / 8`:
  `9 * n < 8 * accel^[k] n`.
* `not_seven_consecutive_blocks_below_threshold`: a chain of blocks
  `n (i+1) = accel^[k i] (n i)` with every `k i ≥ 2`, every `n i` a
  counterexample, cannot have seven consecutive terms below
  `2 * x0 + 1` (six growth steps of `> 9/8` exceed the factor `2`).
  IMPORTANT QUALIFICATION: this is stated for such a chain, where
  each landing point `accel^[k i] (n i)` is again the start of a
  `k ≥ 2` block.  It is *not* proved here for the sequence of local
  minima of an orbit, where the next local minimum can be smaller
  than `accel^[k] n` (the landing point may be `≡ 1 (mod 4)` and
  descend further); see the accompanying report.
* `block_terminating_dichotomy`: for any block chain (counterexample
  blocks, `n (i+1) = accel^[k i] (n i)`), either `ell ≥ 2` infinitely
  often — each time with an odd positive merging predecessor that is
  itself a counterexample — or `ell = 1` eventually always.
  `eventually_ell_eq_one_growth`: in the second branch, if moreover
  every `k i ≥ 2`, growth is geometric: `9^m * n N ≤ 8^m * n (N + m)`.
* `exists_minimalCounterexample_of_exists_counterexample`: any
  counterexample yields a minimal one, so the normal form applies
  whenever a counterexample exists at all.

Imports: project modules `CollatzLean.PredVerification` (hence
`Bridge`, `HercherLemma9`) and `CollatzLean.HistoryMerge` only; never
all of Mathlib.
-/

import CollatzLean.PredVerification
import CollatzLean.HistoryMerge

namespace CollatzFormal

/-! ## Minimal counterexamples -/

/-- A minimal counterexample: a positive integer whose ordinary
Collatz orbit does not reach `1`, while every smaller positive
integer does reach `1`. -/
structure IsMinimalCounterexample (x0 : Nat) : Prop where
  pos : 0 < x0
  not_reaches : ¬ ReachesOne x0
  minimal : ∀ y : Nat, 0 < y → y < x0 → ReachesOne y

/-- `1` is not a minimal counterexample: it reaches `1` in zero
steps.  (Adversarial check that the definition does not sneak the
trivial orbit in.) -/
theorem not_isMinimalCounterexample_one :
    ¬ IsMinimalCounterexample 1 := by
  intro h
  exact h.not_reaches ⟨0, rfl⟩

/-- Any counterexample yields a minimal counterexample (well-ordering
of `Nat`), so the normal form below applies whenever a counterexample
exists at all. -/
theorem exists_minimalCounterexample_of_exists_counterexample
    (h : ∃ y : Nat, 0 < y ∧ ¬ ReachesOne y) :
    ∃ x0 : Nat, IsMinimalCounterexample x0 := by
  classical
  obtain ⟨y, hypos, hy⟩ := h
  have hex : ∃ z : Nat, 0 < z ∧ ¬ ReachesOne z := ⟨y, hypos, hy⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    ?_⟩
  intro z hzpos hzlt
  by_contra hz
  have hle := Nat.find_min' hex ⟨hzpos, hz⟩
  omega

/-! ## Merge transfer: the generalization of `gt_of_merge_into_cycle`

In `gt_of_merge_into_cycle` the load-bearing inputs are the cited
verification and nontriviality of a cycle.  Here they are replaced by
minimality: merging into the orbit of a counterexample makes `q` a
counterexample, and minimality then bounds `q` from below. -/

/-- Every accelerated iterate of an odd positive start is an ordinary
Collatz iterate of the same start (each accelerated step is
`accelExp + 1` ordinary steps, `collatzStep_iterate_accel`). -/
theorem exists_collatzStep_iterate_eq_accel_iterate {x : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x) :
    ∀ t : Nat, ∃ d : Nat, collatzStep^[d] x = accel^[t] x := by
  intro t
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨d, hd⟩ := ih
    have hy := accel_iterate_odd_pos hxodd hxpos t
    refine ⟨d + (accelExp (accel^[t] x) + 1), ?_⟩
    rw [iterate_add_apply_comm collatzStep d
        (accelExp (accel^[t] x) + 1) x, hd,
      collatzStep_iterate_accel hy.1 hy.2,
      Function.iterate_succ_apply']

/-- Reaching `1` transfers across an accelerated merge: if odd
positive `q` and `n` have merging accelerated orbits
(`accel^[s] q = accel^[t] n`), then `q` reaches `1` (ordinary map)
iff `n` does.  The ordinary orbits are tail-equivalent, since each
accelerated iterate is an ordinary iterate. -/
theorem reachesOne_iff_of_accel_merge {q n : Nat}
    (hqodd : q % 2 = 1) (hqpos : 0 < q)
    (hnodd : n % 2 = 1) (hnpos : 0 < n)
    {s t : Nat} (h : accel^[s] q = accel^[t] n) :
    ReachesOne q ↔ ReachesOne n := by
  obtain ⟨d₁, hd₁⟩ :=
    exists_collatzStep_iterate_eq_accel_iterate hqodd hqpos s
  obtain ⟨d₂, hd₂⟩ :=
    exists_collatzStep_iterate_eq_accel_iterate hnodd hnpos t
  have htail : TailEquiv collatzStep q n :=
    ⟨d₁, d₂, by rw [hd₁, hd₂, h]⟩
  exact reachesOne_iff_of_tailEquiv htail

/-- A start merging (accelerated) into a counterexample orbit is
itself a counterexample. -/
theorem not_reachesOne_of_accel_merge {q n : Nat}
    (hqodd : q % 2 = 1) (hqpos : 0 < q)
    (hnodd : n % 2 = 1) (hnpos : 0 < n)
    {s t : Nat} (h : accel^[s] q = accel^[t] n)
    (hn : ¬ ReachesOne n) :
    ¬ ReachesOne q :=
  fun hq => hn ((reachesOne_iff_of_accel_merge hqodd hqpos hnodd hnpos
    h).mp hq)

/-- Points on the accelerated orbit of an odd positive start reach
`1` iff the start does. -/
theorem reachesOne_accel_iterate_iff {x : Nat}
    (hxodd : x % 2 = 1) (hxpos : 0 < x) (t : Nat) :
    ReachesOne (accel^[t] x) ↔ ReachesOne x := by
  have hy := accel_iterate_odd_pos hxodd hxpos t
  exact reachesOne_iff_of_accel_merge hy.1 hy.2 hxodd hxpos
    (s := 0) (t := t) rfl

/-- Every positive counterexample is at least the minimal one. -/
theorem le_of_counterexample_of_minimal {x0 y : Nat}
    (hx0 : IsMinimalCounterexample x0)
    (hypos : 0 < y) (hy : ¬ ReachesOne y) :
    x0 ≤ y := by
  by_contra hlt
  push Not at hlt
  exact hy (hx0.minimal y hypos hlt)

/-! ## The minimal counterexample is `≡ 3 (mod 4)` -/

/-- A minimal counterexample is odd and `≡ 3 (mod 4)`, hence at
least `3`.  Even starts halve to a smaller counterexample;
`x0 ≡ 1 (mod 4)` with `x0 > 1` has `accel x0 < x0`, again a smaller
counterexample (transferring back along the merge). -/
theorem minimalCounterexample_mod_four {x0 : Nat}
    (hx0 : IsMinimalCounterexample x0) :
    x0 % 2 = 1 ∧ x0 % 4 = 3 ∧ 3 ≤ x0 := by
  have hxpos : 0 < x0 := hx0.pos
  have hxodd : x0 % 2 = 1 := by
    by_contra hodd
    have heven : x0 % 2 = 0 := by omega
    have hm_eq : x0 = 2 * (x0 / 2) := by
      have h := Nat.div_add_mod x0 2
      omega
    obtain ⟨m, hm⟩ : ∃ m, x0 = 2 * m := ⟨x0 / 2, hm_eq⟩
    have hmpos : 0 < m := by omega
    have hmlt : m < x0 := by omega
    obtain ⟨d, hd⟩ := hx0.minimal m hmpos hmlt
    apply hx0.not_reaches
    refine ⟨d + 1, ?_⟩
    rw [Function.iterate_succ_apply, hm, collatzStep_two_mul]
    exact hd
  have hx4 : x0 % 4 = 3 := by
    by_contra h4
    have hx41 : x0 % 4 = 1 := by omega
    have hxne1 : x0 ≠ 1 := by
      intro h1
      exact hx0.not_reaches (h1 ▸ ⟨0, rfl⟩)
    have hxge5 : 5 ≤ x0 := by omega
    obtain ⟨he1, hyodd, hypos, hspec⟩ := accel_spec hxodd hx0.pos
    have hene : accelExp x0 ≠ 1 := by
      intro he
      have := (accelExp_eq_one_iff hxodd hx0.pos).mp he
      omega
    have he2 : 2 ≤ accelExp x0 := by omega
    have h4le : 4 ≤ 2 ^ accelExp x0 := by
      calc (4 : Nat) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ accelExp x0 := Nat.pow_le_pow_right (by norm_num) he2
    have hylt : accel x0 < x0 := by
      have hmul : 4 * accel x0 ≤ 2 ^ accelExp x0 * accel x0 :=
        Nat.mul_le_mul_right _ h4le
      omega
    have hyreach : ReachesOne (accel x0) :=
      hx0.minimal (accel x0) hypos hylt
    apply hx0.not_reaches
    have htail : TailEquiv collatzStep (accel x0) x0 :=
      ⟨0, accelExp x0 + 1, by
        simp only [Function.iterate_zero, id_eq]
        exact (collatzStep_iterate_accel hxodd hx0.pos).symm⟩
    exact (reachesOne_iff_of_tailEquiv htail).mp hyreach
  exact ⟨hxodd, hx4, by omega⟩

/-- Generalization of `gt_of_merge_into_cycle`: an odd positive `q`
whose accelerated orbit merges with that of a minimal counterexample
`x0` satisfies `x0 ≤ q`.  The cited verification and cycle
nontriviality of the original are replaced by minimality of `x0`; no
cited input is used. -/
theorem le_of_merge_into_minimal_counterexample {x0 q : Nat}
    (hx0 : IsMinimalCounterexample x0)
    (hqodd : q % 2 = 1) (hqpos : 0 < q)
    {s t : Nat} (h : accel^[s] q = accel^[t] x0) :
    x0 ≤ q := by
  have hxodd := (minimalCounterexample_mod_four hx0).1
  have hq : ¬ ReachesOne q :=
    not_reachesOne_of_accel_merge hqodd hqpos hxodd hx0.pos h
      hx0.not_reaches
  exact le_of_counterexample_of_minimal hx0 hqpos hq

/-! ## Blocks below the threshold have `ell = 1`

A block is `n + 1 = 2^k * a` with `a` odd and `k ≥ 1`; its
terminating exponent is `accelExp (accel^[k-1] n) = ell + 1 ≥ 2`.
`ell = 1` is terminating exponent exactly `2`; `ell ≥ 2` is at
least `3`. -/

/-- The merging predecessor of an `ell ≥ 2` block (Hercher's Lemma 9,
accelerated form, both cases): an odd positive `q ≤ (n - 1) / 2`
with `accel^[s] q = accel^[s] n` for some `s`.  For `k ≥ 2`,
`q = (n - 1) / 2` and `s = k`; for `k = 1`, `q = (n - 1) / 4` and
`s = 1`. -/
theorem exists_merging_predecessor_of_terminating_ge_three
    {n k a : Nat} (_hnodd : n % 2 = 1) (_hnpos : 0 < n)
    (hk : 1 ≤ k) (ha : a % 2 = 1) (hn : n + 1 = 2 ^ k * a)
    (hell : 3 ≤ accelExp (accel^[k - 1] n)) :
    ∃ q s : Nat, q % 2 = 1 ∧ 0 < q ∧ q ≤ (n - 1) / 2 ∧
      accel^[s] q = accel^[s] n := by
  have hℓ : 4 ∣ a * 3 ^ k - 1 :=
    (accelExp_peak_ge_three_iff hk hn ha).mp hell
  rcases eq_or_lt_of_le hk with rfl | hk2
  · -- `k = 1`: `q = (n - 1) / 4` merges in one accelerated step.
    have ha1 : n + 1 = 2 * a := by simpa using hn
    have hℓ1 : 4 ∣ a * 3 - 1 := by simpa using hℓ
    obtain ⟨hqodd, hqpos, hmerge⟩ :=
      accel_merge_predecessor_k_eq_one ha1 ha hℓ1
    refine ⟨(n - 1) / 4, 1, hqodd, hqpos, by omega, ?_⟩
    simp only [Function.iterate_one]
    exact hmerge
  · -- `k ≥ 2`: `q = (n - 1) / 2` merges synchronously after `k`.
    obtain ⟨hqodd, hqpos, -, hmerge⟩ :=
      accel_iterate_merge_predecessor hk2 hn ha hℓ
    exact ⟨(n - 1) / 2, k, hqodd, hqpos, le_rfl, hmerge⟩

/-- Core of the normal form: a counterexample block below the
threshold `2 * x0 + 1` has `ell = 1` (terminating exponent exactly
`2`).  Otherwise its merging predecessor `q ≤ (n - 1) / 2 < x0`
would be a smaller counterexample. -/
theorem accelExp_peak_eq_two_of_below_threshold {x0 n k a : Nat}
    (hx0 : IsMinimalCounterexample x0)
    (hnodd : n % 2 = 1) (hnpos : 0 < n)
    (hk : 1 ≤ k) (ha : a % 2 = 1) (hn : n + 1 = 2 ^ k * a)
    (hcounter : ¬ ReachesOne n)
    (hlt : n < 2 * x0 + 1) :
    accelExp (accel^[k - 1] n) = 2 := by
  have hge2 : 2 ≤ accelExp (accel^[k - 1] n) :=
    (hercher_peak_setup hk hn ha).2.2.2.2.2
  by_contra hne
  have hell3 : 3 ≤ accelExp (accel^[k - 1] n) := by omega
  obtain ⟨q, s, hqodd, hqpos, hqle, hmerge⟩ :=
    exists_merging_predecessor_of_terminating_ge_three hnodd hnpos hk
      ha hn hell3
  have hqcounter : ¬ ReachesOne q :=
    not_reachesOne_of_accel_merge hqodd hqpos hnodd hnpos hmerge
      hcounter
  have hqlt : q < x0 := by omega
  exact hqcounter (hx0.minimal q hqpos hqlt)

/-- Contrapositive form: an `ell ≥ 2` counterexample block lies at
or above the threshold `2 * x0 + 1`. -/
theorem threshold_le_of_terminating_ge_three {x0 n k a : Nat}
    (hx0 : IsMinimalCounterexample x0)
    (hnodd : n % 2 = 1) (hnpos : 0 < n)
    (hk : 1 ≤ k) (ha : a % 2 = 1) (hn : n + 1 = 2 ^ k * a)
    (hcounter : ¬ ReachesOne n)
    (hell : 3 ≤ accelExp (accel^[k - 1] n)) :
    2 * x0 + 1 ≤ n := by
  by_contra hlt
  push Not at hlt
  have h2 := accelExp_peak_eq_two_of_below_threshold hx0 hnodd hnpos
    hk ha hn hcounter hlt
  omega

/-! ## The first block: `ell₁ = 1` and `a mod 4` -/

/-- `3^k % 4` is `1` for even `k` and `3` for odd `k`. -/
theorem three_pow_mod_four (k : Nat) :
    (3 ^ k) % 4 = if k % 2 = 0 then 1 else 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk2 with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬ (k + 1) % 2 = 0)]
    · rw [ite_eq_right (by omega : ¬ k % 2 = 0),
        ite_eq_left (by omega : (k + 1) % 2 = 0)]

/-- `3^k` is odd. -/
theorem three_pow_mod_two (k : Nat) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- First block of a minimal counterexample: `x0 + 1 = 2^k * a` with
`k ≥ 2`, `a` odd, terminating exponent exactly `2` (`ell₁ = 1`), and
`a % 4` determined by the parity of `k`. -/
theorem minimalCounterexample_first_block {x0 : Nat}
    (hx0 : IsMinimalCounterexample x0) :
    ∃ k a : Nat, 2 ≤ k ∧ a % 2 = 1 ∧ x0 + 1 = 2 ^ k * a ∧
      accelExp (accel^[k - 1] x0) = 2 ∧
      (k % 2 = 1 → a % 4 = 1) ∧ (k % 2 = 0 → a % 4 = 3) := by
  have hxpos : 0 < x0 := hx0.pos
  obtain ⟨hxodd, hx4, -⟩ := minimalCounterexample_mod_four hx0
  obtain ⟨k, a, haodd, hapos, hfact⟩ :=
    exists_pow_two_mul_odd (x0 + 1) (by omega)
  have hn : x0 + 1 = 2 ^ k * a := hfact.symm
  have hk2 : 2 ≤ k := by
    by_contra hlt
    push Not at hlt
    interval_cases k <;> simp at hn <;> omega
  have hell : accelExp (accel^[k - 1] x0) = 2 :=
    accelExp_peak_eq_two_of_below_threshold hx0 hxodd hx0.pos
      (by omega) haodd hn hx0.not_reaches (by omega)
  -- `ell = 1` iff `a * 3^k ≡ 3 (mod 4)`.
  have hnotdvd : ¬ 4 ∣ a * 3 ^ k - 1 :=
    (accelExp_peak_eq_two_iff (by omega) hn haodd).mp hell
  have hoddprod : (a * 3 ^ k) % 2 = 1 := by
    rw [Nat.mul_mod, haodd, three_pow_mod_two]
  have hposprod : 0 < a * 3 ^ k :=
    Nat.mul_pos hapos (Nat.pow_pos (by omega))
  have hprod4 : (a * 3 ^ k) % 4 = 3 := by
    have hmod13 : (a * 3 ^ k) % 4 = 1 ∨ (a * 3 ^ k) % 4 = 3 := by
      omega
    rcases hmod13 with h1 | h3
    · exfalso
      exact hnotdvd ⟨(a * 3 ^ k) / 4, by omega⟩
    · exact h3
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hmul := Nat.mul_mod a (3 ^ k) 4
  rw [hprod4, three_pow_mod_four] at hmul
  refine ⟨k, a, hk2, haodd, hn, hell, ?_, ?_⟩
  · intro hkodd
    rw [ite_eq_right (by omega : ¬ k % 2 = 0)] at hmul
    rcases ha4 with h | h
    · exact h
    · rw [h] at hmul
      norm_num at hmul
  · intro hkeven
    rw [ite_eq_left hkeven] at hmul
    rcases ha4 with h | h
    · rw [h] at hmul
      norm_num at hmul
    · exact h

/-! ## Growth of an `ell = 1` block, and the second block -/

/-- Exact landing formula of an `ell = 1` block:
`2 * accel^[k] n + 1 = 3^k * a`. -/
theorem two_mul_accel_iterate_add_one_of_ell_eq_one {n k a : Nat}
    (hk : 1 ≤ k) (ha : a % 2 = 1) (hn : n + 1 = 2 ^ k * a)
    (hell : accelExp (accel^[k - 1] n) = 2) :
    2 * accel^[k] n + 1 = 3 ^ k * a := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hell
  obtain ⟨-, -, hpodd, hppos, hpeak, -⟩ :=
    hercher_peak_setup (by omega) hn ha
  simp only [Nat.add_sub_cancel] at hpodd hppos hpeak
  obtain ⟨-, -, -, hspec⟩ := accel_spec hpodd hppos
  rw [hell] at hspec
  have hnext : accel^[j + 1] n = accel (accel^[j] n) :=
    Function.iterate_succ_apply' accel j n
  have hpeak' : accel^[j] n + 1 = 2 * (3 ^ j * a) := by
    rw [hpeak]; ring
  have h3 : 3 ^ (j + 1) * a = 3 * (3 ^ j * a) := by
    rw [pow_succ]; ring
  rw [show (2 : Nat) ^ 2 = 4 from rfl] at hspec
  omega

/-- `9 * 2^k ≤ 4 * 3^k` for `k ≥ 2` (equality at `k = 2`). -/
theorem nine_mul_pow_two_le_four_mul_pow_three {k : Nat}
    (hk : 2 ≤ k) : 9 * 2 ^ k ≤ 4 * 3 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h : 2 ^ j ≤ 3 ^ j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) j
  calc 9 * 2 ^ (j + 2) = 36 * 2 ^ j := by rw [pow_add]; ring
    _ ≤ 36 * 3 ^ j := Nat.mul_le_mul_left 36 h
    _ = 4 * 3 ^ (j + 2) := by rw [pow_add]; ring

/-- An `ell = 1` block with `k ≥ 2` grows by a factor strictly
greater than `9 / 8`: `9 * n < 8 * accel^[k] n`. -/
theorem nine_mul_lt_eight_mul_accel_iterate_of_ell_eq_one
    {n k a : Nat} (hk : 2 ≤ k) (ha : a % 2 = 1)
    (hn : n + 1 = 2 ^ k * a)
    (hell : accelExp (accel^[k - 1] n) = 2) :
    9 * n < 8 * accel^[k] n := by
  have hform := two_mul_accel_iterate_add_one_of_ell_eq_one
    (by omega) ha hn hell
  have hpow := nine_mul_pow_two_le_four_mul_pow_three hk
  have hle : 9 * (2 ^ k * a) ≤ 4 * (3 ^ k * a) := by
    calc 9 * (2 ^ k * a) = a * (9 * 2 ^ k) := by ring
      _ ≤ a * (4 * 3 ^ k) := Nat.mul_le_mul_left a hpow
      _ = 4 * (3 ^ k * a) := by ring
  omega

/-- If the first block length is `k ∈ {2, 3}`, the next block start
`accel^[k] x0` is still below the threshold `2 * x0 + 1`, so the
block starting there also has `ell = 1` (with its own parameters
`k₂ ≥ 1`, `a₂` odd; note `k₂ = 1` is possible, when the landing
point is `≡ 1 (mod 4)`). -/
theorem second_block_ell_eq_one_of_first_k_le_three {x0 k a : Nat}
    (hx0 : IsMinimalCounterexample x0)
    (hk : k = 2 ∨ k = 3) (ha : a % 2 = 1)
    (hn : x0 + 1 = 2 ^ k * a)
    (hell : accelExp (accel^[k - 1] x0) = 2) :
    ∃ k₂ a₂ : Nat, 1 ≤ k₂ ∧ a₂ % 2 = 1 ∧
      accel^[k] x0 + 1 = 2 ^ k₂ * a₂ ∧
      accelExp (accel^[k₂ - 1] (accel^[k] x0)) = 2 := by
  obtain ⟨hxodd, -, -⟩ := minimalCounterexample_mod_four hx0
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hform := two_mul_accel_iterate_add_one_of_ell_eq_one hk1 ha hn
    hell
  have hlt : accel^[k] x0 < 2 * x0 + 1 := by
    rcases hk with rfl | rfl
    · rw [show (2 : Nat) ^ 2 = 4 from rfl] at hn
      rw [show (3 : Nat) ^ 2 = 9 from rfl] at hform
      omega
    · rw [show (2 : Nat) ^ 3 = 8 from rfl] at hn
      rw [show (3 : Nat) ^ 3 = 27 from rfl] at hform
      omega
  have hy := accel_iterate_odd_pos hxodd hx0.pos k
  have hcounter : ¬ ReachesOne (accel^[k] x0) := by
    intro h
    exact hx0.not_reaches
      ((reachesOne_accel_iterate_iff hxodd hx0.pos k).mp h)
  obtain ⟨k₂, a₂, ha₂odd, -, hfact⟩ :=
    exists_pow_two_mul_odd (accel^[k] x0 + 1) (by omega)
  have hn₂ : accel^[k] x0 + 1 = 2 ^ k₂ * a₂ := hfact.symm
  have hk₂ : 1 ≤ k₂ := by
    by_contra hlt2
    push Not at hlt2
    interval_cases k₂
    simp at hn₂
    omega
  exact ⟨k₂, a₂, hk₂, ha₂odd, hn₂,
    accelExp_peak_eq_two_of_below_threshold hx0 hy.1 hy.2 hk₂ ha₂odd
      hn₂ hcounter hlt⟩

/-! ## At most six consecutive blocks below the threshold (chain form)

The chain hypothesis is explicit: `n (i+1) = accel^[k i] (n i)` with
every `k i ≥ 2`.  See the file header for why this does not by itself
settle the local-minima sequence of an orbit. -/

/-- Iterating a `9 / 8` growth step: `9^m * n 0 ≤ 8^m * n m`. -/
theorem nine_pow_mul_le_of_step {n : Nat → Nat} :
    ∀ m : Nat, (∀ i : Nat, i < m → 9 * n i ≤ 8 * n (i + 1)) →
      9 ^ m * n 0 ≤ 8 ^ m * n m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hstep
    have hprev := ih (fun i hi => hstep i (by omega))
    have hlast := hstep m (by omega)
    calc 9 ^ (m + 1) * n 0 = 9 * (9 ^ m * n 0) := by
          rw [pow_succ]; ring
      _ ≤ 9 * (8 ^ m * n m) := Nat.mul_le_mul_left 9 hprev
      _ = 8 ^ m * (9 * n m) := by ring
      _ ≤ 8 ^ m * (8 * n (m + 1)) := Nat.mul_le_mul_left _ hlast
      _ = 8 ^ (m + 1) * n (m + 1) := by rw [pow_succ]; ring

/-- No seven consecutive terms of a `k ≥ 2` counterexample block
chain lie below the threshold `2 * x0 + 1`: each such block has
`ell = 1` and grows by `> 9 / 8`, and `(9/8)^6 > 2`, while every
term is at least `x0`.  Equivalently, at most six consecutive chain
blocks lie below the threshold. -/
theorem not_seven_consecutive_blocks_below_threshold
    {x0 : Nat} (hx0 : IsMinimalCounterexample x0)
    {n k a : Nat → Nat}
    (hblock : ∀ i : Nat, 2 ≤ k i ∧ (a i) % 2 = 1 ∧
      n i + 1 = 2 ^ (k i) * (a i))
    (hnext : ∀ i : Nat, n (i + 1) = accel^[k i] (n i))
    (hcounter : ∀ i : Nat, ¬ ReachesOne (n i)) :
    ¬ ∀ i : Nat, i < 7 → n i < 2 * x0 + 1 := by
  have hxpos : 0 < x0 := hx0.pos
  intro hbelow
  have hstep : ∀ i : Nat, i < 6 → 9 * n i ≤ 8 * n (i + 1) := by
    intro i hi
    obtain ⟨hk, ha, hn⟩ := hblock i
    obtain ⟨hnodd, hnpos, -, -, -, -⟩ :=
      hercher_peak_setup (by omega) hn ha
    have hell : accelExp (accel^[k i - 1] (n i)) = 2 :=
      accelExp_peak_eq_two_of_below_threshold hx0 hnodd hnpos
        (by omega) ha hn (hcounter i) (hbelow i (by omega))
    have hg := nine_mul_lt_eight_mul_accel_iterate_of_ell_eq_one hk ha
      hn hell
    rw [hnext i]
    omega
  have hgrow := nine_pow_mul_le_of_step 6 hstep
  obtain ⟨hk0, ha0, hn0⟩ := hblock 0
  obtain ⟨hnodd0, hnpos0, -, -, -, -⟩ :=
    hercher_peak_setup (by omega) hn0 ha0
  have hge : x0 ≤ n 0 :=
    le_of_counterexample_of_minimal hx0 hnpos0 (hcounter 0)
  have hlt6 : n 6 < 2 * x0 + 1 := hbelow 6 (by omega)
  have h9 : (9 : Nat) ^ 6 = 531441 := by norm_num
  have h8 : (8 : Nat) ^ 6 = 262144 := by norm_num
  rw [h9, h8] at hgrow
  omega

/-! ## Dichotomy for a block chain -/

/-- Dichotomy: for a chain of counterexample blocks
(`n (i+1) = accel^[k i] (n i)`, `k i ≥ 1`), either `ell ≥ 2`
infinitely often — each time producing an odd positive merging
predecessor `q ≤ (n i - 1) / 2` that is itself a counterexample and
merges with the block — or `ell = 1` eventually always. -/
theorem block_terminating_dichotomy
    {n k a : Nat → Nat}
    (hblock : ∀ i : Nat, 1 ≤ k i ∧ (a i) % 2 = 1 ∧
      n i + 1 = 2 ^ (k i) * (a i))
    (hcounter : ∀ i : Nat, ¬ ReachesOne (n i)) :
    (∀ N : Nat, ∃ i : Nat, N ≤ i ∧
        3 ≤ accelExp (accel^[k i - 1] (n i)) ∧
        ∃ q s : Nat, q % 2 = 1 ∧ 0 < q ∧ q ≤ (n i - 1) / 2 ∧
          ¬ ReachesOne q ∧ accel^[s] q = accel^[s] (n i))
    ∨ (∃ N : Nat, ∀ i : Nat, N ≤ i →
        accelExp (accel^[k i - 1] (n i)) = 2) := by
  by_cases hinf : ∀ N : Nat, ∃ i : Nat, N ≤ i ∧
      3 ≤ accelExp (accel^[k i - 1] (n i))
  · left
    intro N
    obtain ⟨i, hiN, hell⟩ := hinf N
    obtain ⟨hk, ha, hn⟩ := hblock i
    obtain ⟨hnodd, hnpos, -, -, -, -⟩ :=
      hercher_peak_setup hk hn ha
    obtain ⟨q, s, hqodd, hqpos, hqle, hmerge⟩ :=
      exists_merging_predecessor_of_terminating_ge_three hnodd hnpos
        hk ha hn hell
    have hqcounter : ¬ ReachesOne q :=
      not_reachesOne_of_accel_merge hqodd hqpos hnodd hnpos hmerge
        (hcounter i)
    exact ⟨i, hiN, hell, q, s, hqodd, hqpos, hqle, hqcounter, hmerge⟩
  · right
    push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    refine ⟨N, fun i hi => ?_⟩
    obtain ⟨hk, ha, hn⟩ := hblock i
    have hge2 : 2 ≤ accelExp (accel^[k i - 1] (n i)) :=
      (hercher_peak_setup hk hn ha).2.2.2.2.2
    have hlt := hN i hi
    omega

/-- Geometric growth in the eventually-`ell = 1` branch, under the
extra chain hypothesis `k i ≥ 2` for all `i`: from the point `N`
where `ell = 1` always, `9^m * n N ≤ 8^m * n (N + m)` for all `m`. -/
theorem eventually_ell_eq_one_growth
    {n k a : Nat → Nat}
    (hblock : ∀ i : Nat, 2 ≤ k i ∧ (a i) % 2 = 1 ∧
      n i + 1 = 2 ^ (k i) * (a i))
    (hnext : ∀ i : Nat, n (i + 1) = accel^[k i] (n i))
    {N : Nat}
    (hell : ∀ i : Nat, N ≤ i → accelExp (accel^[k i - 1] (n i)) = 2) :
    ∀ m : Nat, 9 ^ m * n N ≤ 8 ^ m * n (N + m) := by
  intro m
  have hstep : ∀ i : Nat, i < m →
      9 * (fun j => n (N + j)) i ≤ 8 * (fun j => n (N + j)) (i + 1) := by
    intro i _
    obtain ⟨hk, ha, hn⟩ := hblock (N + i)
    have hg := nine_mul_lt_eight_mul_accel_iterate_of_ell_eq_one hk ha
      hn (hell (N + i) (by omega))
    have hnext' : n (N + (i + 1)) = accel^[k (N + i)] (n (N + i)) := by
      have h := hnext (N + i)
      rwa [show N + i + 1 = N + (i + 1) by omega] at h
    simp only []
    rw [hnext']
    omega
  have h := nine_pow_mul_le_of_step (n := fun j => n (N + j)) m hstep
  simpa using h

end CollatzFormal

-- Axiom audit: only the standard axioms (`propext`, `Classical.choice`,
-- `Quot.sound`) should appear; no `sorryAx`.
#print axioms CollatzFormal.not_isMinimalCounterexample_one
#print axioms CollatzFormal.exists_minimalCounterexample_of_exists_counterexample
#print axioms CollatzFormal.exists_collatzStep_iterate_eq_accel_iterate
#print axioms CollatzFormal.reachesOne_iff_of_accel_merge
#print axioms CollatzFormal.not_reachesOne_of_accel_merge
#print axioms CollatzFormal.reachesOne_accel_iterate_iff
#print axioms CollatzFormal.le_of_counterexample_of_minimal
#print axioms CollatzFormal.minimalCounterexample_mod_four
#print axioms CollatzFormal.le_of_merge_into_minimal_counterexample
#print axioms CollatzFormal.exists_merging_predecessor_of_terminating_ge_three
#print axioms CollatzFormal.accelExp_peak_eq_two_of_below_threshold
#print axioms CollatzFormal.threshold_le_of_terminating_ge_three
#print axioms CollatzFormal.three_pow_mod_four
#print axioms CollatzFormal.minimalCounterexample_first_block
#print axioms CollatzFormal.two_mul_accel_iterate_add_one_of_ell_eq_one
#print axioms CollatzFormal.nine_mul_lt_eight_mul_accel_iterate_of_ell_eq_one
#print axioms CollatzFormal.second_block_ell_eq_one_of_first_k_le_three
#print axioms CollatzFormal.not_seven_consecutive_blocks_below_threshold
#print axioms CollatzFormal.block_terminating_dichotomy
#print axioms CollatzFormal.eventually_ell_eq_one_growth
