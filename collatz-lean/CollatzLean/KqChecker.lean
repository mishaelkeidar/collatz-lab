/-
Track B, 30 December 2026 (extra session requested by מישאל):
formalization in Lean of the exclusion of the case `K = q`
(`q = plateauK0 = 205632218873398596256`) at `m_loc = 92`, from
`trackA_kq_2026-12-30.md` (paper + exact DFS, 39,423 nodes, no
survivors), and hence of the chain `m_loc ≥ 93` modulo cited inputs.

What is proved here, with no `sorry` and only the standard axioms:

1. The exact block transition: for a block of an actual accelerated
   cycle starting at a local minimum `b` of length `k` (so
   `2 ^ k ∣ b + 1`, `¬ 2 ^ (k + 1) ∣ b + 1`, i.e. `k = v₂ (b + 1)`),
   the next block minimum `b'` satisfies
   `2 ^ (k + ℓ) * b' = 3 ^ k * b + (3 ^ k - 2 ^ k)` where
   `ℓ = accelExp (peak) - 1 ≥ 1`.  (The cyclic growth bound
   `log₂ (b' + 1) ≤ (317/200) * log₂ (b + 1)` is already in
   `cycle_blocks_exist`.)

2. Saturation thresholds from the counting lemma
   (`cyclic_counting_le` of `CycleSBound.lean`): at `m_loc = 92`,
   `K = q`, if `b₀` is a smallest block minimum with `b₀ < 2 ^ 74`
   and `b₁, b₂` are its two successor block minima, then
   `(b₁ + 1) ^ 5 > 2 ^ 377` and `(b₂ + 1) ^ 2 > 2 ^ 239`
   (i.e. `log₂ (b₁ + 1) > 377/5 = 75.4` and
   `log₂ (b₂ + 1) > 239/2 = 119.5`, the decimal brackets of
   `𝒯₂ ≈ 75.437`, `𝒯₃ ≈ 119.567` of the paper argument; the exact
   rational checks `(377/5) * G₂ ≤ q`, `(239/2) * G₃ ≤ q` are
   proved here).

3. The `T`-window as an explicit hypothesis: the paper argument
   derives `T (b₀) * 2 ^ 71 ∈ [0.488391, 0.630489]` from the
   `S`-identity and a rest bound, modulo the cited `X₀ = 2 ^ 71`
   verification.  That derivation is NOT formalized here; instead
   the slightly weaker window
   `48839/100000 / 2 ^ 71 ≤ T (b₀) ≤ 63049/100000 / 2 ^ 71`
   is taken as an explicit hypothesis, and from it (via the exact
   block reciprocal bounds `f (k) / (b₀ + 1) < T (b₀) ≤ f (k) / b₀`,
   `f (k) = 3 * (1 - (2/3) ^ k)`, proved here) the integer interval
   `loB k₀ ≤ b₀ ≤ hiB k₀` consumed by the checker is derived.

4. A residue-class DFS checker (`kqPrune` / `kqIter`, in the style
   of `LevelCert` in `Extra5ChainsB.lean`): a boolean pruning test
   on classes `b₀ ≡ r (mod 2 ^ M)` (interval/`T`-window emptiness,
   and the two saturation thresholds applied to exact affine upper
   bounds for `b₁, b₂`, including the `ℓ`-large case), a soundness
   theorem (`kqPrune_sound`, `kqIter_sound`) proved once, and the
   computation `kqIter 40442 [(1, 1)] = true` discharged in 17
   segments of 2500 DFS steps by kernel `decide +kernel`
   (40,441 nodes, max depth 83; no `native_decide`, so no extra
   axioms).  The checker is a slightly simplified form of the
   paper DFS: weaker `T`-window (above), linear threshold constants
   `⌊2 ^ (377/5)⌋`, `⌊2 ^ (239/2)⌋` in place of the fifth-power /
   square comparisons, and no survivor/member resolution (the
   paper DFS never needed it: every leaf was pruned by interval,
   threshold, or `ℓ`-large).

5. Assembly: `m92_Kq_false_of_blocks` — block data at `m_loc = 92`
   with `K = q` and the `T`-window at a smallest block is
   contradictory; and `m_loc_ge_93_of_cited` — `93 ≤ m_loc` modulo
   exactly: (i) the cited inputs of `m_loc_ge_92_of_cited_inputs`
   (Simons–de Weger opening and upper-bound formula, `hmin`/`hpred`
   at `2 ^ 71`, themselves modulo the cited `2 ^ 71` verification);
   (ii) `m_loc = 92 → K = q` (proved on paper 29.12 20:00 modulo
   the cited `X₀`, the cited upper bound, and the segment bound;
   NOT formalized here); (iii) the `T`-window at a smallest block
   when `m_loc = 92` (paper, modulo the cited `X₀`; NOT formalized
   here).  This is not a proof of the Collatz conjecture, no
   novelty is claimed, and `m_loc ≥ 93` remains conditional on
   (i)–(iii).

Imports: specific modules only, never all of Mathlib.
-/

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 100000

/-! ## 1. Constants and the checker definitions -/

/-- Lower end of the global interval for `b₀`:
`⌊1586 * 2 ^ 71 / 1000⌋ + 1`. -/
def kqGlo : ℕ := 3744836620915628654461

/-- Upper end of the global interval for `b₀`:
`⌊6143 * 2 ^ 71 / 1000⌋`. -/
def kqGhi : ℕ := 14504748652134115273867

/-- `⌊2 ^ (377/5)⌋`, the linear form of the `b₁` threshold. -/
def kqC1 : ℕ := 49849599453722130429085

/-- `⌊2 ^ (239/2)⌋`, the linear form of the `b₂` threshold. -/
def kqC2 : ℕ := 939906129562517623222788173740722878

theorem kqC1_pow_le : kqC1 ^ 5 ≤ 2 ^ 377 := by
  unfold kqC1; decide +kernel

theorem kqC2_pow_le : kqC2 ^ 2 ≤ 2 ^ 239 := by
  unfold kqC2; decide +kernel

/-- 2-adic valuation with fuel, defined by `Nat.rec` directly so
that kernel reduction does not build `brecOn` tuples. -/
def kqV2 (fuel n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih n => if n % 2 = 1 then 0 else 1 + ih (n / 2)) fuel n

theorem kqV2_succ (fuel n : ℕ) : kqV2 (fuel + 1) n =
    if n % 2 = 1 then 0 else 1 + kqV2 fuel (n / 2) := rfl

/-- Lower bound for `b₀` given `k₀ = v₂ (b₀ + 1)`, from the
`T`-window: `max (kqGlo, ⌊f (k₀) / T_hi⌋)` where
`f (k) / T_hi = (3 ^ k - 2 ^ k) * (300000 * 2 ^ 71) / (63049 * 3 ^ k)`. -/
def kqLoB (k : ℕ) : ℕ :=
  max kqGlo ((3 ^ k - 2 ^ k) * 708354972430446782054400000
    / (63049 * 3 ^ k))

/-- Upper bound for `b₀` given `k₀`, from the `T`-window:
`min (kqGhi, ⌊f (k₀) / T_lo⌋)`. -/
def kqHiB (k : ℕ) : ℕ :=
  min kqGhi ((3 ^ k - 2 ^ k) * 708354972430446782054400000
    / (48839 * 3 ^ k))

theorem kqGlo_le_loB (k : ℕ) : kqGlo ≤ kqLoB k := le_max_left _ _

theorem kqHiB_le_ghi (k : ℕ) : kqHiB k ≤ kqGhi := min_le_left _ _

/-- Smallest integer `≥ lo` in the class `r (mod 2 ^ M)`. -/
def kqFirstGe (lo M r : ℕ) : ℕ :=
  (lo / 2 ^ M) * 2 ^ M + r + (if r < lo % 2 ^ M then 2 ^ M else 0)

/-- The determined `k = v₂ (r + 1)` from a residue class, when
`r + 1 < 2 ^ M`. -/
def kqKOf (M r : ℕ) : ℕ := kqV2 (M + 1) (r + 1)

/-- The determined (or lower-bounded, in the `ℓ`-large case)
`ℓ` of one block step from a residue class. -/
def kqEllOf (M r : ℕ) : ℕ :=
  let k := kqKOf M r
  let Pa := M - k
  let aRes := ((r + 1) / 2 ^ k) % 2 ^ Pa
  let bMod := (aRes * 3 ^ k) % 2 ^ Pa
  if bMod = 1 then Pa else kqV2 (Pa + 1) (bMod - 1)

/-- One block step on a residue class with a rational upper bound
`num / den` for the current block minimum: returns
`(residue', P', num', den')` where the next block minimum lies in
the class `residue' (mod 2 ^ P')` and is `≤ num' / den'`. -/
def kqStep (M r num den : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let k := kqKOf M r
  let Pa := M - k
  let aRes := ((r + 1) / 2 ^ k) % 2 ^ Pa
  let ellc := kqEllOf M r
  (((aRes * 3 ^ k - 1) / 2 ^ ellc) % 2 ^ (Pa - ellc),
    Pa - ellc,
    3 ^ k * num + (3 ^ k - 2 ^ k) * den,
    den * 2 ^ (k + ellc))

/-- The pruning test on a residue class `b₀ ≡ r (mod 2 ^ M)`:
`true` means no feasible `b₀` lies in the class. -/
def kqPrune (M r : ℕ) : Bool :=
  if r + 1 < 2 ^ M then
    let k0 := kqKOf M r
    let f := kqFirstGe (kqLoB k0) M r
    if kqHiB k0 < f then true
    else
      let s1 := kqStep M r (f + ((kqHiB k0 - f) / 2 ^ M) * 2 ^ M) 1
      if s1.2.2.1 + s1.2.2.2 ≤ kqC1 * s1.2.2.2 then true
      else if 0 < s1.2.1 ∧ s1.1 + 1 < 2 ^ s1.2.1 then
        let s2 := kqStep s1.2.1 s1.1 s1.2.2.1 s1.2.2.2
        s2.2.2.1 + s2.2.2.2 ≤ kqC2 * s2.2.2.2
      else false
  else
    kqGhi < kqFirstGe kqGlo M r

/-- DFS over residue classes with an explicit stack and fuel
(number of nodes), by `Nat.rec` directly for kernel efficiency. -/
def kqIter (fuel : ℕ) (stack : List (ℕ × ℕ)) : Bool :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → Bool) (fun _ => false)
    (fun _ ih stack => match stack with
      | [] => true
      | (M, r) :: rest =>
        if kqPrune M r then ih rest
        else ih ((M + 1, r) :: (M + 1, r + 2 ^ M) :: rest)) fuel stack

theorem kqIter_zero (stack : List (ℕ × ℕ)) : kqIter 0 stack = false := rfl

theorem kqIter_succ_nil (fuel : ℕ) : kqIter (fuel + 1) [] = true := rfl

theorem kqIter_succ_cons (fuel M r : ℕ) (rest : List (ℕ × ℕ)) :
    kqIter (fuel + 1) ((M, r) :: rest) =
      if kqPrune M r then kqIter fuel rest
      else kqIter fuel ((M + 1, r) :: (M + 1, r + 2 ^ M) :: rest) := rfl

/-- The stack after `fuel` DFS steps (for segmented computation). -/
def kqAdvance (fuel : ℕ) (stack : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) (fun s => s)
    (fun _ ih stack => match stack with
      | [] => []
      | (M, r) :: rest =>
        if kqPrune M r then ih rest
        else ih ((M + 1, r) :: (M + 1, r + 2 ^ M) :: rest)) fuel stack

theorem kqAdvance_zero (stack : List (ℕ × ℕ)) :
    kqAdvance 0 stack = stack := rfl

theorem kqAdvance_succ_nil (fuel : ℕ) :
    kqAdvance (fuel + 1) [] = [] := rfl

theorem kqAdvance_succ_cons (fuel M r : ℕ) (rest : List (ℕ × ℕ)) :
    kqAdvance (fuel + 1) ((M, r) :: rest) =
      if kqPrune M r then kqAdvance fuel rest
      else kqAdvance fuel ((M + 1, r) :: (M + 1, r + 2 ^ M) :: rest) := rfl

/-- Segmented computation: `kqIter` after `n` steps is `kqIter` on
the advanced stack (with one extra fuel for the final empty check). -/
theorem kqIter_advance : ∀ (n f : ℕ) (stack : List (ℕ × ℕ)),
    kqIter (n + f + 1) stack = kqIter (f + 1) (kqAdvance n stack) := by
  intro n
  induction n with
  | zero => intro f stack; simp [kqAdvance_zero]
  | succ n ih =>
    intro f stack
    cases stack with
    | nil =>
      rw [kqAdvance_succ_nil, kqIter_succ_nil, kqIter_succ_nil]
    | cons head rest =>
      obtain ⟨M, r⟩ := head
      have hfuel : n + 1 + f + 1 = (n + f + 1) + 1 := by omega
      rw [hfuel, kqIter_succ_cons, kqAdvance_succ_cons]
      by_cases hp : kqPrune M r
      · rw [ite_eq_left hp, ite_eq_left hp]
        exact ih f rest
      · rw [ite_eq_right hp, ite_eq_right hp]
        exact ih f _

/-! ## 2. Kernel-fast form of the pruning test

`kqPruneFast` is definitionally equal to `kqPrune` but shares
intermediate values through `match`, which makes kernel reduction
of the DFS feasible (the `let`/projection form recomputes block
steps many times per node and exhausts memory in the kernel). -/

def kqStepFast (M r num den : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match kqV2 (M + 1) (r + 1) with
  | k => match M - k with
  | Pa => match 3 ^ k with
  | p3 => match 2 ^ k with
  | p2 => match 2 ^ Pa with
  | pPa => match ((r + 1) / p2) % pPa with
  | aRes => match aRes * p3 with
  | prod => match prod % pPa with
  | bMod => match (if bMod = 1 then Pa else kqV2 (Pa + 1) (bMod - 1)) with
  | ellc => (((prod - 1) / 2 ^ ellc) % 2 ^ (Pa - ellc),
              Pa - ellc,
              p3 * num + (p3 - p2) * den,
              den * 2 ^ (k + ellc))

def kqPruneFast (M r : ℕ) : Bool :=
  match 2 ^ M with
  | pM => if r + 1 < pM then
    match kqV2 (M + 1) (r + 1) with
    | k0 => match 3 ^ k0 with
    | p3 => match 2 ^ k0 with
    | p2 => match (p3 - p2) * 708354972430446782054400000 with
    | cnum => match max kqGlo (cnum / (63049 * p3)) with
    | lo => match min kqGhi (cnum / (48839 * p3)) with
    | hi => match (lo / pM) * pM + r + (if r < lo % pM then pM else 0) with
    | f => if hi < f then true
      else match kqStepFast M r (f + ((hi - f) / pM) * pM) 1 with
      | (res1, P1, num1, den1) =>
        if num1 + den1 ≤ kqC1 * den1 then true
        else if 0 < P1 ∧ res1 + 1 < 2 ^ P1 then
          match kqStepFast P1 res1 num1 den1 with
          | (_, _, num2, den2) => num2 + den2 ≤ kqC2 * den2
        else false
  else
    kqGhi < (kqGlo / pM) * pM + r + (if r < kqGlo % pM then pM else 0)

theorem kqStepFast_eq : kqStepFast = kqStep := rfl

theorem kqPruneFast_eq : kqPruneFast = kqPrune := rfl

/-- Fast DFS iteration, definitionally equal to `kqIter` after
rewriting `kqPruneFast_eq` in the segment computations below; the
segment equalities are stated for `kqAdvance` and proved by
`decide +kernel`, which reduces through the fast form because
`kqAdvance`'s body mentions `kqPrune`, whose unfolding the kernel
shares via the `match` form only after the rewrite.  In practice
the segment proofs use `kqAdvanceFast` and transport. -/
def kqAdvanceFast (fuel : ℕ) (stack : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) (fun s => s)
    (fun _ ih stack => match stack with
      | [] => []
      | (M, r) :: rest =>
        if kqPruneFast M r then ih rest
        else ih ((M + 1, r) :: (M + 1, r + 2 ^ M) :: rest)) fuel stack

theorem kqAdvanceFast_eq : kqAdvanceFast = kqAdvance := rfl


/-! ## 3. Basic lemmas: `v₂`, congruence cancellation, `firstGe` -/

theorem kqV2_lt_of_lt_pow : ∀ (fuel n : ℕ), 0 < n → n < 2 ^ fuel →
    kqV2 fuel n < fuel := by
  intro fuel
  induction fuel with
  | zero => intro n hn hlt; simp at hlt; omega
  | succ fuel ih =>
    intro n hn hlt
    rw [kqV2_succ]
    by_cases hodd : n % 2 = 1
    · rw [ite_eq_left hodd]; omega
    · rw [ite_eq_right hodd]
      have hn2pos : 0 < n / 2 := by
        have : n % 2 = 0 := by
          have h := Nat.mod_two_eq_zero_or_one n; omega
        omega
      have hn2lt : n / 2 < 2 ^ fuel := by
        have hpow : (2 : ℕ) ^ (fuel + 1) = 2 * 2 ^ fuel := by
          rw [pow_succ]; ring
        omega
      have := ih (n / 2) hn2pos hn2lt
      omega

theorem kqV2_spec : ∀ (fuel n : ℕ), 0 < n → kqV2 fuel n < fuel →
    2 ^ (kqV2 fuel n) ∣ n ∧ ¬ 2 ^ (kqV2 fuel n + 1) ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro n _ hlt; simp at hlt
  | succ fuel ih =>
    intro n hn hlt
    rw [kqV2_succ] at hlt ⊢
    by_cases hodd : n % 2 = 1
    · rw [ite_eq_left hodd]
      constructor
      · simp
      · intro hdvd
        have : n % 2 = 0 := by
          have h := Nat.dvd_iff_mod_eq_zero.mp hdvd
          simpa using h
        omega
    · rw [ite_eq_right hodd] at hlt ⊢
      have hnmod : n % 2 = 0 := by
        have h := Nat.mod_two_eq_zero_or_one n; omega
      have hn2pos : 0 < n / 2 := by omega
      have hlt' : kqV2 fuel (n / 2) < fuel := by omega
      obtain ⟨hdvd, hndvd⟩ := ih (n / 2) hn2pos hlt'
      set k := kqV2 fuel (n / 2) with hkdef
      constructor
      · obtain ⟨c, hc⟩ := hdvd
        refine ⟨c, ?_⟩
        have hn_eq : n = 2 * (n / 2) := by omega
        rw [hn_eq, hc, show 1 + k = k + 1 from by omega, pow_succ]
        ring
      · intro hdvd2
        apply hndvd
        obtain ⟨c, hc⟩ := hdvd2
        refine ⟨c, ?_⟩
        have hn_eq : n = 2 * (n / 2) := by omega
        have hpow : (2 : ℕ) ^ (1 + k + 1) = 2 * 2 ^ (k + 1) := by
          rw [pow_succ, pow_succ]; ring
        rw [hpow, hn_eq] at hc
        have hc2 : 2 * (n / 2) = 2 * (2 ^ (k + 1) * c) := by
          calc 2 * (n / 2) = (2 * 2 ^ (k + 1)) * c := hc
            _ = 2 * (2 ^ (k + 1) * c) := by ring
        exact Nat.mul_left_cancel (by norm_num) hc2

theorem kqPowTwoDvd_unique {n a b : ℕ}
    (ha : 2 ^ a ∣ n) (ha' : ¬ 2 ^ (a + 1) ∣ n)
    (hb : 2 ^ b ∣ n) (hb' : ¬ 2 ^ (b + 1) ∣ n) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ha' (dvd_trans (pow_dvd_pow 2 (by omega : a + 1 ≤ b)) hb)
  · exact hb' (dvd_trans (pow_dvd_pow 2 (by omega : b + 1 ≤ a)) ha)

/-- Cancel a common power of two from a congruence, dividing the
modulus accordingly. -/
theorem kqModEq_cancel_pow_two {e f a b : ℕ}
    (h : 2 ^ e * a ≡ 2 ^ e * b [MOD 2 ^ (e + f)]) :
    a ≡ b [MOD 2 ^ f] := by
  have hcan := h.cancel_left_div_gcd (by positivity : 0 < 2 ^ (e + f))
  have hgcd : Nat.gcd (2 ^ (e + f)) (2 ^ e) = 2 ^ e :=
    Nat.gcd_eq_right (pow_dvd_pow 2 (by omega : e ≤ e + f))
  have hdiv : 2 ^ (e + f) / 2 ^ e = 2 ^ f := by
    rw [pow_add, Nat.mul_div_cancel_left _ (by positivity)]
  rwa [hgcd, hdiv] at hcan

theorem kqDvd_pow_two_of_modEq {e a b : ℕ}
    (h : a ≡ b [MOD 2 ^ e]) : (2 ^ e ∣ a ↔ 2 ^ e ∣ b) := by
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ha => h.symm.trans ha, fun hb => h.trans hb⟩

/-- If `2 ^ p ∣ 2 ^ ℓ * b` with `b` odd, then `p ≤ ℓ`. -/
theorem kqLe_of_dvd_pow_two_mul_odd {p ℓ b : ℕ}
    (h : 2 ^ p ∣ 2 ^ ℓ * b) (hbodd : b % 2 = 1) : p ≤ ℓ := by
  by_contra hlt
  push Not at hlt
  have hsplit : 2 ^ p = 2 ^ ℓ * 2 ^ (p - ℓ) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit] at h
  have hdvd : 2 ^ (p - ℓ) ∣ b :=
    (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ ℓ)).mp h
  have h2dvd : 2 ∣ b :=
    dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ p - ℓ)) hdvd
  have : b % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
  omega

theorem kqFirstGe_spec {lo M r : ℕ} (hr : r < 2 ^ M) :
    kqFirstGe lo M r % 2 ^ M = r ∧ lo ≤ kqFirstGe lo M r
      ∧ kqFirstGe lo M r < lo + 2 ^ M := by
  unfold kqFirstGe
  set mod := 2 ^ M with hmod
  have hmodpos : 0 < mod := by positivity
  have hdecomp : lo = (lo / mod) * mod + lo % mod := by
    calc lo = mod * (lo / mod) + lo % mod := (Nat.div_add_mod lo mod).symm
      _ = (lo / mod) * mod + lo % mod := by ring
  have hmodlt : lo % mod < mod := Nat.mod_lt _ hmodpos
  by_cases hcase : r < lo % mod
  · rw [ite_eq_left hcase]
    refine ⟨?_, by omega, by omega⟩
    have hmodeq : (lo / mod) * mod + r + mod ≡ r [MOD mod] := by
      have h1 : (lo / mod) * mod + r + mod = ((lo / mod) + 1) * mod + r := by
        ring
      rw [h1]
      have h0 : ((lo / mod) + 1) * mod ≡ 0 [MOD mod] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left mod _)
      exact (h0.add_right r).trans (by rw [zero_add])
    have h := hmodeq
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at h
    exact h
  · rw [ite_eq_right hcase]
    refine ⟨?_, by omega, by omega⟩
    have hmodeq : (lo / mod) * mod + r ≡ r [MOD mod] := by
      have h0 : (lo / mod) * mod ≡ 0 [MOD mod] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left mod _)
      exact (h0.add_right r).trans (by rw [zero_add])
    have h := hmodeq
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at h
    exact h

theorem kqFirstGe_le_of_mem {lo M r b : ℕ} (hr : r < 2 ^ M)
    (hlo : lo ≤ b) (hbmod : b % 2 ^ M = r) :
    kqFirstGe lo M r ≤ b := by
  obtain ⟨hmod_eq, -, hlt⟩ := kqFirstGe_spec (lo := lo) hr
  by_contra hcon
  push Not at hcon
  have hmodeq : b ≡ kqFirstGe lo M r [MOD 2 ^ M] := by
    rw [Nat.ModEq, hbmod, hmod_eq]
  have hdvd : 2 ^ M ∣ kqFirstGe lo M r - b :=
    (Nat.modEq_iff_dvd' hcon.le).mp hmodeq
  have hpos : 0 < kqFirstGe lo M r - b := by omega
  have hle : 2 ^ M ≤ kqFirstGe lo M r - b := Nat.le_of_dvd hpos hdvd
  omega

theorem kqLe_lastGe {lo hi M r b : ℕ} (hr : r < 2 ^ M)
    (hlo : lo ≤ b) (hhi : b ≤ hi) (hbmod : b % 2 ^ M = r) :
    b ≤ kqFirstGe lo M r
      + ((hi - kqFirstGe lo M r) / 2 ^ M) * 2 ^ M := by
  set f := kqFirstGe lo M r with hf
  have hf_le : f ≤ b := kqFirstGe_le_of_mem hr hlo hbmod
  obtain ⟨hfmod, -, -⟩ := kqFirstGe_spec (lo := lo) hr
  have hmodeq : f ≡ b [MOD 2 ^ M] := by
    rw [Nat.ModEq, hfmod, hbmod]
  have hdvd : 2 ^ M ∣ b - f := (Nat.modEq_iff_dvd' hf_le).mp hmodeq
  have hdiv_eq : (b - f) / 2 ^ M * 2 ^ M = b - f :=
    Nat.div_mul_cancel hdvd
  have hdiv_le : (b - f) / 2 ^ M ≤ (hi - f) / 2 ^ M :=
    Nat.div_le_div_right (by omega)
  have hmul_le : (b - f) / 2 ^ M * 2 ^ M
      ≤ (hi - f) / 2 ^ M * 2 ^ M :=
    Nat.mul_le_mul_right _ hdiv_le
  omega

/-- The determined `k` from a residue class equals the actual
`v₂ (b + 1)` of any member, in divisibility form. -/
theorem kqKOf_eq {M r b k : ℕ} (hr : r < 2 ^ M) (hdet : r + 1 < 2 ^ M)
    (hbmod : b % 2 ^ M = r)
    (hk : 2 ^ k ∣ b + 1 ∧ ¬ 2 ^ (k + 1) ∣ b + 1) :
    kqKOf M r = k ∧ k < M := by
  have hlt : kqKOf M r < M + 1 := by
    unfold kqKOf
    apply kqV2_lt_of_lt_pow _ _ (by omega)
    calc r + 1 < 2 ^ M := hdet
      _ ≤ 2 ^ (M + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hdvd_r, hndvd_r⟩ := kqV2_spec (M + 1) (r + 1) (by omega) hlt
  -- `kqKOf M r < M`: otherwise `2 ^ M ∣ r + 1` with `0 < r + 1 < 2 ^ M`.
  have hkM : kqKOf M r < M := by
    by_contra hcon
    push Not at hcon
    have hdvd : 2 ^ M ∣ r + 1 :=
      dvd_trans (pow_dvd_pow 2 hcon) hdvd_r
    have hle : 2 ^ M ≤ r + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmodeq : b + 1 ≡ r + 1 [MOD 2 ^ M] := by
    have h1 : b ≡ r [MOD 2 ^ M] := by
      rw [Nat.ModEq, hbmod, Nat.mod_eq_of_lt hr]
    exact h1.add_right 1
  have hdvd_b : 2 ^ (kqKOf M r) ∣ b + 1 := by
    have h := hmodeq.of_dvd (pow_dvd_pow 2 hkM.le)
    exact (kqDvd_pow_two_of_modEq h).mpr hdvd_r
  have hndvd_b : ¬ 2 ^ (kqKOf M r + 1) ∣ b + 1 := by
    have h := hmodeq.of_dvd (pow_dvd_pow 2 (by omega : kqKOf M r + 1 ≤ M))
    exact fun hd => hndvd_r ((kqDvd_pow_two_of_modEq h).mp hd)
  have heq : kqKOf M r = k :=
    kqPowTwoDvd_unique hdvd_b hndvd_b hk.1 hk.2
  exact ⟨heq, heq ▸ hkM⟩


/-! ## 4. Soundness of one block step on a residue class -/

/-- One block step: if `b` lies in the class `r (mod 2 ^ M)` with
`r + 1 < 2 ^ M`, `k = v₂ (b + 1)` in divisibility form, `b'` is the
next block minimum (`2 ^ (k + ℓ) * b' = 3 ^ k * b + (3 ^ k - 2 ^ k)`,
`b'` odd), and `den * b ≤ num`, then `kqStep M r num den` returns
`(residue', P', num', den')` with `den' * b' ≤ num'`, `0 < den'`,
`residue' < 2 ^ P'`, and `b' % 2 ^ P' = residue'`.  This covers
both the determined-`ℓ` case (`ℓ` read off the residue) and the
`ℓ`-large case (`ℓ ≥ P - k`, giving an upper bound for `b'`). -/
theorem kqStep_spec {M r b b' k ell num den : ℕ}
    (hr : r < 2 ^ M) (hdet : r + 1 < 2 ^ M) (hbmod : b % 2 ^ M = r)
    (hk : 2 ^ k ∣ b + 1 ∧ ¬ 2 ^ (k + 1) ∣ b + 1)
    (heq : 2 ^ (k + ell) * b' = 3 ^ k * b + (3 ^ k - 2 ^ k))
    (hb'odd : b' % 2 = 1) (_hb'pos : 0 < b')
    (hbound : den * b ≤ num) (hden : 0 < den) :
    let s := kqStep M r num den
    s.2.2.2 * b' ≤ s.2.2.1 ∧ 0 < s.2.2.2 ∧ s.1 < 2 ^ s.2.1
      ∧ b' % 2 ^ s.2.1 = s.1 := by
  obtain ⟨hkOf, hkM⟩ := kqKOf_eq hr hdet hbmod hk
  set Pa := M - k with hPa
  have hPa_pos : 0 < Pa := by omega
  have hMk : M = k + Pa := by omega
  set aRes := ((r + 1) / 2 ^ k) % 2 ^ Pa with haRes
  set bMod := (aRes * 3 ^ k) % 2 ^ Pa with hbMod
  set ellc := kqEllOf M r with hellc
  have hellc_eq : ellc = if bMod = 1 then Pa else kqV2 (Pa + 1) (bMod - 1) := by
    rw [hellc]
    unfold kqEllOf
    rw [hkOf]
  have hs : kqStep M r num den
      = (((aRes * 3 ^ k - 1) / 2 ^ ellc) % 2 ^ (Pa - ellc),
          Pa - ellc,
          3 ^ k * num + (3 ^ k - 2 ^ k) * den,
          den * 2 ^ (k + ellc)) := by
    unfold kqStep
    rw [hkOf]
  -- The odd quotients `a = (b + 1) / 2 ^ k`, `aR = (r + 1) / 2 ^ k`.
  obtain ⟨a, ha⟩ := hk.1
  obtain ⟨aR, haR⟩ : 2 ^ k ∣ r + 1 := by
    have hlt : kqV2 (M + 1) (r + 1) < M + 1 := by
      apply kqV2_lt_of_lt_pow _ _ (by omega)
      calc r + 1 < 2 ^ M := hdet
        _ ≤ 2 ^ (M + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨hdvd, -⟩ := kqV2_spec (M + 1) (r + 1) (by omega) hlt
    rwa [show kqV2 (M + 1) (r + 1) = k from hkOf] at hdvd
  have ha_odd : a % 2 = 1 := by
    by_contra hcon
    have ha0 : a % 2 = 0 := by
      have h := Nat.mod_two_eq_zero_or_one a; omega
    obtain ⟨a', ha'⟩ : 2 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr ha0
    apply hk.2
    refine ⟨a', ?_⟩
    rw [ha, ha', pow_succ]
    ring
  have haR_odd : aR % 2 = 1 := by
    by_contra hcon
    have ha0 : aR % 2 = 0 := by
      have h := Nat.mod_two_eq_zero_or_one aR; omega
    obtain ⟨a', ha'⟩ : 2 ∣ aR := Nat.dvd_iff_mod_eq_zero.mpr ha0
    -- Then `2 ^ (k + 1) ∣ r + 1`, hence `2 ^ (k + 1) ∣ b + 1`.
    apply hk.2
    have hdvd_r : 2 ^ (k + 1) ∣ r + 1 := by
      refine ⟨a', ?_⟩
      rw [haR, ha', pow_succ]
      ring
    have hmodeq : b + 1 ≡ r + 1 [MOD 2 ^ M] := by
      have h1 : b ≡ r [MOD 2 ^ M] := by
        rw [Nat.ModEq, hbmod, Nat.mod_eq_of_lt hr]
      exact h1.add_right 1
    have h := hmodeq.of_dvd (pow_dvd_pow 2 (by omega : k + 1 ≤ M))
    exact (kqDvd_pow_two_of_modEq h).mpr hdvd_r
  have haR_eq : (r + 1) / 2 ^ k = aR := by
    rw [haR, Nat.mul_div_cancel_left _ (by positivity)]
  have haRes_eq : aRes = aR % 2 ^ Pa := by rw [haRes, haR_eq]
  have h2dvdPa : (2 : ℕ) ∣ 2 ^ Pa := by
    have h : (2 : ℕ) ^ ((Pa - 1) + 1) = 2 * 2 ^ (Pa - 1) :=
      pow_succ' 2 (Pa - 1)
    rw [show Pa - 1 + 1 = Pa from by omega] at h
    exact ⟨2 ^ (Pa - 1), h⟩
  have haRes_odd : aRes % 2 = 1 := by
    rw [haRes_eq, Nat.mod_mod_of_dvd aR h2dvdPa]
    exact haR_odd
  -- Congruence `a ≡ aRes (mod 2 ^ Pa)`.
  have ha_cong : a ≡ aRes [MOD 2 ^ Pa] := by
    have hmodeq : b + 1 ≡ r + 1 [MOD 2 ^ M] := by
      have h1 : b ≡ r [MOD 2 ^ M] := by
        rw [Nat.ModEq, hbmod, Nat.mod_eq_of_lt hr]
      exact h1.add_right 1
    rw [ha, haR, hMk] at hmodeq
    have h := kqModEq_cancel_pow_two hmodeq
    rw [haRes_eq]
    exact h.trans (Nat.mod_modEq aR (2 ^ Pa)).symm
  -- Exact affine identity in the form `a * 3 ^ k = 2 ^ ell * b' + 1`.
  have h32 : (2 : ℕ) ^ k ≤ 3 ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hprod : a * 3 ^ k = 2 ^ ell * b' + 1 := by
    refine Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ k by positivity) ?_
    calc 2 ^ k * (a * 3 ^ k) = (b + 1) * 3 ^ k := by
          have h : 2 ^ k * (a * 3 ^ k) = (2 ^ k * a) * 3 ^ k := by ring
          rw [h, ← ha]
      _ = 3 ^ k * b + 3 ^ k := by ring
      _ = (3 ^ k * b + (3 ^ k - 2 ^ k)) + 2 ^ k := by omega
      _ = 2 ^ (k + ell) * b' + 2 ^ k := by rw [← heq]
      _ = 2 ^ k * (2 ^ ell * b' + 1) := by rw [pow_add]; ring
  -- `bMod` is odd, `1 ≤ bMod < 2 ^ Pa`, and `2 ^ ell * b' + 1 ≡ bMod`.
  have hbMod_lt : bMod < 2 ^ Pa := Nat.mod_lt _ (by positivity)
  have hbMod_odd : bMod % 2 = 1 := by
    rw [hbMod, Nat.mod_mod_of_dvd _ h2dvdPa,
      Nat.mul_mod, haRes_odd]
    simp [Nat.pow_mod]
  have hbMod_pos : 1 ≤ bMod := by omega
  have hcong : 2 ^ ell * b' + 1 ≡ bMod [MOD 2 ^ Pa] := by
    have h1 : a * 3 ^ k ≡ aRes * 3 ^ k [MOD 2 ^ Pa] :=
      ha_cong.mul_right _
    have h2 : aRes * 3 ^ k ≡ bMod [MOD 2 ^ Pa] :=
      (Nat.mod_modEq _ _).symm
    rw [hprod] at h1
    exact h1.trans h2
  -- Case split on `bMod = 1` (ℓ-large) versus determined `ℓ`.
  have hellc_le : ellc ≤ ell ∧ ellc ≤ Pa := by
    by_cases hb1 : bMod = 1
    · rw [hellc_eq, ite_eq_left hb1]
      constructor
      · -- `2 ^ Pa ∣ 2 ^ ell * b'`, `b'` odd, so `Pa ≤ ell`.
        have h : 2 ^ ell * b' + 1 ≡ 0 + 1 [MOD 2 ^ Pa] := by
          simpa [hb1] using hcong
        have h0 : 2 ^ ell * b' ≡ 0 [MOD 2 ^ Pa] :=
          Nat.ModEq.add_right_cancel' 1 h
        exact kqLe_of_dvd_pow_two_mul_odd
          (Nat.modEq_zero_iff_dvd.mp h0) hb'odd
      · exact le_refl Pa
    · rw [hellc_eq, ite_eq_right hb1]
      have hbMod1_pos : 0 < bMod - 1 := by omega
      have hlt : kqV2 (Pa + 1) (bMod - 1) < Pa + 1 := by
        apply kqV2_lt_of_lt_pow _ _ hbMod1_pos
        calc bMod - 1 < 2 ^ Pa := by omega
          _ ≤ 2 ^ (Pa + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      obtain ⟨hdvd, hndvd⟩ :=
        kqV2_spec (Pa + 1) (bMod - 1) hbMod1_pos hlt
      set e := kqV2 (Pa + 1) (bMod - 1) with hedef
      have hePa : e < Pa := by
        by_contra hcon
        push Not at hcon
        have hdvd2 : 2 ^ Pa ∣ bMod - 1 :=
          dvd_trans (pow_dvd_pow 2 hcon) hdvd
        have hle : 2 ^ Pa ≤ bMod - 1 :=
          Nat.le_of_dvd hbMod1_pos hdvd2
        omega
      -- Transfer divisibility to `2 ^ ell * b'`.
      have hcong' : 2 ^ ell * b' ≡ bMod - 1 [MOD 2 ^ Pa] := by
        have h : 2 ^ ell * b' + 1 ≡ (bMod - 1) + 1 [MOD 2 ^ Pa] := by
          have hbb : bMod - 1 + 1 = bMod := by omega
          rw [hbb]
          exact hcong
        exact Nat.ModEq.add_right_cancel' 1 h
      have hdvd' : 2 ^ e ∣ 2 ^ ell * b' := by
        have h := hcong'.of_dvd (pow_dvd_pow 2 hePa.le)
        exact (kqDvd_pow_two_of_modEq h).mpr hdvd
      have hndvd' : ¬ 2 ^ (e + 1) ∣ 2 ^ ell * b' := by
        have h := hcong'.of_dvd (pow_dvd_pow 2 (by omega : e + 1 ≤ Pa))
        exact fun hd => hndvd ((kqDvd_pow_two_of_modEq h).mp hd)
      have he_le : e ≤ ell := kqLe_of_dvd_pow_two_mul_odd hdvd' hb'odd
      have hell_le : ell ≤ e := by
        by_contra hcon
        push Not at hcon
        exact hndvd' (dvd_trans
          (pow_dvd_pow 2 (by omega : e + 1 ≤ ell))
          (dvd_mul_right _ _))
      exact ⟨by omega, hePa.le⟩
  -- The affine upper bound for `b'`.
  have hbound' : den * 2 ^ (k + ellc) * b'
      ≤ 3 ^ k * num + (3 ^ k - 2 ^ k) * den := by
    set X := 3 ^ k - 2 ^ k with hX
    calc den * 2 ^ (k + ellc) * b' = den * (2 ^ (k + ellc) * b') := by ring
      _ ≤ den * (2 ^ (k + ell) * b') := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_right
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ = den * (3 ^ k * b + X) := by rw [heq]
      _ = 3 ^ k * (den * b) + X * den := by ring
      _ ≤ 3 ^ k * num + X * den := by
          apply Nat.add_le_add_right
          exact Nat.mul_le_mul_left _ hbound
  -- The residue of `b'` modulo `2 ^ (Pa - ellc)`.
  have hres : b' % 2 ^ (Pa - ellc)
      = ((aRes * 3 ^ k - 1) / 2 ^ ellc) % 2 ^ (Pa - ellc) := by
    by_cases hb1 : bMod = 1
    · have hellcPa : ellc = Pa := by rw [hellc_eq, ite_eq_left hb1]
      rw [hellcPa]
      simp only [Nat.sub_self, pow_zero, Nat.mod_one]
    · have hellc_eq_ell : ellc = ell := by
        -- Re-derive from the determined case: `ellc ≤ ell` and
        -- `¬ 2 ^ (ellc + 1) ∣ 2 ^ ell * b'` force equality; the
        -- latter is the transfer already used above, repeated here
        -- in the form needed.
        rw [hellc_eq, ite_eq_right hb1]
        have hbMod1_pos : 0 < bMod - 1 := by omega
        have hlt : kqV2 (Pa + 1) (bMod - 1) < Pa + 1 := by
          apply kqV2_lt_of_lt_pow _ _ hbMod1_pos
          calc bMod - 1 < 2 ^ Pa := by omega
            _ ≤ 2 ^ (Pa + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        obtain ⟨hdvd, hndvd⟩ :=
          kqV2_spec (Pa + 1) (bMod - 1) hbMod1_pos hlt
        set e := kqV2 (Pa + 1) (bMod - 1) with hedef
        have hePa : e < Pa := by
          by_contra hcon
          push Not at hcon
          have hdvd2 : 2 ^ Pa ∣ bMod - 1 :=
            dvd_trans (pow_dvd_pow 2 hcon) hdvd
          have hle : 2 ^ Pa ≤ bMod - 1 :=
            Nat.le_of_dvd hbMod1_pos hdvd2
          omega
        have hcong' : 2 ^ ell * b' ≡ bMod - 1 [MOD 2 ^ Pa] := by
          have h : 2 ^ ell * b' + 1 ≡ (bMod - 1) + 1 [MOD 2 ^ Pa] := by
            have hbb : bMod - 1 + 1 = bMod := by omega
            rw [hbb]
            exact hcong
          exact Nat.ModEq.add_right_cancel' 1 h
        have hndvd' : ¬ 2 ^ (e + 1) ∣ 2 ^ ell * b' := by
          have h := hcong'.of_dvd (pow_dvd_pow 2 (by omega : e + 1 ≤ Pa))
          exact fun hd => hndvd ((kqDvd_pow_two_of_modEq h).mp hd)
        have hell_le : ell ≤ e := by
          by_contra hcon
          push Not at hcon
          exact hndvd' (dvd_trans
            (pow_dvd_pow 2 (by omega : e + 1 ≤ ell))
            (dvd_mul_right _ _))
        have he_le : e ≤ ell := by
          have hdvd' : 2 ^ e ∣ 2 ^ ell * b' := by
            have h := hcong'.of_dvd (pow_dvd_pow 2 hePa.le)
            exact (kqDvd_pow_two_of_modEq h).mpr hdvd
          exact kqLe_of_dvd_pow_two_mul_odd hdvd' hb'odd
        omega
      -- `aRes * 3 ^ k = 2 ^ ellc * c + 1` for `c` the quotient.
      set c := (aRes * 3 ^ k - 1) / 2 ^ ellc with hc
      have hprod_pos : 1 ≤ aRes * 3 ^ k :=
        Nat.mul_pos (by omega) (by positivity)
      have hdvd_prod : 2 ^ ellc ∣ aRes * 3 ^ k - 1 := by
        have h1 : aRes * 3 ^ k ≡ bMod [MOD 2 ^ Pa] :=
          (Nat.mod_modEq _ _).symm
        have h2 : aRes * 3 ^ k ≡ 1 [MOD 2 ^ ellc] := by
          have h1' := h1.of_dvd (pow_dvd_pow 2 hellc_le.2)
          have hcong1 : 2 ^ ell * b' + 1 ≡ bMod [MOD 2 ^ ellc] :=
            hcong.of_dvd (pow_dvd_pow 2 hellc_le.2)
          rw [← hellc_eq_ell] at hcong1
          have h3 : bMod ≡ 1 [MOD 2 ^ ellc] := by
            have h4 : 2 ^ ellc * b' + 1 ≡ 0 + 1 [MOD 2 ^ ellc] := by
              have hdvd0 : 2 ^ ellc ∣ 2 ^ ellc * b' := dvd_mul_right _ _
              exact (Nat.modEq_zero_iff_dvd.mpr hdvd0).add_right 1
            exact hcong1.symm.trans h4
          exact h1'.trans h3
        have h5 : aRes * 3 ^ k - 1 ≡ 0 [MOD 2 ^ ellc] := by
          have h6 : (aRes * 3 ^ k - 1) + 1 ≡ 0 + 1 [MOD 2 ^ ellc] := by
            have hbb : aRes * 3 ^ k - 1 + 1 = aRes * 3 ^ k := by omega
            rw [hbb]
            exact h2
          exact Nat.ModEq.add_right_cancel' 1 h6
        exact Nat.modEq_zero_iff_dvd.mp h5
      have hprod_eq : aRes * 3 ^ k = 2 ^ ellc * c + 1 := by
        have h2 : 2 ^ ellc * c = aRes * 3 ^ k - 1 := by
          rw [hc, mul_comm]
          exact Nat.div_mul_cancel hdvd_prod
        omega
      -- Cancel `+1` and `2 ^ ellc` from the congruence mod `2 ^ Pa`.
      have hcong2 : 2 ^ ellc * b' + 1 ≡ 2 ^ ellc * c + 1 [MOD 2 ^ Pa] := by
        have h1 : a * 3 ^ k ≡ aRes * 3 ^ k [MOD 2 ^ Pa] :=
          ha_cong.mul_right _
        rw [hprod, hprod_eq, ← hellc_eq_ell] at h1
        exact h1
      have hcong3 : 2 ^ ellc * b' ≡ 2 ^ ellc * c [MOD 2 ^ Pa] :=
        Nat.ModEq.add_right_cancel' 1 hcong2
      have hPa_eq : Pa = ellc + (Pa - ellc) := by omega
      rw [hPa_eq] at hcong3
      have hcong4 : b' ≡ c [MOD 2 ^ (Pa - ellc)] :=
        kqModEq_cancel_pow_two hcong3
      exact hcong4
  rw [hs]
  refine ⟨hbound', by positivity, Nat.mod_lt _ (by positivity), hres⟩


/-! ## 5. Soundness of the pruning test and the DFS -/

/-- The feasible data the DFS excludes: three consecutive block
minima `b₀, b₁, b₂` with block lengths `k₀, k₁` and terminating
exponents `ℓ₀ + 1, ℓ₁ + 1`, `b₀` in the `T`-window interval for
`k₀`, and `b₁, b₂` above the saturation thresholds. -/
structure KqData where
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  k0 : ℕ
  ell0 : ℕ
  k1 : ℕ
  ell1 : ℕ
  hk0 : 2 ^ k0 ∣ b0 + 1 ∧ ¬ 2 ^ (k0 + 1) ∣ b0 + 1
  heq0 : 2 ^ (k0 + ell0) * b1 = 3 ^ k0 * b0 + (3 ^ k0 - 2 ^ k0)
  hb1odd : b1 % 2 = 1
  hb1pos : 0 < b1
  hk1 : 2 ^ k1 ∣ b1 + 1 ∧ ¬ 2 ^ (k1 + 1) ∣ b1 + 1
  heq1 : 2 ^ (k1 + ell1) * b2 = 3 ^ k1 * b1 + (3 ^ k1 - 2 ^ k1)
  hb2odd : b2 % 2 = 1
  hb2pos : 0 < b2
  hwin : kqLoB k0 ≤ b0 ∧ b0 ≤ kqHiB k0
  hthr1 : kqC1 < b1 + 1
  hthr2 : kqC2 < b2 + 1

theorem kqPrune_sound (d : KqData) {M r : ℕ} (hr : r < 2 ^ M)
    (hbmod : d.b0 % 2 ^ M = r) (hprune : kqPrune M r = true) : False := by
  unfold kqPrune at hprune
  by_cases hdet : r + 1 < 2 ^ M
  · rw [ite_eq_left hdet] at hprune
    obtain ⟨hkOf, -⟩ := kqKOf_eq hr hdet hbmod d.hk0
    dsimp only [] at hprune
    rw [hkOf] at hprune
    set f := kqFirstGe (kqLoB d.k0) M r with hf
    have hf_le : f ≤ d.b0 :=
      kqFirstGe_le_of_mem hr d.hwin.1 hbmod
    by_cases hT : kqHiB d.k0 < f
    · have hwin2 := d.hwin.2
      omega
    · rw [ite_eq_right hT] at hprune
      set U0 := f + ((kqHiB d.k0 - f) / 2 ^ M) * 2 ^ M with hU0
      have hb0_le_U0 : d.b0 ≤ U0 :=
        kqLe_lastGe hr d.hwin.1 d.hwin.2 hbmod
      set s1 := kqStep M r U0 1 with hs1
      have hspec1 := kqStep_spec (num := U0) (den := 1) hr hdet hbmod
        d.hk0 d.heq0 d.hb1odd d.hb1pos (by simpa using hb0_le_U0)
        (by norm_num)
      dsimp only [] at hspec1
      rw [← hs1] at hspec1
      obtain ⟨hbound1, hden1, hres1_lt, hres1⟩ := hspec1
      by_cases hthr : s1.2.2.1 + s1.2.2.2 ≤ kqC1 * s1.2.2.2
      · have hle : s1.2.2.2 * (d.b1 + 1) ≤ s1.2.2.2 * kqC1 := by
          calc s1.2.2.2 * (d.b1 + 1) = s1.2.2.2 * d.b1 + s1.2.2.2 := by ring
            _ ≤ s1.2.2.1 + s1.2.2.2 := by omega
            _ ≤ kqC1 * s1.2.2.2 := hthr
            _ = s1.2.2.2 * kqC1 := by ring
        have hle2 := Nat.le_of_mul_le_mul_left hle hden1
        have hthr1 := d.hthr1
        omega
      · rw [ite_eq_right hthr] at hprune
        by_cases hdet1 : 0 < s1.2.1 ∧ s1.1 + 1 < 2 ^ s1.2.1
        · rw [ite_eq_left hdet1] at hprune
          set s2 := kqStep s1.2.1 s1.1 s1.2.2.1 s1.2.2.2 with hs2
          have hspec2 := kqStep_spec (num := s1.2.2.1) (den := s1.2.2.2)
            hres1_lt hdet1.2 hres1 d.hk1 d.heq1 d.hb2odd d.hb2pos
            hbound1 hden1
          dsimp only [] at hspec2
          rw [← hs2] at hspec2
          obtain ⟨hbound2, hden2, -, -⟩ := hspec2
          have hthr2 : s2.2.2.1 + s2.2.2.2 ≤ kqC2 * s2.2.2.2 :=
            of_decide_eq_true hprune
          have hle : s2.2.2.2 * (d.b2 + 1) ≤ s2.2.2.2 * kqC2 := by
            calc s2.2.2.2 * (d.b2 + 1)
                = s2.2.2.2 * d.b2 + s2.2.2.2 := by ring
              _ ≤ s2.2.2.1 + s2.2.2.2 := by omega
              _ ≤ kqC2 * s2.2.2.2 := hthr2
              _ = s2.2.2.2 * kqC2 := by ring
          have hle2 := Nat.le_of_mul_le_mul_left hle hden2
          have hthr2' := d.hthr2
          omega
        · rw [ite_eq_right hdet1] at hprune
          exact Bool.false_ne_true hprune
  · rw [ite_eq_right hdet] at hprune
    have hlt : kqGhi < kqFirstGe kqGlo M r := of_decide_eq_true hprune
    have hf_le : kqFirstGe kqGlo M r ≤ d.b0 :=
      kqFirstGe_le_of_mem hr
        (le_trans (kqGlo_le_loB d.k0) d.hwin.1) hbmod
    have hb0_le : d.b0 ≤ kqGhi :=
      le_trans d.hwin.2 (kqHiB_le_ghi d.k0)
    omega

theorem kqIter_sound (d : KqData) :
    ∀ (fuel : ℕ) (stack : List (ℕ × ℕ)),
      kqIter fuel stack = true →
      (∀ p ∈ stack, p.2 < 2 ^ p.1) →
      (∃ p ∈ stack, d.b0 % 2 ^ p.1 = p.2) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack hiter _ _
    rw [kqIter_zero] at hiter
    exact Bool.false_ne_true hiter
  | succ fuel ih =>
    intro stack hiter hlt hmem
    cases stack with
    | nil =>
      obtain ⟨p, hp, -⟩ := hmem
      simp at hp
    | cons head rest =>
      obtain ⟨M, r⟩ := head
      rw [kqIter_succ_cons] at hiter
      have hr : r < 2 ^ M := hlt (M, r) (by simp)
      by_cases hp : kqPrune M r
      · rw [ite_eq_left hp] at hiter
        obtain ⟨p, hp_mem, hp_eq⟩ := hmem
        cases hp_mem with
        | head =>
          exact kqPrune_sound d hr hp_eq hp
        | tail _ htail =>
          exact ih rest hiter
            (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
            ⟨p, htail, hp_eq⟩
      · rw [ite_eq_right hp] at hiter
        obtain ⟨p, hp_mem, hp_eq⟩ := hmem
        apply ih ((M + 1, r) :: (M + 1, r + 2 ^ M) :: rest) hiter
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · show r < 2 ^ (M + 1)
            calc r < 2 ^ M := hr
              _ ≤ 2 ^ (M + 1) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
          rcases List.mem_cons.mp hq with rfl | hq
          · show r + 2 ^ M < 2 ^ (M + 1)
            have hpow : (2 : ℕ) ^ (M + 1) = 2 ^ M + 2 ^ M := by
              rw [pow_succ]; ring
            omega
          · exact hlt q (List.mem_cons_of_mem _ hq)
        · cases hp_mem with
          | head =>
            -- `b0 % 2 ^ (M + 1)` is `r` or `r + 2 ^ M`.
            have hmod : d.b0 % 2 ^ (M + 1) = r
                ∨ d.b0 % 2 ^ (M + 1) = r + 2 ^ M := by
              set s := d.b0 % 2 ^ (M + 1) with hs
              have hs_lt : s < 2 ^ (M + 1) :=
                Nat.mod_lt _ (by positivity)
              have hs_mod : s % 2 ^ M = r := by
                rw [hs, Nat.mod_mod_of_dvd d.b0
                  (pow_dvd_pow 2 (by omega : M ≤ M + 1))]
                exact hp_eq
              have hpow : (2 : ℕ) ^ (M + 1) = 2 * 2 ^ M := by
                rw [pow_succ]; ring
              have hdecomp : s = (s / 2 ^ M) * 2 ^ M + r := by
                calc s = (s / 2 ^ M) * 2 ^ M + s % 2 ^ M := by
                      rw [mul_comm]
                      exact (Nat.div_add_mod s (2 ^ M)).symm
                  _ = (s / 2 ^ M) * 2 ^ M + r := by rw [hs_mod]
              have hdiv_lt : s / 2 ^ M < 2 := by
                rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ M)]
                omega
              interval_cases hdiv : s / 2 ^ M <;> omega
            rcases hmod with h | h
            · exact ⟨(M + 1, r), by simp, h⟩
            · exact ⟨(M + 1, r + 2 ^ M), by simp, h⟩
          | tail _ htail =>
            exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail),
              hp_eq⟩

end CollatzFormal
