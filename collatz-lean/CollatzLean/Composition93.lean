/-
Track A, 30 December 2026 (architecture session): the single
composition theorem for `m_loc ≥ 93` (architecture audit,
30.12.2026, findings 1 and 3).

`m_loc_ge_93_of_standardVerification` composes, in one statement:

* `VerificationConversion.citedVerification_two_pow_71_of_standard`:
  the cited verification in literature form,
  `StandardVerification (2 ^ 71)`, gives the accelerated form
  `CitedVerification (2 ^ 71)`;
* `PredVerification.min_gt_of_verification` /
  `pred_gt_of_verification`: that plus nontriviality
  (`∃ j, x j ≠ 1`) derives `hmin`/`hpred` at `2 ^ 71` — they are
  proved inside, not assumed;
* `KqExclusion.m_loc_ge_93_of_cited` (which itself composes the
  extra5 chains / `m_loc ≥ 92` assembly with the `K = q`
  exclusion at `m_loc = 92`).

The remaining hypotheses are exactly the cited / paper inputs,
each explicit:

(i) `StandardVerification (2 ^ 71)` — cited computational
    verification, literature form (every `0 < n < 2 ^ 71` reaches
    `1` under the standard map); not proved here;
(ii) nontriviality of the cycle;
(iii) the Simons–de Weger opening `700000000000 ≤ K` and
    upper-bound formula `K < 14784/10000 * m * (log₂ 3) ^ m`,
    stated only for `1 ≤ m ≤ 91` at the actual `m_loc = m`.
    CITATION CAVEAT (30.12.2026 night): this uniform `∀ m ≤ 91`
    form is NOT a verbatim theorem of Simons--de Weger.  Their
    Theorem 3(d) (2010 v1.44, as cited by Hercher) gives the
    formula for `91 ≤ m ≤ 515619` (hence also at 92/93/94, which
    `hKq92` below uses on paper); for `78 ≤ m ≤ 90` the constant
    is stronger (`1.3993`); for `m ≤ 75` there are no nontrivial
    cycles; at `m = 76, 77` there are explicit candidates with
    `K ≈ 1.18e17`, above the formula.  The uniform form follows
    only together with the `2^71` verification (the 76/77
    candidates have `x_min ≈ 6e18 < 2^71`) and a range argument.
    It is a legitimate explicit hypothesis, but must not be
    described as a clean cited input.  See REFERENCES.md [6].
    (the `1 ≤ m` form: no cited input is instantiated at
    `m_loc = 0`, which is impossible for an accelerated cycle by
    `m_loc_pos_of_cycle`, and where the upper-bound formula would
    demand `K < 0`);
(iv) `hKq92`: `m_loc = 92 → K = plateauK0` (paper, 29.12 20:00,
    modulo the cited `X₀ = 2 ^ 71`, the cited upper bound, and
    the segment bound; not formalized here);
(v) `hTwin92`: the `T`-window at a smallest block when
    `m_loc = 92`, in the weakened interface form: only for block
    presentations tied to the actual cycle `x` via
    `hn_mem : ∀ i < 92, ∃ j, n i = x j` and the `S`-identity
    `hsum_T : ∑ i ∈ range 92, T i = ∑ j ∈ range K, 1 / (x j)`,
    and under `K = plateauK0` — exactly the situation the paper
    derivation (modulo the cited `X₀`) addresses.  It does not
    quantify over presentations unrelated to `x`.

Conclusion: `93 ≤ m_loc`, i.e.
`93 ≤ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card`.
This is conditional on the cited / paper inputs above; it is not
a proof of the Collatz conjecture, and no novelty claim is made.

Imports: specific modules only, never all of Mathlib.
-/

import CollatzLean.KqExclusion
import CollatzLean.VerificationConversion
import CollatzLean.Extra5Assembly
import Mathlib.Tactic.Linarith

namespace CollatzFormal

open Finset

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/-- Single composition theorem: `93 ≤ m_loc` for a nontrivial
accelerated cycle, modulo exactly the cited / paper inputs
(i)–(v) in the file header.  `hmin`/`hpred` at `2 ^ 71` are
derived inside from `StandardVerification (2 ^ 71)` +
nontriviality, not assumed; the Simons–de Weger opening and
upper-bound formula are assumed only in the `1 ≤ m ≤ 91` form at
the actual `m_loc` (a composite form, stronger than the source
verbatim -- see the citation caveat in the file header); `hTwin92` is the weakened, cycle-tied
interface form.  Conditional on those inputs; not a proof of the
Collatz conjecture. -/
theorem m_loc_ge_93_of_standardVerification {K : ℕ} (hK : 1 ≤ K)
    (x : ℕ → ℕ)
    (hxodd : ∀ i, (x i) % 2 = 1) (hxpos : ∀ i, 0 < x i)
    (hstep : ∀ i, x (i + 1) = accel (x i))
    (hperiod : ∀ i, x (i + K) = x i)
    (hnontriv : ∃ j, x j ≠ 1)
    (hstd : StandardVerification (2 ^ 71))
    (hopening : ∀ m : ℕ, 1 ≤ m → m ≤ 91 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      700000000000 ≤ K)
    (hupper : ∀ m : ℕ, 1 ≤ m → m ≤ 91 →
      (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card = m →
      (K : ℝ) < 14784 / 10000 * (m : ℝ) * (Real.logb 2 3) ^ m)
    (hKq92 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        = 92 → K = plateauK0)
    (hTwin92 : (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card
        = 92 → ∀ (n k : ℕ → ℕ) (T : ℕ → ℝ),
        (∀ i < 92, 0 < n i) → (∀ i < 92, (n i) % 2 = 1) →
        (∀ i < 92, 1 ≤ k i) → (∀ i < 92, 2 ^ (k i) ∣ n i + 1) →
        (∑ i ∈ range 92, k i = K) →
        (∀ i < 92, Real.logb 2 ((n ((i + 1) % 92) : ℝ) + 1)
          ≤ 317 / 200 * Real.logb 2 ((n i : ℝ) + 1)) →
        (∀ i < 92, n ((i + 1) % 92) = accel^[k i] (n i)) →
        (∀ i < 92, ∀ t < k i - 1, accelExp (accel^[t] (n i)) = 1) →
        (∀ i < 92, 2 ≤ accelExp (accel^[k i - 1] (n i))) →
        (∀ i < 92, T i
          = ∑ t ∈ range (k i), 1 / ((accel^[t] (n i) : ℕ) : ℝ)) →
        (∀ i < 92, ∃ j, n i = x j) →
        (∑ i ∈ range 92, T i) = ∑ j ∈ range K, 1 / (x j : ℝ) →
        K = plateauK0 →
        ∃ i0, i0 < 92 ∧ (∀ i < 92, n i0 ≤ n i)
          ∧ 48839 / 100000 / (2 : ℝ) ^ 71 ≤ T i0
          ∧ T i0 ≤ 63049 / 100000 / (2 : ℝ) ^ 71) :
    93 ≤ (filter (fun j => 2 ≤ accelExp (x j)) (range K)).card := by
  -- Cited verification, literature form → accelerated form.
  have hV : CitedVerification (2 ^ 71) :=
    citedVerification_two_pow_71_of_standard hstd
  -- `hmin`/`hpred` derived, not assumed (cast `((2^71 : ℕ) : ℝ)`
  -- vs `(2 : ℝ)^71` discharged as in `Extra5Assembly`).
  have hmin : ∀ j, (2 : ℝ) ^ 71 < (x j : ℝ) := by
    intro j
    have h := min_gt_of_verification hK x hxodd hxpos hstep hperiod
      hnontriv hV j
    norm_num at h ⊢
    linarith
  have hpred : ∀ (y k : ℕ), (∃ j, y = x j) → 1 ≤ k → 2 ^ k ∣ y + 1 →
      3 ≤ accelExp (accel^[k - 1] y) →
      (2 : ℝ) ^ 71 + 1 ≤ (((y - 1) / 2 : ℕ) : ℝ) := by
    intro y k hy hk hdvd hterm
    have h := pred_gt_of_verification hK x hxodd hxpos hstep hperiod
      hnontriv hV y k hy hk hdvd hterm
    norm_num at h ⊢
    linarith
  -- `1 ≤ m_loc` from the dynamics, so the cited opening / upper
  -- bound are only ever instantiated in their `1 ≤ m ≤ 91` form.
  have hmpos : 1 ≤ (filter (fun j => 2 ≤ accelExp (x j))
      (range K)).card :=
    m_loc_pos_of_cycle hK x hxodd hxpos hstep hperiod
  exact m_loc_ge_93_of_cited hK x hxodd hxpos hstep hperiod
    (fun hm91 => hopening _ hmpos hm91 rfl)
    hmin hpred
    (fun hm91 => hupper _ hmpos hm91 rfl)
    hKq92 hTwin92

/-- Adversarial control: the trivial cycle fails nontriviality, so
it cannot enter `m_loc_ge_93_of_standardVerification` (its
`m_loc = 1`; cf. `trivial_cycle_fails_nontriviality` in
`Extra5Assembly.lean`, restated here against this headline's
hypothesis shape). -/
theorem trivial_cycle_fails_composition_nontriviality :
    ¬ ∃ j : ℕ, (fun _ : ℕ => 1) j ≠ 1 :=
  trivial_cycle_fails_nontriviality

end CollatzFormal

-- Axiom check: only the standard axioms should appear.
#print axioms CollatzFormal.m_loc_ge_93_of_standardVerification
#print axioms CollatzFormal.trivial_cycle_fails_composition_nontriviality
