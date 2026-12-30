# Track C — 29 Dec 2026, early afternoon (extra10)

## Choice: (a) tight δ enclosure, not (b) extra5 level

Justification: (a) closes an entire hypothesis group of
`m91_final_of_cycle` with **no cited inputs at all** — it is pure
analysis + exact rational arithmetic, and Mathlib already contains
the atanh partial-sum bounds with rigorous remainder
(`Real.sum_range_le_log_div`, `Real.log_div_le_sum_range_add` in
`Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean`). (b) is a
multi-level bootstrap chain (m₂ = 47, 67, 77, 82, 86, 88, 91 plus
exclusion of m_loc ≤ 90) that would still rest on the cited
Thm 14 / Lemma 9 segment bound, so one session would at best
partially formalize it while leaving the same cited core. (a)
removes one of the three remaining hypothesis groups outright;
after it, only two remain (below).

Exact statements needed (read from `CycleBlocks.lean`,
`m91_final_of_cycle`, hypotheses `hL`/`hR`):

- `12261796429850908150604 / 7736332199829210068325 < Real.logb 2 3`
- `Real.logb 2 3 + 19 / 10^44 < 325919355854421968365 / 205632218873398596256`

Note the left side is the tight one: δ − pL/qL ≈ 4.131·10⁻⁴⁵,
much tighter than the right gap pR/qR − δ ≈ 6.245·10⁻⁴³
(pR/qR − δ − 19·10⁻⁴⁴ ≈ 4.345·10⁻⁴³). Decimal values from
mpmath at 60 digits — orientation only, not part of the proof.

## What was proved (Lean, no sorry)

New file `collatz-lean/CollatzLean/DeltaEnclosure.lean`
(278 lines, 9 theorems, imports `CollatzLean.CycleBlocks` +
`Mathlib.Analysis.SpecialFunctions.Log.Deriv` only; added to
library root `CollatzLean.lean`):

1. `log_two_series_bounds` — atanh series at x = 1/3
   ((1+x)/(1−x) = 2), n = 48 terms:
   `2·S ≤ log 2 ≤ 2·S + 2·(1/3)^97/(1−(1/3)^2)`,
   S = ∑_{i<48} (1/3)^(2i+1)/(2i+1). Enclosure width
   (9/4)·3⁻⁹⁷ ≈ 1.179·10⁻⁴⁶. Remainder is Mathlib's rigorous
   bound, not a truncation heuristic.
2. `log_three_half_series_bounds` — x = 1/5 (ratio 3/2), n = 33:
   analogous enclosure of `log (3/2)`, width ≈ 3.074·10⁻⁴⁷.
3. `key_left`, `key_right` — the two exact rational inequalities
   that bridge series bounds to the Farey constants:
   - `(pL/qL − 1)·(log 2 upper) < (log (3/2) lower)`,
     margin ≈ 2.795·10⁻⁴⁵ (ln units);
   - `(log (3/2) upper) < (pR/qR − 1 − 19/10^44)·(log 2 lower)`,
     margin ≈ 3.011·10⁻⁴³.
   Proved by `norm_num [Finset.sum_range_succ]` expanding the
   explicit partial sums and cross-multiplying exactly
   (denominators ~10⁴⁶ and ~10²³ against certificate constants
   ~10²²; no `decide` on huge terms — `decide` on the ℚ form was
   tried in scratch and gets stuck on the Finset sum, as expected).
   Each `norm_num` takes seconds; whole module builds in ~6 s.
4. `delta_left`, `delta_right`, `delta_enclosure` — exactly
   `hL` and `hR` above, via `log 3 = log 2 + log (3/2)`
   (`log_three_eq`, from `Real.log_div`) and `log 2 > 0`.
   δ is the actual `Real.logb 2 3`, not an abstract variable.
5. `m91_final_of_cycle_of_plateau_upper` — assembly with the
   enclosure discharged: actual accelerated cycle (odd positive
   x, x(i+1) = accel (x i), period K ≥ 1) with m_loc = 91
   (exactly 91 terminating steps per period) gives `False`
   modulo exactly the two hypotheses below.
6. `m_loc_ne_91_of_plateau_upper` — contrapositive form
   (card ≠ 91), with the caveat in its docstring that the plateau
   hypothesis was itself derived assuming m_loc = 91 modulo
   cited inputs, so this is not yet unconditional m_loc ≠ 91.

## Verification

- `lake build CollatzLean.DeltaEnclosure`: passes (~6 s).
- Full `lake build`: **passes, 4665 jobs**, no `sorryAx` anywhere
  in the log; no `sorry` string in the new file.
- `#print axioms` on all 9 new theorems: only `propext`,
  `Classical.choice`, `Quot.sound`.
- Exact-rational pre-check script
  `experiments/track-c/trackC_2026-12-29_extra10.py` (Python `Fraction`, asserts both
  key inequalities, prints margins/widths above): ran,
  ALL EXACT CHECKS PASSED. This is a computational check /
  orientation; the Lean `norm_num` proofs are the proof.
- One build error encountered and fixed en route: rewriting
  `3 = 2·(3/2)` also rewrote the 3 inside `3/2` on the RHS of
  `log_three_eq`; replaced by `Real.log_div` + `linarith`.
- Note: library root already contained an import of
  `CollatzLean.NegativeCycles` added by a parallel track during
  this session; left untouched, full build passes with it.

## Hypotheses remaining afterward (exactly)

For `m91_final_of_cycle_of_plateau_upper`, two explicit
hypotheses, both cited-input groups, neither smuggled:

1. **Extra5 plateau** `plateauK0 ≤ K`
   (plateauK0 = 205632218873398596256), itself modulo cited:
   Simons–de Weger opening K > 7·10¹¹, verification X₀ = 2⁷¹
   (not rechecked), segment bound Thm 14 / Lemma 9, exclusion
   of m_loc ≤ 90.
2. **Cited Simons–de Weger upper-bound formula**
   `K < 14784/10000 · 91 · (log₂ 3)^91`.

The tight δ enclosure is **no longer a hypothesis**. Hercher's
Theorem 21 is not used. This is still not a formal m_loc ≥ 92
end-to-end (that also needs m_loc ≤ 90 excluded inside item 1,
and the plateau derived rather than assumed), and not a proof
of the Collatz conjecture; divergent trajectories untouched.

## Next step

Formalize the extra5 bootstrap level (option (b)) modulo
Thm 14 / Lemma 9 as an explicit hypothesis — now the only
structural gap besides the cited SdW formula. The Farey-step
machinery (`farey_certificate_denominator`) and counting core
already exist, so each bootstrap level is: segment bound
(hypothesis) → error bound → Farey denominator jump. Levels
m₂ = 47…91 and the m_loc ≤ 90 exclusion are the work; the
exact rational data is in `experiments/track-a/trackA_2026-12-29_extra5.py`.
Alternatively, state the SdW upper bound / opening / X₀ /
Thm 14–Lemma 9 as named cited-hypothesis theorems so the full
conditional statement `m_loc ≥ 92` modulo a single explicit
cited-inputs bundle can be assembled and quoted precisely.
