# Track C — adversarial audit of Bridge.lean (30 Dec 2026, extra session)

Scope: try to break `segment_bound_of_cycle` / `segment_bound_of_blocks`
(`collatz-lean/CollatzLean/Bridge.lean`, 417 lines) against the trivial
cycle, the `3n−1` positive cycles 5 and 17, the negative cycles
`−1, −5, −17`, axiom/sorry audit, and hidden-weakening audit vs
`HercherSegment.hercher_segment_bound` (`SegmentBound.lean`).
No existing Lean file was edited. Scratch artifacts:
`reports/audit_bridge_2026-12-30/audit_controls.py` (exact rationals, asserts,
ALL CHECKS PASSED), `reports/audit_bridge_2026-12-30/Audit.lean` +
`Audit_output.txt` (formal controls + axiom prints, exit 0).
No proof/novelty claim. **Verdict: no soundness flaw found.** The two
external inputs `hmin`/`hpred` are exactly where the content lives, as
the journal says; three precision findings (F1–F3) below are about
statement strength/usability, not correctness.

Exact signature audited (`#check`, Audit_output.txt):
`hpred : ∀ y k, (∃ j, y = x j) → 1 ≤ k → 2^k ∣ y + 1 →
3 ≤ accelExp (accel^[k-1] y) → X0 + 1 ≤ ↑((y-1)/2)` — note the code has
natural division `(((y-1)/2 : ℕ) : ℝ)`, while the Bridge header and the
08:00 track-C report write `((y-1)/2 : ℝ)`. Equal for odd `y`, and every
`y` in scope is a cycle value (odd), so this is notation only (F3).

## 1. Trivial cycle control — hmin is the unique blocker

Cycle `x ≡ 1`, `K = 1`: `accelExp 1 = 2`, one block `n=1, k=1, ell=1,
T=1`, reciprocal sum `1` (python + `trivial_cycle_one_block`).

- `cycle_blocks_exist` hypotheses: all satisfied.
- Abstract H0–H6 (block data, cyclic): H0 ✓, H2 `1 < 3` ✓,
  H3 `1 ≤ (3−3·(2/3))/1 = 1` ✓ (equality), H4 `(1/2)(3/2)·1 = 3/4 ≤ 1` ✓,
  H5/H6 vacuous (`ell=1`, `k≠3`). **H1 is the sole failure, iff
  `X0 ≥ 1`** (python, exact; formalized `audit_trivial_hmin_fails`).
- `hpred` is **vacuous for every `X0`**, including `2^71`: the only
  `k ≥ 1` with `2^k ∣ 2` is `k=1`, and `accelExp 1 = 2 < 3`
  (formalized `audit_trivial_hpred_vacuous`). So `hpred` carries no
  nontriviality content by itself; at `X0 = 2^71` the conclusion would
  be false (`1 < (170/54)/2^71` is false) and `hmin` is the *only*
  hypothesis preventing a false derivation. Journal claim confirmed
  and sharpened.
- Non-vacuity: at `X0 = 1/2` every hypothesis holds and the theorem
  applies, giving `m = 1` and `1 < 170/27`
  (formalized `audit_trivial_applies`). So `segment_bound_of_cycle`
  and `segment_bound_of_blocks` are not vacuous.

## 2. `3n−1` controls — correctly rejected at three independent layers

`accel_-(x) = (3x−1)/2^{v2(3x−1)}`. Exact block data (python):

| cycle | blocks `(n, k, ell, T)` | recip sum |
|---|---|---|
| `[5,7]`, exps `[1,2]` | `(5, 2, 1, 12/35)` | `12/35 ≈ 0.3429` |
| `[17,25,37,55,41,61,91]`, exps `[1,1,1,2,1,1,4]` | `(17,4,1,24914/172975)`, `(41,3,3,11783/227591)` | `≈ 0.1958` |

Layer 1 — `segment_bound_of_cycle`: `hxodd/hxpos/hperiod` hold, but
`hstep` fails at the first step (`accel_+ 5 = 1 ≠ 7`,
`accel_+ 17 = 13 ≠ 25`; formalized `audit_accel_five/seventeen`;
full `accel_+` images `[1,11]` and `[13,19,7,83,31,23,137]`).
`hmin` holds iff `X0 < 5` resp. `X0 < 17`. Literal `hpred`:
`[5,7]` has trigger `(y=5, k=1, accelExp_+ 5 = 4, pred=2)`, so it
holds iff `X0 ≤ 1` — it already fails at `X0 = 4` where `hmin` holds
(formalized `audit_hpred_fails_at_five`). `[17,…]` triggers
`(37,1,pred 18), (55,3,pred 27), (61,1,pred 30)`, holds iff
`X0 ≤ 17`; at `X0 = 16` both `hmin` and literal `hpred` hold and
`hstep` is the sole blocker. So `hpred` alone is not sign-discriminating
at small `X0`; the dynamics hypothesis is.

Layer 2 — `segment_bound_of_blocks` on the minus block data
(literal `accel_+` in `hrun/hterm/hTdef/hnext`): `hnpos/hnodd/hk1/hH1`
hold (small `X0`), but `hrun, hdvd, hTdef, hnext` all fail for both
cycles, and `hterm` also fails for the 17-cycle (literal ell values
`[1]` and `[1,0]`; the `0` would break H0). Block-form `hpred` is
vacuously true on minus data — again, other hypotheses do the rejecting.

Layer 3 — abstract H0–H6 with sign-flipped ell: H0, H2 hold;
**H3 and H4 fail for both cycles, at every `X0`** (X0-independent):
5-cycle `T=12/35 > 1/3 = H3 rhs`, H4 lhs `45/8 > 5`;
17-cycle `T₀≈0.14403 > 65/459≈0.14161`, `T₁≈0.05177 > 19/369≈0.05149`,
H4 lhs `1377/32 ≈ 43.03 > 41`. H5 for the `ell=3` block `n=41` is
`2X0 ≤ 41`; H6 is vacuous (the `k=3` block has `ell=3`, the `ell=1`
block has `k=4`). So the abstract hypotheses are genuinely
sign-sensitive through the growth/reciprocal bounds — the segment
bound cannot be transplanted to `3n−1` even abstractly. (The numeric
conclusion still holds at small `X0`, e.g. `0.1958 < 89/288` at
`X0=16`; it is just not derivable via H0–H6. No false statement
anywhere.)

The `ell ≥ 2` predecessor condition: only block `n=41, k=3, ell=3`,
sign-flipped predecessor `pred_- = (41+1)/2 = 21`, `17 < 21 < 41`,
`accel_-` orbit `21 → 31 → 23 → 17` merges into the cycle (python;
shortcut form `C^5(41) = C^4(21) = 34` per track B). Minimality
(global min 17) does not force `pred > X0` for `X0 ≥ 21`, and the
verification analogue is false there — exactly the journal's
counterexample, re-verified. In Bridge this is correctly packaged as
the unproved hypothesis `hpred`, not derived.

Negative cycles: `−1` (exp 1, `ell=0`, no terminating block, `m=0`),
`−5/−7`, `−17…−91` are negations of the `3n−1` cycles. They are not
typeable in `segment_bound_of_cycle` (`x : ℕ → ℕ`, `hxpos`) nor in
`SegmentBound` (`n : ℕ → ℕ`, H1 `X0 < n i`); with `|n|` the block data
is the `3n−1` data above and H3/H4 fail. The `3n−1` trivial cycle `1`
has exp 1, no blocks. No false application.

## 3. Axiom / sorry audit

- `lake env lean Audit.lean` (exit 0): `#print axioms` for
  `segment_bound_of_cycle`, `segment_bound_of_blocks`,
  `block_reciprocal_le_sharp`, `block_reciprocal_lt`,
  `block_growth_of_ell_eq_one`, `exists_odd_a_of_terminating`,
  `hercher_segment_bound`, `hercher_corollary13`, `cycle_blocks_exist`,
  `hercher_H5/H6_of_predecessor_gt`, `affine_identity_k_eq_three`,
  `accel_iterate_merge_predecessor`: all exactly
  `[propext, Classical.choice, Quot.sound]`; `extSeq_succ`: `[propext]`.
  No `sorryAx`, no `Lean.ofReduceBool`.
- Grep over all `CollatzLean/*.lean`: no `sorry`/`admit`/`native_decide`
  outside comments (`no \`sorry\`` in headers), no `axiom` declarations.
- `lake build` re-run by me: at session start `Build completed
  successfully (4683 jobs)`, exit 0. Mid-audit the parallel track added
  `PredVerification.lean` to the root and the full build transiently
  failed on that in-progress file (not edited by me);
  `lake build CollatzLean.Bridge` passed throughout (4652 jobs).
  Final re-run: `Build completed successfully (4685 jobs)`, exit 0.

## 4. Hidden-weakening audit

Conclusion strength: **faithful**. `segment_bound_of_blocks` concludes
exactly `hercher_segment_bound`'s bound with `T := extSeq m T`, same
constant `((97·m₁+73)/54)/X0`, all `m₁, s`. `segment_bound_of_cycle`
adds `m = #{j<K | 2 ≤ accelExp (x j)}` (pinned, not just existential),
`∑_{i<m} T i = ∑_{j<K} 1/x j`, the segment bound, and the full bound
`∑_{j<K} 1/x j < ((97m+73)/54)/X0` as a direct conjunct. No constant
was weakened anywhere.

H0–H6 instantiation, checked line by line against `SegmentBound.lean`
variables (`hk, hell, hH1…hH6`, in that order — the 8 goals in Bridge
match): `ell i := accelExp (accel^[extSeq k i − 1] (extSeq n i)) − 1`
(terminating exponent minus one; natural subtraction is safe because
`hterm : 2 ≤ terminating exponent` is in hand wherever `ell` is
unfolded — H0 from `hterm`, H4 `ell=1 → exponent=2` uses `hterm`,
H5/H6 `ell≥2 → exponent≥3` is `hpred`'s antecedent verbatim).
Index alignment: `extSeq_succ : extSeq m f (i+1) = f ((i%m+1)%m)`
matches `hnext`'s cyclic index, including wrap `m−1 → 0`; `k i`
includes the peak, `T i` sums `t < k i` (peak included, next minimum
excluded). H6's predecessor is correctly taken at the *next* block
(`hpred ((i%m+1)%m)`) with the affine identity at block `i` — the
most likely off-by-one, and it is right. H5 uses `X0+1 ≤ pred` to get
`X0 < pred` (stronger input than needed); H2 is strict via the sharp
H3; H4's growth lemma is the exact identity
`accel^[k] n = (1/2)(3/2)^k (n+1) − 1/2 ≥ (1/2)(3/2)^k n` in
inequality form. Guards `hm : 0 < m` and `hX0 : 0 < X0` are
load-bearing (without `hm`, all `∀ i < 0` hypotheses are vacuous and
`T` is unconstrained — the statement would be false; reasoning, not
formalized). Junk values of `n k T` at indices `≥ m` are discarded by
`extSeq`, as intended.

Does any hypothesis secretly assume the conclusion? No. `hmin` alone
gives only `∑ 1/x j < K/X0` (`K` vs `≈1.8·m`, and `K/m` is not
bounded a priori); `hpred` gives exactly the H5/H6 lower bounds.
Neither is the segment bound in disguise — but both are, at
`X0 = 2^71`, precisely the cited-verification content, as labelled.

### Findings (precision, not soundness)

- **F1 (existential `T` not identified).** The conclusion of
  `segment_bound_of_cycle` existentially quantifies `T` and pins only
  `∑_{i<m} T i`; it does not state `T i =` block reciprocal sum, and
  `n, k, ell` are not exported at all. The journal's "bound every
  segment of block reciprocal sums" is true of the constructed
  witness, but a downstream user of the statement alone cannot
  identify the segment sums as block sums. Anyone needing per-block
  data must compose `cycle_blocks_exist` + `segment_bound_of_blocks`
  directly. The full-sum bound (the intended use) is unaffected.
- **F2 (`hpred`/`hmin` stronger than used).** `hpred` quantifies over
  *all* cycle values `y` and all `k` with `2^k ∣ y+1`, though the
  proof invokes it only at block minima; `hmin` quantifies over all
  cycle values though H1 needs only block minima. This is not a
  hidden falsehood: a trigger forces `k = v2(y+1)` (checked for odd
  `y < 200000`; in general `exists_odd_a_of_terminating` gives the
  odd cofactor), so Lemma 9's merge applies at any such `y` and the
  same verification argument discharges the stronger form. But
  whoever formalizes `pred_gt_of_verification` must prove this
  stronger `∀ y k` form, or first weaken `hpred` to block form.
- **F3 (`X0+1 ≤ pred` vs `pred > X0`; division notation).** For
  non-integer real `X0`, `hpred` is strictly stronger than "predecessor
  exceeds `X0`" (e.g. `X0 = 20.5`, `pred = 21`). Exact at the intended
  integer `X0 = 2^71`. Header/report notation `((y-1)/2 : ℝ)` vs code
  `(((y-1)/2 : ℕ) : ℝ)`: equal on odd `y`, notation only.

Also noted: H6's tight path (`k=3, ell=1, ell_next≥2`) is exercised by
no known cycle control (vacuous in all of §1–2); its only concrete
test remains `affine_identity_seven` in `HercherLemma9.lean`. This is
inherent — there is no known nontrivial `3n+1` cycle to test on.

## Tested / proved / failed / next

- **Tested:** trivial, `3n−1` 5/17, negative `−1/−5/−17`, `3n−1`
  trivial — at cycle, block, and abstract-H layers, exact rationals
  (`audit_controls.py`, ALL CHECKS PASSED); formal controls in
  `Audit.lean` (exit 0); axiom prints for 14 declarations; grep;
  `lake build` ×3 (4683 → transient parallel-track failure → 4685,
  exit 0; Bridge target 4652 jobs throughout).
- **Proved (in scratch, not library):** `hpred` vacuous at trivial
  cycle for all `X0`; `hmin` fails there for `X0 ≥ 1`; theorem
  applies at trivial cycle with `X0 = 1/2` (non-vacuous);
  `accel 5 = 1`, `accelExp 5 = 4`, `accel 17 = 13`; literal `hpred`
  false at `X0 = 4` for any `x` with `x 0 = 5`.
- **Failed to break:** no counterexample, no false application, no
  weakened constant, no index misalignment, no extra axioms. The
  bridge is exactly as strong as claimed, modulo `hmin`/`hpred`.
- **Next:** formalize `pred_gt_of_verification` against the *stronger*
  `∀ y k` form of `hpred` (F2) or weaken `hpred` first; consider
  exporting `T i =` block-sum identification in
  `segment_bound_of_cycle` if downstream needs segments (F1); then
  instantiate `X0 = 2^71` and connect to the `m_loc ≥ 92` chain.
