# Track B — Negative integers and their three known cycles
## 29 December 2026, extra session 10 (early afternoon)

Labels used throughout: **proved** (on paper here or in Lean),
**computationally checked**, **idea/heuristic**, **cited**.
Nothing here proves that the three known negative cycles are the only
ones, or that every negative orbit reaches one; that is conjectured,
not proved (see §4).

Files produced:
- `collatz-lean/CollatzLean/NegativeCycles.lean` (215 lines), wired into
  `collatz-lean/CollatzLean.lean` like the other modules.
- `experiments/track-b/trackB_2026-12-29_extra10.py` (281 lines), run in full:
  `ALL CHECKS PASSED` (~4.6 s).
- This report. `proof_notes.md` was not edited.

---

## 1. Lean formalization — proved formally

`NegativeCycles.lean` defines the Collatz map on all of `ℤ`, computably:

```lean
def collatzInt (n : Int) : Int :=
  if n % 2 = 0 then n / 2 else 3 * n + 1
```

Parity/division on negatives: `n % 2` is `Int.emod`, which returns `0`
or `1` also for negative `n` (`(-1) % 2 = 1`, `(-2) % 2 = 0`), and
`n / 2` is `Int.ediv`, exact when `n` is even. So no sign case-split is
needed and concrete cycles verify by kernel computation (`decide`).
Imports are three specific Mathlib modules only
(`Mathlib.Algebra.Ring.Int.Defs`, `Mathlib.Algebra.Ring.Parity` for
`Even`/`Odd`, `Mathlib.Logic.Function.Iterate` for `f^[k]`); never all
of Mathlib.

Proved, no `sorry` in code (`grep sorry` hits only a comment):

- `collatzInt_of_emod_eq_zero/one`, `collatzInt_of_even`
  (`Even n → collatzInt n = n / 2`), `collatzInt_of_odd`
  (`Odd n → collatzInt n = 3n + 1`).
- `collatzInt_neg_of_neg` and `collatzInt_iterate_neg_of_neg`:
  negativity is preserved under iteration (a negative orbit never
  reaches `0` or a positive integer). `collatzInt_zero`: `0` is a
  fixed point.
- The three cycles, each in three forms — list mapped to its rotation,
  `Nodup`, period return, and minimality of the period
  (no `0 < k < period` with `collatzInt^[k] start = start`):
  - `negCycle1 = [-1, -2]`, period 2;
  - `negCycle2 = [-5, -14, -7, -20, -10]`, period 5;
  - `negCycle3 = [-17, -50, -25, -74, -37, -110, -55, -164, -82, -41,
    -122, -61, -182, -91, -272, -136, -68, -34]`, period 18.
- Accelerated (odd-to-odd) data `negCycle1/2/3_accel`: the equations
  `2^a * y = 3x + 1` for each odd term, with exponents `[1]`, `[1,2]`,
  `[1,1,1,2,1,1,4]` respectively; and `negCycles_pow_lt`:
  `2^1 < 3^1`, `2^3 < 3^2`, `2^11 < 3^7` — the reversed cycle
  inequality of §3, in the three concrete cases.

Verification: `lake env lean CollatzLean/NegativeCycles.lean` clean;
`lake build` of the whole library succeeded (4665 jobs).
`#print axioms` on the main theorems: the cycle theorems
(`negCycle*_map`, `negCycle*_period`) depend on **no axioms at all**
(pure computation); `negCycle*_minimal_period`, `collatzInt_of_even/odd`,
`collatzInt_neg_of_neg` depend only on the standard
`propext, Classical.choice, Quot.sound`. No `sorryAx` anywhere.

Not formalized: that these are the only negative cycles (open), and the
general negative cycle equation of §3 (proved on paper below, not in
Lean).

## 2. Basin check to −10^8 — computationally checked

`experiments/track-b/trackB_2026-12-29_extra10.py` first verifies the three cycles exactly
(Python integers/`Fraction`s: each step, odd terms, exponents, and
`∏(3 + 1/x_i) = 2^A` exactly), then classifies every start in
`[-10^8, -1]` by an embedded C program (exact `int64` arithmetic with
overflow guards, memoised basin + distance-to-cycle; distance = steps
to first reach a cycle element, cycle elements have distance 0).
The C core was cross-checked against an independent pure-Python brute
force at `N = 100000`: identical basin counts (33030 / 32104 / 34866),
identical distance sum (7,241,497) and maximum (333 at −85,463).

Results for all 100,000,000 starts in `[-10^8, -1]` — **every start
reaches one of the three known cycles**; no exceptions, no fourth
cycle or non-terminating walk encountered:

| basin | starts | share |
|---|---|---|
| −1 cycle (period 2) | 32,697,318 | 32.6973% |
| −5 cycle (period 5) | 32,470,805 | 32.4708% |
| −17 cycle (period 18) | 34,831,877 | 34.8319% |

- Longest transient: **756 steps**, from start **−80,545,041**.
- Mean distance to a cycle: 144.7130 steps.
  Starts with distance ≥ 100: 77,518,485; ≥ 200: 16,109,809;
  ≥ 300: 1,784,052; ≥ 400: 152,482; ≥ 500: 9,595.
- Most negative excursion during the walks: −2,202,792,547,401,488
  (≈ −2.2·10^15, first seen walking from −75,567,105) — far inside
  `int64`, so the exactness guard never came close to triggering.
- Total walk steps in the memoised sweep: 236,284,179.

Observations (**idea/heuristic**, not proved): the three basins split
the negative integers into near-thirds, with the −17 basin consistently
the largest (≈34.8% at both 10^5 and 10^8, vs ≈32.7% / ≈32.5%).
Whether limiting basin densities exist, and what they are, is not
proved here. This is a finite check, not a proof for all negatives.

## 3. Where the positive cycle-bound argument breaks — proved on paper

### 3.1 The cycle equation, sign reversed

For odd negative `x`, `3x + 1` is even and `≤ −2`, so it factors
uniquely as `2^a·y` with `a ≥ 1` and `y` odd negative (same 2-adic
argument as `Connection.lean`, sign carried along). A negative cycle
with odd terms `x_1,…,x_m`, exponents `a_i`, `A = Σa_i`, satisfies
`2^{a_i}·x_{i+1} = 3x_i + 1` cyclically. Multiplying and cancelling
`∏x_i ≠ 0` gives exactly the positive-side equation

    2^A = ∏ (3 + 1/x_i).                                        (*)

The algebra does not break; the **sign of `1/x_i`** does. For `x_i`
odd negative, `1/x_i ∈ [−1, 0)`, so each factor is **positive but
strictly less than 3**:

- `x_i = −1`: factor exactly `2`;
- `x_i ≤ −3`: factor in `[8/3, 3)` (value `8/3` at `x_i = −3`,
  tending to `3` from below as `x_i → −∞`).

Hence, **proved**:

    2^A < 3^m,   i.e.   A/m < log2(3) ≈ 1.584963,

the exact reverse of the positive conclusion `2^A > 3^m`. The three
known cycles: `(m, A) = (1,1), (2,3), (7,11)`, with
`2 < 3`, `8 < 9`, `2048 < 2187` (also in Lean, `negCycles_pow_lt`).

Cleanest formulation of where positivity enters (**proved**): composing
the affine steps gives `x ↦ (3^m·x + C)/2^A` with
`C = Σ_{j} 3^{m−1−j}·2^{a_1+…+a_j} > 0` depending only on the
exponents. A cycle point satisfies `x·(2^A − 3^m) = C > 0`, so
`sign(x) = sign(2^A − 3^m)`: positive cycles need `2^A > 3^m`,
negative cycles need `2^A < 3^m`, and `2^A = 3^m` is impossible.
Positivity is used precisely to pick the sign of `2^A − 3^m`.

### 3.2 What the equation does force for negative cycles

All **proved** here from (*) (exact integer table verified by the
script):

1. **`m = 1` is classified on both signs.** `x·(2^a − 3) = 1` forces
   `x = 1, a = 2` or `x = −1, a = 1`. So the only 1-odd-term cycles
   are the positive trivial cycle and `−1 ↔ −2`.
2. **For `m ≥ 2`, no `x_i` equals `−1`** (the accelerated map sends
   `−1 ↦ −1`, so the cycle would be constant). Hence all `x_i ≤ −3`
   and every factor is `≥ 8/3`:
   `(8/3)^m ≤ 2^A < 3^m`, i.e.
   `log2(8/3) ≈ 1.415037 ≤ A/m < log2(3) ≈ 1.584963` —
   `A/m` approximates `log2(3)` **from below**, in an interval of
   length `m·log2(9/8) ≈ 0.170·m` (positive side: from above, length
   `≈0.152·m`).
3. **Coarse exclusions:** `m = 3` and `m = 5` admit no integer `A`
   (`4.245 ≤ A < 4.755`; `7.075 ≤ A < 7.925`) and are impossible.
   `A` is forced for `m = 2,4,6,8,10` (`A = 3,6,9,12,15 = 3m/2`);
   `m = 7` allows `A ∈ {10,11}` (the −17 cycle has `A = 11`).
   For every `m ≥ 6` some `A` is allowed (interval length `> 1`), so
   coarse inequalities alone exclude nothing further — exactly as on
   the positive side, where they exclude only `m = 1,2,4`.
4. **Approximation quality from below.** With `y_i = |x_i|`,
   `y_min = min|x_i|` (term closest to zero), `y_max = max|x_i|`:
   `0 < log2(3) − A/m = −(1/m)·Σ log2(1 − 1/(3y_i))`, and using
   `t ≤ −ln(1−t) ≤ (9/8)t` for `t = 1/(3y_i) ≤ 1/9`,
   `1/(3·ln2·y_max) ≤ log2(3) − A/m ≤ 3/(8·ln2·y_min) ≈ 0.541/y_min`.
   Mirror image of the positive `0 < A/m − log2(3) < 0.481/x_min`.
5. **An analogue of `9·x_min ≤ 4m·3^m` survives, with a better
   constant.** From `2^A = 3^m·∏(1 − 1/(3y_i))`: the deficit
   `1 − 2^A/3^m` is `≥ 3^{−m}` (since `3^m − 2^A ≥ 1` is a positive
   integer) and `≤ Σ 1/(3y_i) ≤ m/(3·y_min)` (using
   `∏(1−t_i) ≥ 1 − Σt_i` for `t_i ∈ [0,1]`). Hence
   **`y_min ≤ m·3^{m−1}`**, vs the positive `x_min ≤ (4m/3)·3^{m−1}`.
   It is not the bound that breaks — it is its *use*: on the positive
   side, computation below `2^71` forces `x_min` huge and hence `m`
   huge; on the negative side the known cycles have `y_min = 1, 5, 17`,
   so small `m` is perfectly consistent with the bound. Combined with
   our check: a hypothetical fourth negative cycle has all elements
   `< −10^8` (an element in `[−10^8,−1]` would have to reach a known
   cycle, but a cycle element reaches only itself), so `y_min > 10^8`
   and `m·3^{m−1} > 10^8`, forcing **`m ≥ 16`**
   (`15·3^14 = 71,744,535 ≤ 10^8 < 229,582,512 = 16·3^15`), and
   `log2(3) − A/m < 0.541·10^{−8}`. Weak, but the same
   Farey/continued-fraction machinery as Track A would apply from
   below given a larger verified bound; not pursued here.

### 3.3 Which steps of the Lean `cycle_bound` proof use positivity

Reading `CycleBound.lean` against a hypothetical negative analogue:

- The statement itself is over `Nat`; `x_min` as "minimum" is the
  wrong extremum for negatives — the meaningful quantity is
  `y_min = min|x_i|`, i.e. the **maximum** `x_i` (closest to zero).
  The conclusion `9·x_min ≤ 4m·3^m` for the most negative term would
  be vacuous.
- `hlower`: `∏(3x_i) < ∏(3x_i + 1)` via `Finset.prod_lt_prod₀` needs
  nonneg factors. For negatives `3x_i + 1 > 3x_i` still, but both are
  negative and `|3x_i + 1| = 3|x_i| − 1 < 3|x_i|`; the product
  comparison reverses in absolute value, which is exactly
  `2^A < 3^m` instead of `3^m + 1 ≤ 2^A`.
- Cancelling `P = ∏x_i` (`Nat.lt_of_mul_lt_mul_right`, `hPpos`):
  for negatives `sign(P) = (−1)^m`, so cancellation flips the
  inequality when `m` is odd.
- `hupper`: the factorwise `X·(3x_i + 1) ≤ x_i·(3X + 1)` and
  `Finset.prod_le_prod₀` need `0 ≤` factors and `X ≤ x_i` in the
  positive order; both fail for negatives.
- The rational tail (`u = 1/(3X) > 0`, Bernoulli,
  `(1 − u^2)^m ≤ 1`, multiplying through by `1 − m·u ≥ 0`) is
  sign-sensitive throughout; with `X < 0`, `u < 0` and the chain of
  inequalities does not survive. The deficit argument in 3.2(5) is
  the correct negative replacement.

### 3.4 Why small cycles exist here but not positively

**Proved part:** the factor `3 + 1/x` is `< 3` for negative `x`, so a
small product of such factors can land exactly on a power of two
below `3^m`: `2`, `(14/5)·(20/7) = 8`, and the `m = 7` product
`= 2048`. The extreme case is `x = −1`, whose factor is exactly `2`,
a power of two, giving an `m = 1` cycle — just as `x = +1` (factor
`4 = 2^2`) gives the positive trivial cycle. For positive `x ≥ 3`
every factor exceeds `3`, so `2^A` must sit just above `3^m` with
`A/m` just above `log2(3)`, and the exact divisibility
`x = C/(2^A − 3^m)` with consistent `v2` pattern has no small
solutions (checked exhaustively to `m ≤ 20` in earlier sessions;
in general open).

**Cited/equivalent viewpoint:** negating conjugates the negative
`3x+1` dynamics to the positive `3x−1` dynamics
(`C(−n) = −g(n)` for `g(n) = n/2` or `3n−1`), whose three cycles
through `1, 5, 17` are classical. The `−1` in `3x−1` shrinks odd
steps, which is the intuitive reason extra small cycles fit.

## 4. Literature status — cited, not overclaimed

- **Cited:** Kaneda, *Two remarks on the Collatz cycle conjecture*
  (arXiv:1010.6206): extending the Collatz map to `ℤ` gives five known
  cycles (`0`, `1→4→2→1`, and the three negative ones above), and the
  *generalized cycle conjecture* asserts these five are the only
  cycles on `ℤ`. It is a conjecture, not a theorem.
- Accordingly: "these are the only negative cycles" and "every
  negative integer reaches one of them" are **open**. Our §2 check to
  `−10^8` and the `m ≥ 16` consequence for a hypothetical fourth cycle
  are finite/conditional statements, far from the conjecture. A
  divergent negative orbit (`|x| → ∞`) is likewise not excluded by
  anything here; the heuristic drift is the same as on the positive
  side (**idea/heuristic**).

## 5. Summary

- **Proved formally (Lean, no `sorry`, standard axioms only):**
  `collatzInt` on `ℤ`; even/odd characterizations; negativity
  preserved; the three negative cycles with exact minimal periods
  2, 5, 18; their accelerated data and `2^A < 3^m` instances.
  `lake build` passed (4665 jobs).
- **Computationally checked:** every start in `[−10^8, −1]` reaches
  one of the three cycles; basins 32.6973% / 32.4708% / 34.8319%;
  longest transient 756 steps from −80,545,041; mean distance
  144.7130. C core cross-validated against pure Python at `10^5`.
- **Proved on paper:** cycle equation `2^A = ∏(3 + 1/x_i)` with
  factors in `[8/3, 3)` (or `2` at `x = −1`), hence `2^A < 3^m` and
  `A/m < log2(3)`; `sign(x) = sign(2^A − 3^m)` via `x(2^A−3^m) = C > 0`
  is the exact point where positivity enters; `m = 1` classified;
  `m = 3, 5` impossible; `log2(8/3) ≤ A/m < log2(3)` for `m ≥ 2`;
  approximation from below `≤ 0.541/y_min`; analogue bound
  `y_min ≤ m·3^{m−1}`; hence a fourth cycle would need `m ≥ 16`
  given the `10^8` check. The specific positivity-dependent steps of
  the Lean `cycle_bound` proof are identified in §3.3.
- **Failed / not done:** no proof that the three cycles are all, no
  exclusion of divergent negative orbits, no basin-density result;
  the general negative cycle equation is not formalized in Lean.
- **Next step suggested:** formalize the negative cycle equation and
  `y_min ≤ m·3^{m−1}` in Lean (mirror of `Connection.lean` +
  deficit argument), or push the basin bound / apply Track A's
  Farey machinery from below to raise the `m ≥ 16` floor for a
  hypothetical fourth cycle.
