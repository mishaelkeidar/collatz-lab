# Infinite continuation conditions for an escaping orbit — Track A, 30 Dec 2026

Question (מישאל's): can an escaping Collatz orbit be characterised by
infinite continuation conditions, without assuming in advance that it escapes?

**Short answer.** Yes as an exact reformulation, no as an independent test.
There are condition sets that are *equivalent* to escape for a positive
starting point and do not assume escape in their statement (liminf of
A_m/m ≤ log₂3; infinitely many records; tail minima → ∞). But proving that
no positive integer satisfies them is exactly the no-escape half of the
conjecture, so they are circular as a lever. The genuinely
"continuation-flavoured" conditions — every finite prefix realisable /
surviving in Z₂, nested residue classes — are strictly weaker: they are
always satisfiable, are sign-blind, and are satisfied by the negative
cycles and by the positive 3n−1 cycles. What converts them into escape is
an archimedean input (the Z₂ point is a positive integer, with growth),
and that input is the whole difficulty. One intermediate condition
(survival set S ∩ Z_{>1} ≠ ∅) is sufficient but not known necessary, so
ruling it out would be a strictly weaker target than ruling out escape.

No proof of the conjecture, no novelty claim. Tiers are labelled:
[proved on paper] = elementary argument given here; [computed exact] =
script `experiments/track-a/trackA_continuation_2026-12-30.py`, exact integer comparisons
(2^A vs 3^m) wherever α = log₂3 appears; [cited/journal] = taken from
`proof_notes.md`; [open] = not settled here.

## 0. Setup and two lemmas

T(x) = (3x+1)/2^{v₂(3x+1)} on odd x; T_s(x) = (3x+s)/2^{v₂(3x+s)} for the
sign control s = −1. Orbit x₀, x₁, …; exponents aᵢ = v₂(3xᵢ+s) ≥ 1;
A_m = a₀+…+a_{m−1}; D_m = αm − A_m with α = log₂3, so
D_m ≥ 0 ⟺ 3^m ≥ 2^{A_m} exactly. "Escape" means x_m → ∞ (x₀ > 0 odd).

[proved on paper] **Classification.** A positive orbit either reaches 1,
enters a nontrivial cycle, or x_m → ∞. Indeed bounded ⇒ some value
repeats ⇒ eventually periodic; unbounded but not → ∞ ⇒ some value ≤ B
recurs infinitely often ⇒ eventually periodic, contradiction. So
unbounded ⟺ escape, and an escaping orbit takes each value at most once.

[proved on paper] **Identities.** With C_m = Σ_{i<m} 3^{m−1−i}2^{A_i} > 0
(the same C_m for both signs),
  x_m = (3^m x₀ + sC_m)/2^{A_m}
      = 2^{D_m}x₀ + (s/3)Σ_{i<m} 2^{D_m−D_i},
and for s = +1, x₀ > 0, with εᵢ = log₂(1 + 1/(3xᵢ)) > 0 and
E_m = Σ_{i<m} εᵢ,
  D_m = log₂(x_m/x₀) − E_m,   i.e.   A_m − αm = log₂(x₀/x_m) + E_m
(the boundary-term identity of the journal). A periodic word (m, A) has
fixed point x* = sC_m/(2^A − 3^m): the sign of x* flips with s, and for
A/m < α the denominator is negative, so subcritical periodic words close
at negative points for s = +1 and positive points for s = −1. This one
line is where the sign lives; everything word-only is sign-blind.

## 1. Sense I: infinite exponent word + growth condition

Every orbit (positive, negative, either sign) has an infinite exponent
word, so the word alone characterises nothing. Add an asymptotic
condition on A_m/m.

[proved on paper] **Theorem I.** For odd x₀ > 0 (s = +1), the following
are equivalent: (a) x₀ escapes; (b) limsup A_m/m ≤ α;
(c) liminf A_m/m ≤ α.
*Proof.* If x_m → ∞ then εᵢ → 0, so E_m/m → 0 and
A_m/m = α − (log₂x_m)/m + o(1), giving (b), hence (c), and more precisely
liminf A_m/m = α − limsup (log₂x_m)/m. Conversely, if the orbit reaches 1
then aᵢ = 2 eventually and A_m/m → 2 > α; if it enters a nontrivial cycle
with period word (m_c, A_c) then C > 0 in the cycle equation
(2^{A_c} − 3^{m_c})x = C forces A_c/m_c > α and A_m/m → A_c/m_c > α.
Either contradicts (c); by classification the orbit escapes. ∎

So the characterisation exists and does not assume escape — but it is a
reformulation: "∃x₀ > 1 with liminf A_m/m ≤ α" is exactly "an escaping
orbit exists", and proving none exists is the no-escape half of the
conjecture (the cycle half is separate; cf. m_loc ≥ 93 modulo cited
inputs [cited/journal]). It is not MT-D itself, but it is the same
difficulty split in two.

Sharpness and variants [proved on paper unless noted]:

- **Threshold α is sharp.** For θ < α, liminf A_m/m ≤ θ is sufficient but
  not known necessary: it excludes a hypothetical critical/slow escape
  (log x_m = o(m)). For θ > α it is not provably sufficient: it also
  admits a hypothetical positive cycle with average in (α, θ], and for
  θ ≥ 2 every orbit satisfies it.
- **Convergence A_m/m → α is strictly stronger than escape a priori.**
  By the identity it is escape with subexponential growth
  (log x_m = o(m)). A hypothetical fast escape (e.g. average 4/3, the
  (1,1,2)^r pattern of the journal) would violate it. Whether escape
  forces critical rate is [open]; in Z₂ and in the sign-flipped model it
  is false (below).
- **Controls satisfy the condition without escaping.** [computed exact]
  s = +1 negative cycles: −1, word (1), A/m = 1; −5 ↔ −7, word (1,2),
  A/m = 1.5; −17 cycle, word (1,1,1,2,1,1,4), A/m = 11/7 ≈ 1.571 < α.
  s = −1 positive cycles: 1 (word (1)), 5 ↔ 7 (word (1,2)),
  17-cycle (same word as −17), all A/m < α, all bounded. Negation
  conjugates T₊ on negatives to T₋ on positives with identical words,
  so these are one control, not two. Positivity *and* sign are both
  essential in Theorem I; the word condition alone is sign-blind, as with
  pressure [cited/journal].
- **Finite truncations are strictly weaker, with quantifiers swapped.**
  For each fixed terminating orbit, A_m/m → 2, so subcritical prefixes
  are finite in number; but across starting points they are arbitrarily
  long: every finite word is realised by positive integers in both signs
  (cylinder lemma, §2), e.g. (1,1,2)^r with A/m = 4/3 and 1^r with
  A/m = 1 [computed exact: least positive representatives have 40 bits
  for (1,1,2)^10, 120 bits for (1,1,2)^30, 51 bits for 1^50 — the price
  of continuation is exponential size]. "∀r ∃x₀: segment of length r
  subcritical" is true and useless; "∃x₀ ∀r" is escape. [computed exact]
  Terminating examples: 27 has last subcritical prefix m = 39 (41
  accelerated steps to 1, max 3077); 8400511 has last subcritical prefix
  m = 200; over odd x ≤ 300000 the maximum last-subcritical m is 110
  (x = 142587), all these orbits reaching 1.

## 2. Sense II: nested residue classes / inverse limit in Z₂

[proved on paper, standard in journal] **Cylinder lemma.** A finite word
w of length m, sum A, determines a unique residue class mod 2^{A+1} of
odd x₀ realising it, for either sign (Hensel lifting: at each step
exactly one of the 2^a lifts gives the prescribed next exponent; the
script asserts this uniqueness at every lift). Hence every infinite word
gives a unique ξ ∈ Z₂ (odd, ξ ≠ −1/3) with that exponent word, and
conversely. The tree of finite words is full — every node continues by
every a ≥ 1 — so *continuation in Z₂ never fails*. For a fixed positive
integer x₀ there is no choice to continue: the word is determined. The
freedom is in choosing the starting point, and compactness of Z₂ is
exactly what positive integers lack.

Define the survival set S = {ξ ∈ Z₂ : D_m(ξ) ≥ 0 for all m ≥ 1}
(equivalently 2^{A_m} ≤ 3^m for all m), S_C = {D_m ≥ −C ∀m}, and
L = {liminf A_m/m ≤ α}. Then S ⊂ S_C ⊂ L. [cited/journal] S is closed,
perfect, nowhere dense, Hausdorff dimension ≈ 0.9499555 modulo the cited
pressure/Billingsley-type theorem; pressure is sign-blind.

[proved on paper] **What positivity adds.**
- ξ ∈ S ∩ Z_{>1} ⇒ escape: x_m = 2^{D_m}x₀ + positive term > x₀ for all
  m, and D_m ≥ 0 excludes entering 1 or a cycle (there D_m → −∞
  linearly), so classification gives escape. Same for S_C ∩ Z_{>1}.
- ξ ∈ L ∩ Z_{>1} ⟺ escape (Theorem I). So L ∩ Z_{>1} ≠ ∅ is exactly
  escape existence; S ∩ Z_{>1} ≠ ∅ is sufficient but **not known
  necessary** [open]: an escaping orbit's tail-minimum point y (§3)
  satisfies x_m ≥ y, which by the boundary identity gives only
  D_m ≥ −E_m, and E_m = Σ log₂(1+1/(3xᵢ)) has no proved uniform bound
  along a hypothetical slow escape. Segment-level, D_m ≥ 0 is strictly
  stronger than endpoint ≥ start: 165 → 167 in m = 17 steps with
  A = 27, 2^27 > 3^17, i.e. D₁₇ < 0 [computed exact; intermediate values
  dip to 31, so this is not a tail-minimum segment — it shows the two
  conditions differ as segment conditions, nothing more]. Consequently
  "S contains no positive integer > 1" is a strictly weaker statement
  than "no escape": proving it would rule out never-supercritical
  escape and leave dipping escape untouched. It is still [open].
- **Bounded lifts ⟺ positive integer.** Nested classes r_m mod 2^{A_m+1}
  always have positive representatives, but representatives bounded
  independently of m exist iff ξ ∈ Z_{≥0}. Unbounded representatives
  are the generic case: [computed exact] the Sturmian word
  A_m = ⌊αm⌋ (aᵢ ∈ {1,2}, D_m = {αm} ∈ (0,1), so ξ ∈ S) at m = 200 has
  least positive representative of 312 bits and endpoint/start ratio
  ≈ 1.99; the same word in sign s = −1 at m = 60 has a 96-bit
  representative and ratio ≈ 1.07 — the cylinder does not see the sign.
- **Rate families.** For β ≤ α the word A_m = ⌊βm⌋ lies in S
  (β = α: critical; β = √2: D_m ~ (α−β)m; [computed exact] m = 200,
  A = 282, representative 283 bits, endpoint/start ≈ 3.4×10¹⁰). A
  positive integer realising it would escape at rate α − β; existence is
  [open] and equivalent to escape with that rate. For irrational β > α
  (e.g. β = √3, [computed exact] m = 200, A = 346, representative
  347 bits, endpoint/start ≈ 1.9×10⁻⁹) no positive integer realises the
  infinite word at all [proved on paper: escape would force
  limsup ≤ α, cycle/1 would force eventually periodic word; the
  word is aperiodic since its average β is irrational]. So archimedean
  positivity provably excludes the β > α Sturmian points of Z₂, while
  the β ≤ α ones are exactly as hard as escape at the corresponding
  rate.
- **Controls in S.** [computed exact] −1, −5, −17 (s = +1) and
  1, 5, 17 (s = −1) all lie in S: every prefix has D_j ≥ 0 and the
  per-period D increment is positive (3^m > 2^A). The periodic word
  (1,1,2) has fixed point −19/11 for s = +1 and +19/11 for s = −1
  [computed exact, rational orbit verified]. S is huge (dimension
  ≈ 0.95) and contains bounded orbits in both signs; only the
  archimedean clause ξ ∈ Z_{>1} does work, and it is not a continuation
  condition.

## 3. Sense III: tail minima, records, barriers

[proved on paper] **Never below start = anti-MT-D.** "∃y > 1 with
T^m(y) ≥ y for all m ≥ 1" is literally the negation of MT-D
(∀x > 1 ∃m T^m(x) < x), which the journal records as equivalent to the
conjecture [cited/journal]. Such a y exists iff the conjecture fails:
escape gives one (global minimum point of the orbit, attained since
values are positive integers and → ∞), a nontrivial cycle gives one
(its minimum), and conversely such a y never reaches 1. Circular, in
the precise sense that it is MT-D negated.
The strict variant T^m(y) > y ∀m ≥ 1 excludes cycle minima but not
feeding a nontrivial cycle from below all its points (conditionally: if
the cycle minimum z satisfies z ≡ 2 mod 3, the predecessor
(2z−1)/3 < z is not in the cycle, maps to z in one step with exponent 1,
and all its iterates are cycle points ≥ z > (2z−1)/3; whether an
arbitrary hypothetical cycle admits such a below-minimum predecessor is
not proved here).
Escape does give a strict example (tail minimum, which cannot recur).
So strict-never-below sits strictly between escape and
conjecture-failure, modulo that predecessor question [open, conditional].

[proved on paper] **Records and tail minima are exact but tautological.**
For fixed x₀ > 0: infinitely many record highs ⟺ unbounded ⟺ escape;
tail minima μ_N = inf_{m≥N} x_m satisfy μ_N → ∞ ⟺ x_m → ∞. These do not
assume escape in their statement, but μ_N is defined using the whole
future (∀m quantifier), so checking it is checking escape. Finite
truncations are again weak across starting points: x = 2^n − 1 has
first n−1 exponents all 1, strictly increasing, n−1 records
[computed exact for n = 10, 20, 30, 40; fate of 2^n − 1 for large n not
asserted]. Terminating record-holders: 27 has 14 records and
never-below run 36; 837799 has 21 records, never-below run 65;
8400511 has 25 records, never-below run 134; over odd x ≤ 300000,
max records = 35 and max never-below run = 102, both at x = 270271
[computed exact]. In the 3n−1 control, 27 maps to 5 in one step and
enters the {5,7} cycle [computed exact] — records stop, as they must.

[proved on paper] **Barriers.** A preassigned barrier B_m → ∞ with
x_m ≥ B_m ∀m is sufficient for escape; necessity depends on B: fast
barriers (exponential) exclude slow escape, and "∃ barrier" is vacuous
(the orbit's own tail minima). A state-only invariant subset of
Z_{>1} closed under T and excluding 1/cycles would prove escape for its
points, but producing a nonempty one is again the problem. The
continuation condition D_m ≥ 0 is history-dependent (it involves A_m,
not just x_m), which is why it lives in Z₂ rather than in a subset of
positive integers.

**Computed observation, flagged not claimed.** Over odd x ≤ 300000,
never-below run equals survival-prefix length (longest initial run with
D_j ≥ 0) for every x [computed exact, 0 mismatches]. This cannot be a
soft theorem: for the minimum z of a hypothetical nontrivial cycle,
never-below is infinite while D_m → −∞, so equality for all x would
rule out nontrivial cycles outright. Either it is a theorem about
orbits reaching 1 with real content, or it fails higher up. [open]

## 4. Synthesis

| Condition (x₀ > 1, s = +1) | Status |
|---|---|
| liminf A_m/m ≤ α | ⟺ escape [proved]; circular as lever |
| A_m/m → α | escape + subexponential growth; necessity [open] |
| ξ ∈ L ∩ Z_{>1} | ⟺ escape [proved] |
| ξ ∈ S (or S_C) ∩ Z_{>1} | ⇒ escape [proved]; converse [open]; ruling out is weaker than no-escape |
| ξ ∈ S alone (Z₂) | always satisfiable, sign-blind, contains −1,−5,−17 / 3n−1 cycles [computed] |
| never below start (≥) | = negation of MT-D [proved]; circular |
| strict never below (>) | ⇒ conjecture fails; escape ⇒ exists; cycle-only case [open/conditional] |
| infinitely many records; μ_N → ∞ | ⟺ escape [proved]; tautological (future quantifier) |
| any finite truncation, across x₀ | arbitrarily long examples [computed]; quantifier order is the obstruction |

The pattern is the journal's boundary-term obstruction in quantifier
form. Continuation conditions see the word, hence Z₂, hence both signs
and the negative cycles; escape is the archimedean statement that the
inverse-limit point is a positive integer whose orbit grows, i.e. control
of log₂(x₀/x_m). Every exact characterisation found either smuggles that
control back in (Theorem I, records, μ_N, anti-MT-D) or drops it and
becomes satisfiable in the controls (S, cylinders, finite truncations).
The one genuinely intermediate target is S ∩ Z_{>1} = ∅ (or S_C, or
β < α rate exclusion): strictly weaker than no-escape, still open, and
any proof must fail for −1, −5, −17 and for 3n−1 at 5, 17 for the right
reason — i.e. must use positivity of the representative, not the word.

**Next steps.** (1) Investigate the computed equality
never-below = survival-prefix: search higher / try to construct a word
whose least representative first fails D before descending, keeping in
mind it implies cycle exclusion in general. (2) Formalise Theorem I and
the records/μ_N equivalences in Lean as sanity anchors (elementary, no
cited inputs). (3) If pursuing S ∩ Z_{>1} = ∅, state in advance how
positivity of the representative enters; word-only arguments are dead
on arrival by the controls above.

Script: `experiments/track-a/trackA_continuation_2026-12-30.py` (exact arithmetic; rerun
passes, ALL CHECKS PASSED). `proof_notes.md` not edited.
