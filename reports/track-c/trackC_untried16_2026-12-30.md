# Track C — directions 43, 44, 46 (30 Dec 2026, morning)

Quota 59% at session start (< 80% guard, per assignment). No proof of
Collatz, no novelty claim. Tiers: **proved here** (elementary, on paper),
**computed** (script `experiments/track-c/trackC_untried16_2026-12-30.py`, rerun output below),
**cited** (standard theorems, named), **heuristic** (labelled).
Journal facts used and checked against `proof_notes.md` lines 3027–3184
(SMT unsat m≤25 except seed-dependent m=22, no checked certificate;
automaton dichotomy; negative cycles) and 1744–1852 (reverse tree,
negative cycles −1, −5, −17).

Common setup. Accelerated map on odd x: T(x) = (3x+s)/2^{v2(3x+s)},
s=+1 target, s=−1 control. "n reaches 1" is Σ^0_1: ∃k,∃(sequence code)
with Δ0 matrix (β-function coding; PA proves the needed iteration and
composition lemmas — standard, cited). Hence Collatz C := ∀n>0 ∃k
T^k(n)=1 is a Π^0_2 arithmetical sentence, for both signs. "No cycle of
period exactly m" (fixed standard m) is Π^0_1, and with the journal's
bound x≤B(m) it is Δ0/decidable.

---

## 43. Second-order logic

**Charitable formulation.** PA2 = basic axioms + single second-order
induction axiom ∀X[(0∈X ∧ ∀n(n∈X→Sn∈X)) → ∀n n∈X], inside second-order
arithmetic Z2 (comprehension). Hope: categoricity of N under full
semantics, or SO induction applied to X={n : n reaches 1}, buys a proof.

**Pre-registered criteria.** Support: a derivation of C in an effective
SO system using SO induction essentially, beyond PA. Break: (i) the
effective fragment with arithmetical comprehension is conservative over
PA for arithmetical sentences; (ii) categoricity gives semantic
determinacy with no effective proof system; (iii) SO induction applied
to the reaching set reduces exactly to the descent statement, which is
equivalent to C; (iv) sign control: every ingredient applies verbatim
to 3n−1, whose analogue is false. Undecided: provability of C in full
Z2 (full comprehension) — not settled by anything here.

**Exact results.**

1. *Full semantics: determinacy, no usable system (cited).* PA2 under
   full SO semantics is categorical (Dedekind). So PA2 ⊨_full C iff C
   is true in standard N — for s=+1 and s=−1 alike; since the s=−1
   analogue is false (cycle {5,7}, computed below), categoricity alone
   cannot favour +1: any argument using only categoricity/complexity
   proves both or neither, and one is false. **Proved obstruction.**
   Moreover full SO consequence has no complete effective proof system:
   otherwise {arithmetical truths} = consequences of PA2 would be r.e.,
   contradicting Tarski/Gödel (cited). So the semantic decision is
   unusable as a proof procedure.
2. *Henkin semantics / effective Z2 (cited).* With Henkin semantics SO
   logic is many-sorted first-order: completeness and compactness hold
   (Henkin), categoricity fails, nonstandard first-order parts exist.
   An effective SO theory is then just a stronger axiom system.
3. *What SO induction buys (proved here + cited).* PA's induction
   schema already is induction for every arithmetically definable set.
   ACA0 (SO induction + arithmetical comprehension) is conservative
   over PA for arithmetical sentences (cited: Simpson). C is
   arithmetical Π^0_2, so **ACA0 proves C iff PA does** — SO induction
   with arithmetical comprehension buys exactly nothing for C.
   (Similarly RCA0 is Π^0_2-conservative over IΣ^0_1, cited.) Full
   comprehension Z2 is genuinely stronger (proves Con(PA), cited), but
   nothing connects comprehension strength to orbit descent; C's
   provability in Z2 is undecided here and no mechanism is known to us.
4. *Descent reduction (proved here).* Over PA, C ↔ D := ∀n>1 ∃j≥1
   T^j(n)<n. (⇒: j with T^j(n)=1<n. ⇐: strong induction on n, which PA
   derives for the Σ1 property "reaches 1".) Applying SO induction /
   least-element to the counterexample set yields a least
   counterexample — already available in PA by the induction schema for
   the Π1 formula "never reaches 1" — and the missing step is exactly
   D at that element. Reverse-tree version: "n is in the tree" as
   ∀X[(1∈X ∧ X closed under predecessors) → n∈X] is Π^1_1; under
   arithmetical comprehension the set {n : reaches 1} is already Σ1
   definable, so this is the journal's Lean coverage equivalence
   restated, not strengthened.

**Control.** 3n−1: same Π^0_2 shape, same categoricity, same ACA0
conservativity — and false, with PA-provable Σ1 witness (cycle {5,7}).
Negative 3n+1 cycles live outside N; PA2 about N is blind to them.

**Verdict: BREAK** as a usable lever (obstructions 1, 3, 4 proved/cited;
full-Z2 provability undecided, mechanism-free). **Next step:** none,
unless a specific Z2 derivation is proposed; optionally formalise the
C↔D equivalence in Lean as a guardrail (cheap, not progress on C).

---

## 44. Model theory / nonstandard models

**Charitable formulation.** Study M ⊨ PA, M nonstandard, with an
internal counterexample a (M ⊨ ∀k T^k(a)≠1, k ranging over M). Hope:
transfer/overspill converts this to information about standard N, or
"nonstandard counterexample exists" is equivalent to PA-unprovability.

**Pre-registered criteria.** Support: a transfer principle yielding a
standard consequence beyond unprovability. Break: exact logic shows
the only standard consequence is PA ⊬ C; the claimed equivalence is
false in general (explicit Π^0_2 counterexample); overspill yields
nonstandard bounds inside M, never standard descent. Control: 3n−1,
where ¬C_− is PA-provable by a standard Σ1 witness, so every PA model
has the standard counterexample 5 — model theory distinguishes the
signs only through that finite witness, not through nonstandardness.

**Exact results.**

1. *One direction (proved here, soundness).* If some M ⊨ PA satisfies
   ¬C (counterexample standard or not), then PA ⊬ C.
2. *Converse, precisely (cited: Gödel completeness).* If PA ⊬ C then
   PA+¬C is consistent, so some M ⊨ PA+¬C exists, with a witness a.
   If a were a standard numeral n̄, then n genuinely never reaches 1
   in N: else "n reaches 1" is a true Σ1 sentence, PA proves it
   (Σ1-completeness, cited), contradicting M ⊨ ¬C. Hence:
   **PA ⊬ C plus C true in N ⇒ the witness in every such M is
   nonstandard.** Also, if counterexamples in N are unbounded,
   compactness applied to PA + "c is a counterexample" + {c>n̄}
   (finite subsets satisfied in N itself) gives a model with
   nonstandard counterexample (proved here).
3. *Equivalence is false in general (proved here, assuming Σ1-soundness
   of PA).* Let C_toy := ∀n ∃k (n≠0 ∨ k codes a PA-proof of 0=1),
   Π^0_2. C_toy is false in N (n=0), PA ⊬ C_toy (else PA ⊢ ¬Con(PA),
   a false Σ1 sentence), yet in every M ⊨ PA the only counterexample
   is 0, standard: any a≠0 satisfies the matrix with k=0. So
   "∃ model with nonstandard counterexample" is **strictly stronger**
   than unprovability for Π^0_2 statements in general. For Collatz
   specifically, PA ⊬ C ⇒ nonstandard counterexample would need extra
   input (truth of C in N, or unbounded standard counterexamples);
   logic alone does not give it. Conversely a nonstandard
   counterexample is fully compatible with C true in N — that is
   exactly the independence scenario, and it implies nothing standard
   beyond PA ⊬ C.
4. *Overspill, precise form (cited standard; proof via non-definability
   of the standard cut).* If φ is definable (parameters allowed) and
   M ⊨ φ(n̄) for all standard n, then M ⊨ φ(c) for some nonstandard c.
   Applications: (a) Each fixed-m "no cycle of period m" instance, once
   verified with its bound B(m), is Δ0 and PA-provable, hence holds in
   every M for standard m; overspill on φ(m):="no cycle of period ≤m"
   gives a nonstandard m0 (depending on M) with M ⊨ φ(m0). So any
   internal cycle in M has period > m0, in particular nonstandard
   period. (b) If C is true in N, φ(b):="∀x≤b, x reaches 1" holds in
   M for all standard b (finite check, PA-provable instance), so some
   nonstandard b works in M: a least counterexample, if any, exceeds
   every standard bound. Overspill never yields the statement for all
   internal b, i.e. never yields C in M or descent in N.
5. *Standard period ⇒ standard cycle (proved here; formula verified
   computationally below).* If b∈M lies on an internal cycle of
   standard period p, each exponent a_i=v2(3x_i+s) satisfies a_i≤p+1
   (since x_{i+1}≥x_i/2^{p−1} going around the cycle, as each step at
   most doubles: (3x+1)/2≤2x for x≥1 — this is the journal's SMT bound
   amax=m+1), so the pattern is standard, and the affine equation
   x·(2^A−3^p)=s·C(pattern) has standard integer coefficients with
   2^A≠3^p; hence x=sC/(2^A−3^p) is a standard rational, and integral
   x∈M is a standard integer. **A nonstandard cycle must have
   nonstandard period and nonstandard pattern length.** Sign of
   2^A−3^p decides the sign of x: denominator <0 gives the negative
   3n+1 cycles and the positive 3n−1 cycles (same patterns, x↦−x;
   computed below: pattern [1,1,1,2,1,1,4], A=11, m=7, C=2363,
   x=2363/(2^11−3^7)=−17 for s=+1, +17 for s=−1).
6. *Internal vs external descent (proved here).* PA's least-number
   principle applies to the definable Π1 counterexample set: a least
   counterexample a_min in M exists and satisfies T^j(a_min)≥a_min for
   all internal j (a smaller value ≠1 would be a smaller
   counterexample, by composition; =1 contradicts counterexamplehood).
   So internally, failure of C is exactly failure of descent D at
   a_min. Externally, M's order is not well-founded: c>c−1>c−2>…
   (standard steps from nonstandard c) is an infinite external
   descending chain, and the standard cut is not definable in M (else
   induction collapses it). External infinite descent therefore proves
   nothing inside M; internal induction reaches only definable sets.
   Also ¬C in M does not imply an internally divergent orbit
   (∀B∃k T^k(a)>B): the witness may be an internal cycle (necessarily
   nonstandard period, by 5) or an injective non-repeating orbit.

**Verdict: BREAK** as a route to standard conclusions; valuable only as
the exact meaning of possible PA-independence. **Next step:** none
computational; record items 2–3 as guardrails so "nonstandard
counterexample" is never quoted as equivalent to unprovability or as
evidence against C in N.

---

## 46. Logic programming (Horn / ASP / Prolog-style)

**Environment.** No `swipl`, `gprolog`, `clingo`, `z3`, `cvc5` on PATH
in this session (checked); Python 3.12.3 used, implementing the
grounding+search of the ASP program in the script header:

```
{ exp(I,A) : val(A) } = 1 :- pos(I).
:- #sum{A,I : exp(I,A)} != A_tot.
:- not divides(2^A_tot-3^m, s*C(exp)).
:- not realised(exp).
```

**Pre-registered criteria.** Support (added value): finds a cycle SMT
missed, proves absence where SMT was unknown (m=22 seed-dependent,
m≥26), or produces a checkable certificate. Break: stable models are
exactly exponent patterns satisfying the same equation
x·(2^A−3^m)=s·C the SMT encoding encodes; absence needs an imported
finite bound; search space is the composition count; no certificate.
Controls must fire: 3n−1 positive and 3n+1 negative cycles found.

**Computed** (script rerun, 20.4 s, 3,153,065 leaves; A-range from
factor bounds 2^A/3^m=∏|3+s/x_i|: s=+1,x>0 nontrivial x_i≥3 gives
log2 3 < A/m ≤ log2(10/3), so m=2,4 have no admissible A at all;
controls A/m∈[1,log2 3)):

- 3n+1, x>0: **no cycles for m=2..14**; m=1 gives (a,x)=(2,1) only.
  Exactly matches journal SMT unsat on the overlap m≤14 (SMT reached
  m≤21, 23, 24, 25 via BV+bound lemma; nothing here extends it).
- 3n−1, x>0 (control fires): m=1: x=1; m=2: {5,7}; m=7:
  {17,25,37,41,55,61,91}; none other m≤14.
- 3n+1, x<0 (control fires): m=1: x=−1; m=2: {−7,−5}; m=7:
  {−91,−61,−55,−41,−37,−25,−17} — negatives of the 3n−1 cycles
  (x↦−x symmetry), consistent with journal's −1,−5,−17.
- Grounding blow-up: stable-model candidates = compositions of A into
  m parts: m=14 → 1,641,486; m=20 → 1,307,303,325; m=25 →
  593,274,543,810, versus SMT's ~2m BV variables. Naive ASP grounding
  is far weaker than the SMT encoding that already reached m=25.

**Obstruction (proved here).** Pure Horn/Prolog without a finite domain
bound semi-decides cycle existence (Σ1 enumeration over an infinite
Herbrand universe; SLD search non-termination proves no absence, Π1).
The choice rule + constraints above are not Horn; they become a finite
search only after importing the same kind of bound lemma SMT needed
(amax / B(m) there, A-range here). With the bound imported, stable
models biject with solutions of the identical Diophantine equation —
a reformulation of SAT/SMT/CP generate-and-test, with worse scaling
and still no checkable certificate (an ASP solver's "no stable model"
is the same un-certified unsat as z3's, minus reach).

**Verdict: BREAK — reformulation, no added value.** **Next step:** if
certification of m=21..25 is wanted, the journal's existing plan
(bit-blast to CNF + DRAT + drat-trim) dominates anything ASP offers;
do not pursue logic programming for cycles.

---

## Summary per direction

| # | Tested | Proved | Failed / break | Verdict | Next step |
|---|---|---|---|---|---|
| 43 | SO formulation vs ACA0, categoricity, descent reduction, sign control | C↔D over PA; categoricity cannot favour +1 (3n−1 false); ACA0 buys nothing (cited conservativity) | Full semantics unusable (no effective complete system, cited); Z2 provability undecided, no mechanism | Break | None; optional Lean C↔D guardrail |
| 44 | Transfer/overspill, equivalence claim, internal cycle period, descent | Nonstandard counterexample ⇒ PA⊬C only; equivalence false in general (C_toy); standard period ⇒ standard x, a_i≤p+1; least counterexample = descent failure | No standard consequence beyond unprovability; overspill gives nonstandard bounds only | Break (clarifying) | Record guardrails; no computation |
| 46 | ASP-style encoding run m≤14, both controls, grounding counts | Pure Horn only semi-decides; finite search = same equation as SMT | Matches SMT on overlap, weaker reach (candidates 5.9·10^11 at m=25), no certificate | Break — reformulation | DRAT route if certification wanted |

Files: `experiments/track-c/trackC_untried16_2026-12-30.py` (script + criteria in header),
this `.md`. `proof_notes.md` and triage file not edited.
