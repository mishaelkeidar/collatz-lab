# Track B audit — Lean/code architecture + proof integrity (30 Dec 2026)

Scope: `~/workspace/collatz/collatz-lean/` (33 modules in `CollatzLean/`
+ root, 17,273 lines) and `~/workspace/collatz/lean/Collatz.lean`
(standalone, 23 lines). Journal `proof_notes.md` not edited; no Lean
proof code modified. One quick win implemented: module map + headline
statement added to `collatz-lean/README.md` (was 1 line).

## Verdict in one paragraph

The kernel-level integrity is clean: no `sorry`/`admit`/`axiom`/
`native_decide`/`unsafe` in code, build passes, and every `#print
axioms` (410 in-file + 9 headline theorems re-run independently) shows
only `propext, Classical.choice, Quot.sound` or nothing. The risks are
all at the interface/documentation layer: one headline hypothesis
(`hTwin92`) is stated more strongly than the paper input it packages,
the cited literature inputs have no bibliography in the repo, there are
three parallel assemblies of `m_loc ≥ 92` of which only one feeds
`m_loc ≥ 93`, the project has zero git commits (CI workflow exists but
has never run), and a no-op `lake build` replays 178,860 warnings,
which will bury any real warning.

## Evidence

### Build / versions / performance

- Lean 4.37.1 (`lean-toolchain` = `leanprover/lean4:v4.37.1`), Mathlib
  v4.37.1 pinned in `lakefile.toml` + `lake-manifest.json`
  (rev `58f6e1ab…`). Good pinning.
- `lake build`: **success, 4701 jobs**. No-op rebuild 40.5s first run
  (replay + irArts), 10.8s second. All 33 oleans fresh vs sources
  before building; no concurrent `lake` process found.
- No-op build log: **179,543 lines, of which 178,860 are warnings**
  (139 unique): every Mathlib import in every file warns "designed for
  use with the module system; consider adding `module`", and Lake
  replays upstream warnings into every downstream module
  (`CycleBound`'s 7 warnings × 20,714 each). Real warnings (e.g.
  deprecations) are invisible in this. Clean-build time not measured
  (would destroy the 7.8 GB `.lake` cache; journal notes a full
  Mathlib import once took 76 min — specific imports only is the right
  policy and is followed: 29 distinct Mathlib modules, no
  `import Mathlib`).
- `.lake` 7.8 GB; project oleans 41 MB (largest: Extra5ChainsA 2.6 MB,
  HercherLemma9 2.5 MB, MlocChain/CycleBlocks 2.1 MB). Importing the
  root module in a scratch file: 23s warm. An independent axioms file
  importing KqExclusion+Extra5Assembly+VerificationConversion+
  Extra5ChainsB took 2m21s wall (4s user — I/O/contention, not CPU).
- Heavy computation is kernel `decide +kernel` (23 occurrences:
  KqDfsCert 17 segments × 2500 DFS steps, KqChecker 2, KqExclusion 1)
  with `set_option maxRecDepth 100000` in the three Kq files — sound
  (kernel-checked, no extra axioms) but the main clean-build cost
  driver along with Extra5ChainsA's 905 `norm_num` calls.

### Proof integrity (grep on comment-stripped code)

Counts over `CollatzLean/*.lean` + root, comments stripped
(nested `/- -/` and `--`), word-boundary regex:

| token | count | | token | count |
|---|---|---|---|---|
| sorry | **0** | | theorem | 573 |
| admit | **0** | | lemma | 15 (all SegmentBound) |
| axiom (decl) | **0** | | def | 105 |
| native_decide | **0** | | #print axioms | 410 |
| unsafe | **0** | | omega | 797 |
| sorryAx | **0** | | norm_num | 1212 (905 in Extra5ChainsA) |
| exact?/apply? | 0 | | decide | 460 (23 `decide +kernel`) |
| TODO/FIXME | 0 | | simp / simp only | 161 / 55 |
| section | 0 | | linarith/nlinarith/positivity | 162/20/201 |
| private | 1 | | set_option | 23 (unscoped, file-level) |

Raw `sorry` mentions exist only in header comments ("no sorry").
Build log contains 0 `sorryAx`, 0 errors; the 410 `#print axioms`
outputs are: 375× `[propext, Classical.choice, Quot.sound]`, 13×
`[propext]`, 1× `[propext, Quot.sound]`, 20× no axioms.

Independent re-run (`lake env lean` on a scratch file in /tmp importing
the built oleans) — all `[propext, Classical.choice, Quot.sound]`:
`m_loc_ge_93_of_cited`, `m92_Kq_false_of_blocks`,
`m_loc_ge_92_of_cited_inputs`,
`assembly_m_loc_ge_92_of_verification_and_chains`,
`m_loc_ge_92_of_cited`, `segment_bound_of_cycle`, `cycle_bound`,
`HercherSegment.hercher_segment_bound`,
`citedVerification_two_pow_71_of_standard`.

Coverage caveat: 410 prints vs 691 declarations. `KqChecker` and
`KqDfsCert` have **zero** in-file prints (their key theorems are
printed from KqExclusion), Extra5ChainsB prints 10 of 97 decls,
HistoryMerge 20 of 48. This matters less than it looks: `#print axioms
m_loc_ge_93_of_cited` covers all transitive dependencies of the
headline. It matters for side-branch results cited standalone.
**CI gap:** `lake build` succeeds even if a `sorry` appears (warning
only) and nothing checks the `#print axioms` output — there is no
sorryAx gate anywhere.

External hypotheses are explicit (never axioms): `hopening`, `hupper`,
`hmin`, `hpred`, `hKq92`, `hTwin92` in `m_loc_ge_93_of_cited`
(KqExclusion.lean:631); `CitedVerification`/`StandardVerification` are
`def … : Prop` hypotheses. Adversarial trivial-cycle checks exist
(13 `trivial_*`/`check_example_*` theorems, incl. a negative test
`check_example_rejects_bad_s` in Extra5ChainsB). `accel`/`accelExp`
are `noncomputable` via `Classical.choose` (Connection.lean:98–105)
with `accel_spec`/`accel_unique` — clean, standard.

### Architecture

Dependency graph (internal imports; no cycles — verified by DFS).
Main chain = transitive imports of KqExclusion: **16 modules, 9,673
lines** (CycleBound, Connection, Runs, RunEnd, HercherLemma9,
SegmentBound, ExtraChain, CycleSBound, CycleBlocks, Bridge,
DeltaEnclosure, MlocChain, Extra5ChainsA, KqChecker, KqDfsCert,
KqExclusion). Side branches: **17 modules, 7,565 lines**, all imported
by the root `CollatzLean.lean`, none consumed by the headline:
Extra5ChainsB, Extra5Assembly, PredVerification,
VerificationConversion, BlockCount→BlockIterate→BlockList→BlockAffine,
JointClass, NextRun, HistoryMerge, MersenneObstruction,
NegativeCycles, NegativeCycleEq, NegativeConnection, Rotation, Basic.
Leaves (nothing imports them): Basic, BlockAffine, Extra5Assembly,
Extra5ChainsB, HistoryMerge, KqExclusion, MersenneObstruction,
NegativeConnection, Rotation, VerificationConversion. Fan-in max is 3
(Connection, CycleBlocks, MlocChain, RunEnd) — a shallow, mostly
linear graph; separation is good, but main-vs-side is nowhere labeled
in code (now labeled in README). Everything is proved (no
experimental/sorry separation needed), but side branches cost build
time on every clean build.

Lines per module (desc): Extra5ChainsA 2007, Extra5ChainsB 1524,
KqChecker 966, CycleBlocks 811, MlocChain 801, KqExclusion 704,
CycleSBound 640, BlockList 634, BlockAffine 627, ExtraChain 605,
JointClass 601, HercherLemma9 589, NegativeConnection 581,
HistoryMerge 528, BlockIterate 516, NextRun 453, RunEnd 431,
Bridge 417, SegmentBound 407, CycleBound 364, NegativeCycleEq 321,
PredVerification 305, Rotation 292, Runs 288, Extra5Assembly 286,
DeltaEnclosure 278, MersenneObstruction 257, VerificationConversion
246, NegativeCycles 215, Connection 183, KqDfsCert 182, BlockCount
178, Basic 1.

Duplication:
- **Extra5ChainsA vs B is intentional redundancy and it is good**:
  A (2007 lines, 46 theorems, 905 `norm_num`, 86 `decide`) installs
  exact rational certificates per chain; B (1524 lines, `LevelCert`
  Bool checker + data, soundness proved once, kernel `decide`)
  proves the same `hexcl90` content (`Extra5B.excl_le_90`)
  independently. But only A is wired in (KqExclusion imports A);
  B's `excl_le_90` is never composed into a `m_loc ≥ 92` theorem,
  and neither is labeled canonical/cross-check in code.
- **Three assemblies of `m_loc ≥ 92`**: `m_loc_ge_92_of_cited`
  (MlocChain, takes `hexcl90` as hypothesis),
  `m_loc_ge_92_of_cited_inputs` (Extra5ChainsA, the one feeding 93),
  `assembly_m_loc_ge_92_of_verification_and_chains` (Extra5Assembly,
  the only one reducing `hmin`/`hpred` to
  `StandardVerification (2^71)` + nontriviality). The verification
  reduction is **not** composed into the 93 headline, so
  `m_loc_ge_93_of_cited` still carries raw `hmin`/`hpred`.
- Interface repetition (grep, lines): the `m_loc` card expression
  `filter (fun j => 2 ≤ accelExp (x j)) (range K)` 141,
  `700000000000` 216, `(2 : ℝ) ^ 71` 222, `14784 / 10000` 133+13.
  There is no `def m_loc`, no `CitedInputs` structure — every theorem
  restates hypotheses verbatim, so statement drift is a real risk
  (and has already happened, see findings 1–2).
- **Duplicate fully-qualified name**: `CollatzFormal.accel_iterate_odd_pos`
  is defined in both Runs.lean:73 and HistoryMerge.lean:294 (same
  statement, different proof/binder). Root imports both; Lean silently
  shadows (verified: `#check` after `import CollatzLean` resolves,
  axioms standard). Kernel-safe, but name resolution depends on import
  order — fragile.
- Four definitions of the standard map, no equivalence lemmas between
  them: `collatzStep` (HistoryMerge), `collatz`
  (VerificationConversion), `shortcutStep` (HercherLemma9, the
  `3n+1)/2` map), `collatzInt` (NegativeCycles), plus a fifth orphan
  `collatzStep` in `../lean/Collatz.lean` (global namespace, not in
  the Lake project; compiles standalone with deprecated
  `if_neg`/`if_pos` warnings). `Basic.lean` is the lake template
  leftover `def hello := "world"`, imported by root, used nowhere.
- Naming/style: one namespace `CollatzFormal` for 32 modules
  (+ `HercherSegment` in SegmentBound, nested `Extra5B` in ChainsB);
  `Nat → Nat` (39 lines) vs `ℕ → ℕ` (125); `theorem` everywhere
  except SegmentBound's `lemma`s; `variable` only in SegmentBound;
  `open Finset` in 16 files. Headers: 32/33 modules have excellent
  dated headers stating proved-vs-cited; several are now stale
  snapshots (KqChecker header §5 describes the assembly as living in
  KqChecker — it moved to KqExclusion; CycleBlocks:742 "not yet a
  formal…"; ExtraChain header is from the `m_loc ≥ 92` era).

### Literature-source documentation

Hercher is cited properly twice (arXiv:2201.00406, SegmentBound +
HercherLemma9, with theorem/lemma/corollary numbers). Everything else
is name-only: `Simons` ×35, `Hercher` ×80, `Barina` ×0, `doi` ×0,
`arXiv` ×2. There is **no bibliographic reference anywhere in the
repo** for (a) the Simons–de Weger opening `K ≥ 7·10^11`, (b) the
upper-bound formula `K < 1.4784·m·(log₂3)^m`, or (c) the `2^71`
verification — so exact-match between the Lean hypotheses and the
literature statements cannot be checked from the repo alone.

## Findings ranked by severity

1. **HIGH (applicability): `hTwin92` is stronger than the paper
   input.** In `m_loc_ge_93_of_cited` (KqExclusion.lean:631) it
   quantifies over **all** block presentations `(n,k,T)` satisfying
   the listed conditions — with no tie to the cycle `x` (the
   `hn_mem : ∀ i < m, ∃ j, n i = x j` output of `cycle_blocks_exist`
   is discarded as `_hn_mem`), no `∑ T = ∑ 1/x` S-identity, and no
   `K = plateauK0` assumption. The paper derives the T-window for the
   actual cycle's blocks modulo `X₀ = 2^71`; the universal form is
   unproved and its satisfiability is unchecked — if a "fake"
   presentation violates the window, the hypothesis is false in
   exactly the `m_loc = 92` case and the theorem, while true, is
   inapplicable. Fix (interface only, no proof change): add
   `hn_mem` (and ideally `hsum_T`) to `hTwin92`'s antecedents, or
   restate it as the existential window for the presentation
   `cycle_blocks_exist` returns. Same pattern check for `hKq92`:
   that one is about `x` itself — fine.
2. **HIGH (reproducibility): zero git commits.** `git log` fails
   ("no commits yet"); every file including `.github/workflows/
   lean_action_ci.yml` is untracked. The CI workflow exists but has
   never run; there is no snapshot to regress against. Fix: initial
   commit (`.gitignore` already covers `.lake`), then let CI run.
3. **MEDIUM (integrity of "modulo cited"): cited inputs are not
   literally the literature statements, and have no bibliography.**
   `hopening`/`hupper` in the headline use the `card ≤ 91` form,
   which includes `m_loc = 0` — where `hupper` demands `K < 0`,
   literally false as a standalone statement (harmless for a real
   cycle since `m_loc ≥ 1`, but discharge from literature needs the
   `m_loc_pos_of_cycle` case split, which lives in the unused
   Extra5Assembly; Assembly's `∀ m, 1 ≤ m → m ≤ 91 → …` form is the
   correct interface). Add: bibliography entries + exact literature
   statements for Simons–de Weger opening/upper bound and the `2^71`
   verification, and align headline hypotheses to the `1 ≤ m` form.
4. **MEDIUM (CI signal): 178,860 replayed module-system warnings**
   per build bury real warnings and bloat CI logs to ~180k lines.
   Fix options: migrate files to the Lean module system (`module`
   header + `public import` — needs a careful trial, semantics of
   `set_option`/private change), or at minimum filter build output in
   CI and add a sorryAx grep gate (finding: build passes with sorry).
5. **MEDIUM (interface drift): three parallel `m_loc ≥ 92`
   assemblies, verification reduction not composed into 93, no
   `m_loc` definition / `CitedInputs` bundle.** Concrete next
   theorem: `m_loc_ge_93_of_standardVerification` composing
   VerificationConversion + PredVerification into the headline so
   remaining inputs are exactly: StandardVerification(2^71),
   nontriviality, Simons–de Weger opening/upper, `hKq92`, `hTwin92`
   (weakened per #1). Introduce `def mLoc (K) (x) := (filter …).card`
   for new statements.
6. **LOW (fragility): duplicate `CollatzFormal.accel_iterate_odd_pos`**
   (Runs vs HistoryMerge, silent shadowing); four standard-map
   definitions without equivalence lemmas; orphan
   `lean/Collatz.lean` with deprecated tactic names; `Basic.lean`
   hello-world leftover. Fix: rename HistoryMerge's copy (or delete
   and import Runs), delete Basic + root import, archive or update
   `lean/Collatz.lean`.
7. **LOW (coverage/style):** `#print axioms` missing in
   KqChecker/KqDfsCert and sparse in ChainsB/HistoryMerge (headline
   transitive check covers the main chain; side branches cited
   standalone are not all covered); stale header snapshots
   (KqChecker §5, CycleBlocks, ExtraChain); `Nat`/`ℕ`,
   theorem/lemma, namespace inconsistencies; unscoped `set_option`
   (23) including `maxRecDepth 100000`. None affect soundness.

## Tested / found / failed / next

- Tested: full `lake build` (pass, 4701 jobs); comment-stripped grep
  counts; import graph + cycle check; olean freshness; independent
  `#print axioms` on 9 headline theorems (all standard); duplicate-name
  resolution via `import CollatzLean`; standalone compile of
  `lean/Collatz.lean` (pass, deprecation warnings).
- Found: kernel integrity clean; findings 1–7 above, ranked.
- Failed / not done: clean-build timing (cache preserved on purpose);
  no counterexample attempted for `hTwin92` satisfiability (flagged,
  not resolved); literature exact-match not checkable from repo
  (no bibliography — itself finding 3).
- Next (in order): weaken `hTwin92` (#1); initial git commit + CI
  with sorryAx gate (#2, #4); bibliography + `1 ≤ m` hypothesis form
  (#3); compose verification reduction into a 93 headline (#5);
  rename duplicate lemma, drop Basic (#6).
