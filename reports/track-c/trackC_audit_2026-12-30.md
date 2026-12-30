# Track C audit — Collatz workspace, 30 Dec 2026

Scope: areas 3 (math correctness), 4 (computational reliability),
5 (research architecture), 8 (documentation/transparency),
10 (independent evaluation). `proof_notes.md` and Lean code were
not edited. Quick win implemented: `README.md` created (was missing).

## Evidence base (measured this audit)

- Top level: **87 `.md` (20,107 lines), 68 `.py` (25,014 lines)**,
  3 `.c`, 4 `.json`, ~24 MB excluding `collatz-lean/.lake`
  (incl. a 21 MB `trackB_midday_cache.npz` with no provenance note).
  `proof_notes.md`: 3,805 lines / 246 KB, append-only dated entries.
- Lean: `collatz-lean/CollatzLean/` **32 modules, ~17,300 lines**,
  Lean/Mathlib v4.37.1 pinned (`lean-toolchain`, `lakefile.toml`).
  Grep: no `sorry`/`admit`/`native_decide`/`axiom` in code (only in
  docstrings saying so); `#print axioms` present in key files.
  Full `lake build` was **not** re-run in this audit (journal reports
  4,701 jobs passing this morning; re-running is the main unverified
  item here).
- Missing: top-level `README.md` (now created), `REFERENCES`/bibliography,
  glossary, changelog, theorem-status table, `requirements.txt`/
  `pyproject.toml`, `Makefile`, license, **git** (no version history
  at all). `collatz-lean/README.md` is the 1-line Lake template.
- Journal status vocabulary is used consistently and often:
  מוכח ×95 lines, מותנה ×40, מצוטט ×88, "אין הוכחה" ×35.
  Python: 60/68 scripts use `assert`, 31 print `ALL CHECKS PASSED`,
  32 use `Fraction`, 53 use float/`math.log`/numpy; of 30 scripts
  mentioning `random`, only 2 lack any seed
  (`experiments/track-a/trackA_binary_2026-12-29.py`, `experiments/track-a/trackA_signature_2026-12-30.py`).

## Re-runs performed (this audit)

| Script | Result |
|---|---|
| `experiments/residue_descent.py` | exit 0, <1 s; matches journal (mod 2^16: 2,114 uncovered, 3.23%) |
| `experiments/track-c/trackC_signature_2026-12-30.py` | exit 0, <1 s, `ALL CHECKS PASSED` (incl. 3n−1 / negative controls) |
| `experiments/track-a/trackA_kqrepro_2026-12-30.py` | exit 0, **52 s**, `ALL CHECKS PASSED`; zero survivors, controls find survivors when thresholds/windows weakened (J=1, −2.0/−3.0, T-window [0.1,1.0]) — non-vacuity is genuinely tested |
| `src/search.c` rebuilt `cc -O2 -Wall -Wextra` (no warnings), run to 10^6 on a temp checkpoint | longest 837,799/524 steps, peak 704,511/56,991,483,520 — matches known records |
| Checkpoint records re-verified in Python big ints | 9,780,657,630 → 1,132 steps ✓; 8,528,817,511 → peak 18,144,594,937,356,598,024 ✓ (near 2^64=1.845×10^19, so the C overflow guard is load-bearing and present) |

## Findings, ranked by severity

### S1 — Headline conditionality is understated by one composition step (area 3)
`m_loc_ge_93_of_cited` (KqExclusion.lean:631) assumes `hmin`/`hpred`
directly, plus paper inputs `hKq92`, `hTwin92`, plus Simons–de Weger
opening/upper in exact forms (`700000000000 ≤ K`;
`K < 1.4784·m·(log₂3)^m`, both only for `m_loc ≤ 91`).
`PredVerification.lean` derives `hmin`/`hpred` from
`CitedVerification` + nontriviality, and `VerificationConversion.lean`
derives `CitedVerification (2^71)` from `StandardVerification (2^71)`,
but **no single Lean theorem composes** StandardVerification +
nontriviality + SdW inputs + `hKq92`/`hTwin92` ⇒ 93. The trivial cycle
(m_loc=1) shows why nontriviality/`hmin` cannot be dropped, so
"93 modulo 3 cited inputs + 2 paper inputs" is accurate only with
that glue understood. Fix: write the one composition theorem
(mechanical, ~50 lines) and state the headline from its signature.
Also pin each cited input to a source line: exact SdW theorem/page
for both constants, Barina full reference (journal: "Barina, 2025,
J. Supercomputing" only), and confirm the ≤91 restriction and the
1.4784 constant are the literature's, not weakened/strengthened
silently. `m_loc` = `#{j<K: 2≤accelExp (x j)}` in Lean vs literature
"local minima" equivalence is nowhere stated in one place — glossary.

### S1 — No version control, no bibliography (areas 8, 4)
155+ files, 3 days of intensive work, corrections to earlier claims
recorded only as later journal entries, and no git: a single bad
edit or disk loss destroys provenance, and an external reader cannot
diff claim versions. Cited inputs (Barina, SdW, Hercher v3, Tao)
have no `REFERENCES.md`; Hercher was "read in full, no local copy"
(journal line 1905). Fix: `git init` + first commit today (excluding
`.lake`, `__pycache__`, the 21 MB `.npz`), `REFERENCES.md` with
full citations + which exact statement is consumed where.

### S2 — Claim/evidence mapping is not navigable (areas 5, 8)
Strengths are real: failures and counterexamples are recorded
(3n−1 controls throughout, falsified A3 prediction, c₂ "not a clean
constant"), adversarial break-and-improve is systematic, triage_50
ranks 50 directions with evidence lines, literature_50 states its
own limits honestly. But: journal head (lines 84–90) still presents
the 28.12 status as current; `extra2…extra11` filenames are opaque;
the same result lives in journal + track report + script + Lean with
no index row linking claim → status → proof location → script →
Lean theorem; open questions are scattered across every synthesis
(`next_session_queue.md` holds exactly one). Triage counts
(28 checked / 22 partial / 0 untried) inflate externally: directions
never tried (Lie, Galois, matroids) are labelled "checked (closed)"
meaning *dismissed*, conflating the two. Fix: one living
`STATUS.md` table (claim, tier: Lean/paper/computed/heuristic,
dependencies, evidence links, date), journal head pointer to it,
rename triage label to "dismissed, not tried" where applicable.

### S2 — Computational reproducibility gaps (area 4)
Good: exact arithmetic (`Fraction`, integer DFS pruning, Lean
`decide` certificate without `native_decide`) is separated from
float/heuristic work in the journal; seeds are near-universal;
controls test non-vacuity. Gaps: no `requirements.txt` (numpy in 28
scripts, scipy, mpmath — versions unrecorded, so float results are
not bit-reproducible elsewhere); `assert`-based checks vanish under
`python3 -O`; 2 unseeded-random scripts; results `.json`/`.npz`
without generating-command provenance. `src/search.c`: overflow guard
and checkpointing are sound, but checkpoint write is non-atomic
(no temp+rename/fsync/checksum — a crash mid-write silently resets
to start=1 on parse failure, or worse, trusts a torn file),
`strtoull` unchecked (no errno/endptr), chunk loop can wrap for
limit near `UINT64_MAX`, resume trusts a checkpoint from a different
limit, and the committed `search` binary has no build/hash record.
The 10^10 checkpoint itself is records-only: it does not certify
that every n≤10^10 reached 1 independently of trusting the run.
Fixes are small and listed in that order.

### S3 — Internal inconsistencies (areas 5, 8)
`SYSTEM.md` says מישאל cancelled the 80% quota guard on 30.12
(run to 100%); `next_session_queue.md` (same day) says "if ≥80%
pause". One of them will mislead a future session. Journal quota
percentages are process noise embedded in math entries. Fix: single
source for the guard, dated.

### S3 — Paper-only results carry the most risk (area 3)
Density-tail asymptotics, potential-class closures, automaton
dichotomy, sign-blindness, two-point signature: separation of
proved/fitted/heuristic is generally honest (e.g. wC audit found and
fixed F1–F3, explicit constants), but these have no Lean, some rest
on O(1)-lemma sketches audited only in-house, and mixed-sign regimes
were closed only today. Edge cases are handled well where checked
(trivial cycle, negative cycles, `<` vs `≤` at 2^71 — all explicit).
Residual risk is a subtle quantifier/definition slip that only
independent human review or formalization catches. Fix: pick the
one paper result intended for external use and formalize or
externally review that one first; don't spread thinner.

## Independent evaluation (area 10)

- **New?** Unknown — novelty was explicitly not checked, and this
  audit does not change that. literature_50 (15 searches, ~10
  directions) is a scoping scan, not a novelty check.
- **Improves existing?** Potentially, in one narrow place: if correct,
  `m_loc ≥ 93` improves Hercher's `m ≥ 92` by one, conditional on
  the same class of cited inputs Hercher uses, plus two paper inputs
  that must themselves be verified. The Lean formalization of
  Hercher's segment bound / Lemma 9 / bootstrap and the corrections
  to Hercher's printed proofs (Thm 21 gap etc.) are independently
  valuable as verification, regardless of the +1.
- **Depends on known?** Heavily and openly: Barina 2^71, SdW
  opening+upper, Hercher's block mechanism. Nothing here is
  self-contained, and the journal says so.
- **Publishable standalone?** Not yet. Plausible venues after work:
  (a) a short note "m_loc ≥ 93 conditional…" + formalization report;
  (b) an errata/verification note on Hercher; (c) an obstruction
  note (potential classes / sign-blindness / two-point signature).
  Each needs: novelty check (arXiv + MathSciNet/zbMATH for Hercher/
  SdW follow-ups and any post-2023 m-cycle bounds; Barina updates;
  Lagarias bibliography), the S1 composition theorem, full
  references, clean English exposition with definitions matching
  the literature, and independent human review. (b) is the most
  robust because it doesn't depend on the +1 being new.
- **Reproducible by an external mathematician?** Lean: yes in
  principle (pinned toolchain, no sorry/native_decide, axiom prints)
  once they build Mathlib — heavy but standard. Python: mostly,
  modulo unpinned deps. Journal: Hebrew, append-only, opaque
  filenames — the main barrier; README + STATUS + REFERENCES fix
  most of it.

## Done / failed / next

- Done: inventory, 3 script re-runs + C rebuild/run + checkpoint
  verification (all passed), Lean statement spot-check
  (`m_loc_ge_93_of_cited`, `m_loc_ge_92_of_cited_inputs`,
  `CitedVerification`, `StandardVerification`), `README.md` created.
- Failed/not done: full `lake build` re-run; novelty check (out of
  scope, needs the searches above); line-by-line verification of
  paper proofs (spot-check only).
- Next, in order: (1) git init + REFERENCES.md; (2) Lean composition
  theorem to 93 from cited forms; (3) STATUS.md claim table +
  journal-head pointer; (4) requirements.txt + seed the 2 scripts +
  atomic checkpoint in src/search.c; (5) resolve quota-guard
  contradiction; (6) novelty check before any external claim.
