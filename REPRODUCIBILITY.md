# שחזור ואינוונטר סקריפטים — Collatz (30 בדצמבר 2026)

נוצר בסריקת קבצים (imports/seed/assert) ב־30.12.2026; לא כל
הסקריפטים הורצו מחדש במפגש זה — אלה שכן, מסומנים בביקורת
(`reports/track-c/trackC_audit_2026-12-30.md`) וביומן. אין הוכחה ואין טענת חידוש.

## סביבה

- Python 3.12.3 (המכונה הזו); תלויות חיצוניות ב־`requirements.txt`
  (גרסאות כפי שנצפו כאן: numpy 1.26.4, scipy 1.11.4,
  mpmath 1.2.1, sympy 1.12). SMT: z3-solver 5.5.0 / cvc5 1.5.0
  הותקנו למשתמש בלבד (ראו `reports/track-b/trackB_smt_2026-12-30.md`) — אופציונלי.
- הרצה: `python3 <path>/<script>.py` מתיקיית הפרויקט (למשל `python3 experiments/track-c/trackC_signature_2026-12-30.py`). **לא** `python3 -O`:
  בדיקות רבות הן `assert` ונעלמות תחת `-O`.
- סקריפטים בלי `__main__` guard מריצים הכול בייבוא — להריץ
  כסקריפט, לא לייבא.
- חלק מהסקריפטים כותבים קבצי תוצאות (עמודה "כותב") וידרסו אותם;
  `src/search.c` כותב checkpoint — בבדיקה תמיד קובץ זמני, לא
  `data/search_checkpoint.txt` האמיתי.
- Lean: `export PATH="$HOME/.elan/bin:$PATH"; cd collatz-lean && lake build`
  (Lean/Mathlib v4.37.1 נעוצים). CI קיים
  (`collatz-lean/.github/workflows/lean_action_ci.yml`) אך לפי
  הביקורת מעולם לא רץ ואין בו שער `sorryAx` — build עובר גם עם
  `sorry`, לכן השער האמיתי הוא grep נקי־הערות + `#print axioms`.

## בדיקות רגרסיה מול דוגמאות ידועות (מתועדות)

| בדיקה | פקודה | תוצאה צפויה |
|---|---|---|
| שאריות ירידה | `python3 experiments/residue_descent.py` | שניות; `mod 2^16: 2114` לא־מכוסות (3.23%) |
| חתימת שני־נקודות + בקרות 3n−1/שליליים | `python3 experiments/track-c/trackC_signature_2026-12-30.py` | שניות, `ALL CHECKS PASSED` |
| שלילת K=q, שחזור עצמאי + בקרות אי־ריקנות | `python3 experiments/track-a/trackA_kqrepro_2026-12-30.py` | ~1 דקה, `ALL CHECKS PASSED`, אפס שורדים; הורדת ספים/חלון מוצאת שורדים (בקרה) |
| חיפוש C עד 10^6 | `cc -O2 -Wall -Wextra -o /tmp/search src/search.c && /tmp/search 1000000 /tmp/ckpt.txt` | בלי אזהרות; שיא צעדים 837,799/524, שיא גובה 704,511/56,991,483,520 (שיאים ידועים) |
| שיאי checkpoint 10^10 | חישוב big-int עצמאי | 9,780,657,630 → 1,132 צעדים; 8,528,817,511 → פסגה 18,144,594,937,356,598,024 |
| Lean כותרות | `lake build` + `#print axioms` | רק `propext`/`Classical.choice`/`Quot.sound`; לעולם לא `sorryAx` |
| בקרת ביצועי Lean | `python3 scripts/lean_perf_guard.py --check` לפני קימפול; קימפול רק ב־`--build <target> --timeout 600` | אין ממצאי HIGH; חריגת זמן/זיכרון נהרגת ומדווחת (`data/lean_perf_report.json`, בסיס ב־`data/lean_perf_baseline.json`) |
| בקרת אזהרות Lean | `python3 scripts/lean_warnings.py --build --clean --report` לסריקה מלאה; `--log <build.log> --check` מול הבסיס | אין אזהרות חדשות/קריטיות; בסיס ב־`reports/warnings_baseline.json`, דוח ב־`reports/WARNING_AUDIT.md`, היסטוריה ב־`data/lean_warnings_history.json` |
| בקרות שליליות בכלל | מחזור טריוויאלי, מחזורי 3n−1 (5/17), שליליים | חייבות להיחסם/להיכשל מהסיבה הנכונה בכל מנגנון חדש (כלל פרויקט) |

## אקראיות ו־seeds

כל שימושי `random`/`default_rng` שנסרקו מעוגנים ב־seed קבוע
(בדרך כלל 20261229/20261230; חריגים בעמודה). שני הסקריפטים
שהביקורת סימנה כ"אקראיות בלי seed" נבדקו שוב כאן:
`experiments/track-a/trackA_binary_2026-12-29.py` מצהיר "No randomness" ו־
`experiments/track-a/trackA_signature_2026-12-30.py` משתמש בווקטורים קבועים
("random-ish fixed") — כלומר אין בהם אקראיות לא־מעוגנת בפועל,
אבל גם אין seed מפורש לתעד. תוצאות צף (numpy/scipy/mpmath)
אינן bit-reproducible בין גרסאות; תוצאות מדויקות
(`Fraction`/שלמים) כן.

## אינוונטר (69 Python + 3 C, ב־`experiments/` וב־`src/`)

עמודות: תלויות חיצוניות בלבד (השאר stdlib); seed אם יש אקראיות;
`assert` = מספר בדיקות; ✓ = מדפיס `ALL CHECKS PASSED` (או
`ALL EXACT CHECKS`); דוח = קובץ `.md` בעל אותו שם־בסיס, אם קיים.
זמני ריצה אינם מתועדים לרוב הסקריפטים — להניח שניות עד דקות,
וחלקם (SMT ~6 דקות, kqrepro ~1 דקה) ארוכים יותר.

| סקריפט | שורות | תלויות | seed | assert | ✓ | כותב | דוח |
|---|---:|---|---|---:|---|---|---|
| `experiments/adversarial_fingerprint_2026-12-29.py` | 188 | — | 20261229 | 10 | — | — | — |
| `experiments/adversarial_memory_2026-12-29.py` | 210 | numpy | — | 0 | — | — | — |
| `experiments/adversarial_tail_2026-12-29.py` | 173 | numpy, scipy | — | 3 | — | — | — |
| `experiments/cegis_potential.py` | 761 | numpy, scipy | 20261229 | 4 | — | `data/cegis_potential_results.json` | — |
| `src/collatz.py` | 94 | — | — | 0 | — | — | — |
| `src/cycle_check.py` | 76 | — | — | 0 | — | — | — |
| `experiments/cyclic_experiment.py` | 465 | — | 20261229 | 14 | — | — | — |
| `experiments/fourier_test_2026-12-30.py` | 290 | numpy | 20261230 | 0 | — | — | — |
| `experiments/residue_descent.py` | 39 | — | — | 0 | — | — | — |
| `src/search.c` | 95 | — | — | 0 | — | — | — |
| `experiments/track-a/trackA_2026-12-29_2000.py` | 262 | mpmath | — | 29 | ✓ | — | `reports/track-a/trackA_2026-12-29_2000.md` |
| `experiments/track-a/trackA_2026-12-29_explore.py` | 300 | numpy, scipy | — | 7 | — | — | `reports/track-a/trackA_2026-12-29_explore.md` |
| `experiments/track-a/trackA_2026-12-29_extra10.py` | 436 | — | — | 14 | — | — | `reports/track-a/trackA_2026-12-29_extra10.md` |
| `experiments/track-a/trackA_2026-12-29_extra4.py` | 172 | mpmath | — | 24 | ✓ | — | `reports/track-a/trackA_2026-12-29_extra4.md` |
| `experiments/track-a/trackA_2026-12-29_extra5.py` | 221 | mpmath | — | 19 | ✓ | — | `reports/track-a/trackA_2026-12-29_extra5.md` |
| `experiments/track-a/trackA_2026-12-29_extra6.py` | 172 | mpmath | — | 23 | ✓ | — | `reports/track-a/trackA_2026-12-29_extra6.md` |
| `experiments/track-a/trackA_binary_2026-12-29.py` | 511 | — | — | 52 | ✓ | — | `reports/track-a/trackA_binary_2026-12-29.md` |
| `experiments/track-a/trackA_bitmetrics_2026-12-29.py` | 537 | numpy | 20261229 | 21 | — | — | `reports/track-a/trackA_bitmetrics_2026-12-29.md` |
| `experiments/track-a/trackA_carry_2026-12-30.py` | 342 | — | — | 55 | — | — | `reports/track-a/trackA_carry_2026-12-30.md` |
| `experiments/track-a/trackA_cf.py` | 44 | mpmath | — | 0 | — | — | — |
| `experiments/track-a/trackA_coalescence_2026-12-29.c` | 265 | — | — | 0 | — | — | `reports/track-a/trackA_coalescence_2026-12-29.md` |
| `experiments/track-a/trackA_coalescence_checks_2026-12-29.py` | 259 | — | 1, 20261229 | 15 | ✓ | — | — |
| `experiments/track-a/trackA_continuation_2026-12-30.py` | 299 | — | — | 8 | ✓ | — | `reports/track-a/trackA_continuation_2026-12-30.md` |
| `experiments/track-a/trackA_cycle_extend.c` | 65 | — | — | 0 | — | — | — |
| `experiments/track-a/trackA_deepen_2026-12-30.py` | 355 | numpy, scipy | 20261230 | 34 | ✓ | — | `reports/track-a/trackA_deepen_2026-12-30.md` |
| `experiments/track-a/trackA_fingerprint_2026-12-29.py` | 237 | — | 20261229 | 13 | — | — | `reports/track-a/trackA_fingerprint_2026-12-29.md` |
| `experiments/track-a/trackA_kq_2026-12-30.py` | 410 | — | 20261230 | 16 | — | — | `reports/track-a/trackA_kq_2026-12-30.md` |
| `experiments/track-a/trackA_kqrepro_2026-12-30.py` | 514 | — | 20261230 | 34 | ✓ | — | `reports/track-a/trackA_kqrepro_2026-12-30.md` |
| `experiments/track-a/trackA_rigorous_2026-12-29_am.py` | 182 | mpmath | — | 2 | ✓ | — | — |
| `experiments/track-a/trackA_rigorous_2026-12-29_extra.py` | 139 | — | — | 10 | ✓ | — | — |
| `experiments/track-a/trackA_rotation_2026-12-29.py` | 124 | — | — | 7 | ✓ | — | `reports/track-a/trackA_rotation_2026-12-29.md` |
| `experiments/track-a/trackA_signature_2026-12-30.py` | 218 | — | — | 22 | ✓ | — | `reports/track-a/trackA_signature_2026-12-30.md` |
| `experiments/track-a/trackA_untried16_2026-12-30.py` | 141 | sympy | — | 0 | — | — | `reports/track-a/trackA_untried16_2026-12-30.md` |
| `experiments/track-b/trackB_2026-12-29_1400.py` | 927 | mpmath, numpy, scipy | — | 14 | — | `trackB_midday_cache.npz` | `reports/track-b/trackB_2026-12-29_1400.md` |
| `experiments/track-b/trackB_2026-12-29_2000.py` | 467 | numpy, scipy | 20261229 | 23 | ✓ | `data/trackB_2026-12-29_2000_results.json` | `reports/track-b/trackB_2026-12-29_2000.md` |
| `experiments/track-b/trackB_2026-12-29_explore.py` | 272 | numpy | — | 5 | ✓ | — | `reports/track-b/trackB_2026-12-29_explore.md` |
| `experiments/track-b/trackB_2026-12-29_extra10.py` | 282 | — | — | 19 | ✓ | — | `reports/track-b/trackB_2026-12-29_extra10.md` |
| `experiments/track-b/trackB_2026-12-29_extra11.py` | 1191 | numpy, scipy | 1 | 29 | ✓ | `trackB_midday_cache.npz` | `reports/track-b/trackB_2026-12-29_extra11.md` |
| `experiments/track-b/trackB_2026-12-29_extra6.py` | 848 | mpmath, numpy, scipy | — | 17 | ✓ | — | `reports/track-b/trackB_2026-12-29_extra6.md` |
| `experiments/track-b/trackB_2026-12-29_extra7.py` | 1099 | mpmath, numpy, scipy | 2 | 24 | ✓ | — | `reports/track-b/trackB_2026-12-29_extra7.md` |
| `experiments/track-b/trackB_2026-12-29_midday.py` | 578 | numpy, scipy | 1 | 1 | — | `trackB_midday_cache.npz` | `reports/track-b/trackB_2026-12-29_midday.md` |
| `experiments/track-b/trackB_2026-12-29_midday2.py` | 883 | numpy, scipy | — | 5 | — | `trackB_midday_cache.npz` | `reports/track-b/trackB_2026-12-29_midday2.md` |
| `experiments/track-b/trackB_bitruns_2026-12-29.py` | 447 | — | 20261229 | 16 | — | — | `reports/track-b/trackB_bitruns_2026-12-29.md` |
| `experiments/track-b/trackB_boundaries_2026-12-29.py` | 372 | numpy | — | 3 | — | — | `reports/track-b/trackB_boundaries_2026-12-29.md` |
| `experiments/track-b/trackB_bridge_2026-12-30_0800.py` | 141 | — | — | 21 | ✓ | — | `reports/track-b/trackB_bridge_2026-12-30_0800.md` |
| `experiments/track-b/trackB_c2_2026-12-29_extra4.py` | 549 | mpmath, numpy, scipy | — | 8 | ✓ | — | — |
| `experiments/track-b/trackB_correction_2026-12-29_extra3.py` | 342 | mpmath, numpy, scipy | — | 7 | ✓ | — | — |
| `experiments/track-b/trackB_deepen_2026-12-30.py` | 298 | — | — | 26 | ✓ | — | `reports/track-b/trackB_deepen_2026-12-30.md` |
| `experiments/track-b/trackB_dp_2026-12-29_extra5.py` | 860 | mpmath, numpy, scipy | 1 | 14 | ✓ | — | — |
| `experiments/track-b/trackB_extra5chains_2026-12-30.py` | 186 | mpmath | — | 19 | — | `extra5b_certs.lean.txt` | — |
| `experiments/track-b/trackB_memory_2026-12-29.py` | 488 | numpy | 20261229 | 2 | — | `data/trackB_memory_2026-12-29_results.json` | `reports/track-b/trackB_memory_2026-12-29.md` |
| `experiments/track-b/trackB_run2run.py` | 286 | numpy | — | 8 | — | — | — |
| `experiments/track-b/trackB_runs.py` | 140 | — | — | 11 | — | — | — |
| `experiments/track-b/trackB_signature_2026-12-30.py` | 475 | numpy | 20261230 | 22 | ✓ | — | `reports/track-b/trackB_signature_2026-12-30.md` |
| `experiments/track-b/trackB_smt_2026-12-30.py` | 458 | z3 | — | 9 | — | — | `reports/track-b/trackB_smt_2026-12-30.md` |
| `experiments/track-b/trackB_tail_2026-12-29_extra.py` | 282 | mpmath, numpy, scipy | 20261229 | 10 | — | — | — |
| `experiments/track-b/trackB_tau_2026-12-29_extra2.py` | 254 | numpy, scipy | — | 10 | ✓ | — | — |
| `experiments/track-b/trackB_transition_graph_2026-12-29.py` | 525 | — | 20261229 | 38 | ✓ | — | `reports/track-b/trackB_transition_graph_2026-12-29.md` |
| `experiments/track-b/trackB_untried16_2026-12-30.py` | 839 | — | 20261230 | 29 | ✓ | — | `reports/track-b/trackB_untried16_2026-12-30.md` |
| `experiments/track-c/trackC_2026-12-29_explore.py` | 247 | numpy, scipy | 20261229 | 2 | ✓ | — | `reports/track-c/trackC_2026-12-29_explore.md` |
| `experiments/track-c/trackC_2026-12-29_extra10.py` | 24 | — | — | 2 | ✓ | — | `reports/track-c/trackC_2026-12-29_extra10.md` |
| `experiments/track-c/trackC_automaton_2026-12-30.py` | 352 | — | — | 18 | ✓ | — | `reports/track-c/trackC_automaton_2026-12-30.md` |
| `experiments/track-c/trackC_bitlaw_2026-12-29.py` | 490 | numpy, scipy | 20261229 | 25 | — | `data/trackC_bitlaw_2026-12-29_results.json` | `reports/track-c/trackC_bitlaw_2026-12-29.md` |
| `experiments/track-c/trackC_compression_2026-12-29.py` | 471 | numpy | 20261229 | 5 | ✓ | — | `reports/track-c/trackC_compression_2026-12-29.md` |
| `experiments/track-c/trackC_cycle_bound_certificate.py` | 128 | — | — | 8 | ✓ | — | — |
| `experiments/track-c/trackC_deepen_2026-12-30.py` | 432 | numpy | — | 32 | ✓ | — | `reports/track-c/trackC_deepen_2026-12-30.md` |
| `experiments/track-c/trackC_entropy_2026-12-29.py` | 158 | — | 20261229 | 3 | — | — | `reports/track-c/trackC_entropy_2026-12-29.md` |
| `experiments/track-c/trackC_escape_2026-12-30.py` | 333 | — | 12345 | 7 | ✓ | — | `reports/track-c/trackC_escape_2026-12-30.md` |
| `experiments/track-c/trackC_extra5audit_2026-12-30.py` | 233 | mpmath | — | 19 | — | — | `reports/track-c/trackC_extra5audit_2026-12-30.md` |
| `experiments/track-c/trackC_signature_2026-12-30.py` | 157 | — | — | 24 | ✓ | — | `reports/track-c/trackC_signature_2026-12-30.md` |
| `experiments/track-c/trackC_untried16_2026-12-30.py` | 177 | — | — | 0 | — | — | `reports/track-c/trackC_untried16_2026-12-30.md` |
| `experiments/track-c/trackC_wcaudit_2026-12-30.py` | 519 | — | 12345, 999 | 43 | ✓ | — | `reports/track-c/trackC_wcaudit_2026-12-30.md` |

הערות C: `src/search.c` (שימוש: `./search <limit> <checkpoint>`);
`experiments/track-a/trackA_coalescence_2026-12-29.c` (argv: N, `full`/`scale`;
xorshift64 עם seed קבוע, לפי כותרת הקובץ; דורש `-lm`);
`experiments/track-a/trackA_cycle_extend.c` (מיצוי הרכבים, `__int128` מדויק).
בינארי `search` הקיים בתיקייה בלי רשומת build/hash (ביקורת).

קבצי תוצאות בלי provenance מלא: `trackB_midday_cache.npz`
(~21MB, נכתב/נקרא ע"י סקריפטי midday/extra11/1400),
`data/cegis_potential_results.json`, `data/cyclic_experiment_results.txt`,
`data/fourier_test_2026-12-30.txt`, וקבצי `*_results.json` שבעמודה.
