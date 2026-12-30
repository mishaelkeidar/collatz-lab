# ביקורת מאוחדת — מסלול C (Lean + חישוב + תיעוד), 30.12.2026 ערב

אין הוכחה של השערת קולץ, אין טענת חידוש, ומסלול בורח יחיד לא
נשלל. הביקורת קראה `SYSTEM.md`, `STATUS.md`,
`REPRODUCIBILITY.md`, `README.md`,
`reports/ARCHITECTURE_AUDIT_2026-12-30.md` וסוף `proof_notes.md`
(4,166 שורות בעת הבדיקה), וסרקה את קוד ה־Lean, הניסויים
והנתונים כפי שהיו בערב 30.12.2026. מסלולים מקבילים עבדו באותו
זמן, ולכן ספירות קבצים הן צילום־רגע מסומן־תאריך, לא קבוע.

## שערים שהורצו (תוצאות בפועל)

| שער | פקודה | תוצאה |
|---|---|---|
| ביצועי Lean | `python3 scripts/lean_perf_guard.py --check` | **PASS**, 0 ממצאי HIGH; 38 קבצים נסרקו, 228 ממצאים מעל INFO, 338 `decide` קטנים תקינים. סיכון קובץ מרבי: `Extra5ChainsA.lean` 440, `KqDfsCert.lean` 175 (שניהם 0 HIGH) |
| שלמות הוכחה | `python3 scripts/check_proof_integrity.py` (עם `~/.elan/bin` ב־PATH) | **PASS**: סריקת טוקנים על 39 קבצי Lean, 0 פגיעות אסורות בקוד; perf guard PASS; 9 משפטי־כותרת עם אקסיומות סטנדרטיות בלבד (`propext`, `Classical.choice`, `Quot.sound`), כולל `m_loc_ge_93_of_standardVerification` |
| רגרסיה | `python3 scripts/regression_checks.py` | **PASS**: דוגמאות ידועות (27→111/9232, 871→178 עד 1000), שיאי checkpoint מאומתים במדויק, `src/search.c` מתקמפל בלי אזהרות ומושווה ל־Python עד 10^6 |

הערה תפעולית: בלי `~/.elan/bin` ב־PATH שער השלמות נכשל
(`lake not found`) — זו דרישת סביבה מתועדת, לא כשל הוכחה.
לא בוצע קימפול Lean חדש במסלול זה מעבר לשערים; ה־perf guard
הורץ ראשון, כנדרש.

## 1. ביקורת Lean

### מבנה וגרף תלויות

36 מודולים ב־`collatz-lean/CollatzLean/` + שורש
`CollatzLean.lean`, סה"כ 18,540 שורות; בנוסף שני קבצי Lean
מחוץ לפרויקט: `lean/Collatz.lean` (הלמה המוקדמת
`descent_mod4`) ו־`reports/audit_bridge_2026-12-30/Audit.lean`
(ביקורת) — לכן השערים סורקים 38–39 קבצים. השורש מייבא את כל
36 המודולים; אין מודול יתום ואין מעגלי ייבוא. ייבואי Mathlib
ספציפיים בלבד, לעולם לא `import Mathlib`.

שרשרת ההרכבה המרכזית (`Composition93`, סגור טרנזיטיבי של
20 מודולים כולל עצמו):

`CycleBound → Connection (accel/accelExp) → Runs → RunEnd →
HercherLemma9`, ועוד `SegmentBound`, `ExtraChain →
CycleSBound → CycleBlocks`, `Bridge`, `DeltaEnclosure`,
`MlocChain`, `Extra5ChainsA` (41 שרשראות extra5),
`PredVerification`, `Extra5Assembly`, `VerificationConversion`,
`KqChecker → KqDfsCert → KqExclusion → Composition93`.

16 מודולים אינם בשרשרת המרכזית (נבנים מהשורש, מוכחים, אך
אינם נצרכים על ידי משפט־הכותרת): `Basic` (שארית תבנית,
`def hello`), `BlockCount/BlockIterate/BlockList/BlockAffine`,
`JointClass`, `NextRun`, `Extra5ChainsB` (פורמליזציה שנייה
עצמאית של שלילת `m_loc≤90` — כפילות מכוונת וטובה),
`HistoryMerge`, `MinimalCounterexample` (חדש הערב, 653
שורות), `PaperInputs93` (צמצום `hKq92`, טרם מחובר להרכבה),
`MersenneObstruction`, `NegativeCycles`, `NegativeCycleEq`,
`NegativeConnection`, `Rotation`.

צמתים מרכזיים (ייבוא נכנס, כולל השורש): `CycleBlocks`,
`MlocChain`, `PredVerification`, `RunEnd`, `Connection` — 4
כל אחד. ה־perf guard מסמן את `MlocChain` (סיכון 52, מיובא
על ידי 4) כמועמד לבידוד חישוב כבד כדי שעריכות ליבה לא
יקמפלו אותו מחדש.

### Composition93 והנחותיו

`m_loc_ge_93_of_standardVerification` הוא משפט הרכבה אחד
אמיתי: `StandardVerification (2^71)` + אי־טריוויאליות גוזרים
בפנים את `hmin`/`hpred` (דרך `VerificationConversion` ו־
`PredVerification`), ופתיחת/חסם Simons–de Weger מונחים רק
בצורת `1 ≤ m ≤ 91` על ה־`m_loc` בפועל — אין אינסטנציאציה
ב־`m_loc=0`. ההנחות הנותרות מפורשות ומדויקות: (i) האימות
המצוטט `2^71`, (ii) אי־טריוויאליות, (iii) פתיחה
`700000000000 ≤ K` וחסם עליון `K < 14784/10000·m·(log₂3)^m`
ב־`1≤m≤91`, (iv) `hKq92` על נייר, (v) `hTwin92` בממשק
המוחלש הקשור למחזור (`hn_mem`, `hsum_T`, `K=plateauK0`).
המסקנה לא הוחלשה. זה סוגר את ממצאי הביקורת הארכיטקטונית
1 ו־3. מה שנותר פתוח במכוון: פורמליזציית שני קלטי־הנייר
(הצמצום ב־`PaperInputs93` עדיין לא מחובר), אימות מקור
Simons–de Weger, ושקילות `m_loc` מול סימון הספרות (מתועדת
כאזהרה, לא נטענת).

### כפילויות והגדרות קנוניות

- **אין כפילות שמות הגדרות**: 109 הגדרות, כולן ייחודיות;
  619 משפטים/למות, כפילות שם אחת ידועה:
  `CollatzFormal.accel_iterate_odd_pos` מוגדר גם ב־`Runs.lean`
  וגם ב־`HistoryMerge.lean` (השני מצליל על הראשון בשקט;
  `#print axioms` בשני הקבצים מצביע על אותו שם מלא). לא
  תוקן כאן — שינוי שם דורש בדיקת השפעה על כל הקוראים
  (כ־20 אתרי קריאה), ואינו זול־בטוח בביקורת.
- **מפות סטנדרטיות מקבילות בלי למות שקילות**: `collatz`
  (`VerificationConversion`), `collatzStep` (`HistoryMerge`,
  וגם ב־`lean/Collatz.lean` מחוץ לפרויקט), `collatzInt`
  (`NegativeCycles`, על `Int`), `shortcutStep`
  (`HercherLemma9`), וזוגות מואצים `accel/accelExp`
  (`Connection`, קנוני) מול `accelInt/accelIntExp`
  (`NegativeConnection`). ההגדרות זהות בצורתן אך אינן
  מקושרות בלמות `rfl`/שקילות, ולכן אי־אפשר להעביר תוצאה
  בין מודולים בלי הוכחת גשר. מומלץ: `collatz` כקנוני למפה
  הסטנדרטית על `ℕ`, ולמת שקילות חד־שורתית לכל כפילות.
- **אין `def m_loc` / `def CitedInputs`**: ביטוי הספירה
  `(filter (fun j => 2 ≤ accelExp (x j)) (range K)).card`
  מופיע 148 פעמים, `700000000000` 218 פעמים,
  `14784 / 10000` 139 פעמים. `plateauK0` כן מוגדר פעם אחת
  (`ExtraChain`) ומשמש 89 פעמים — הדגם הנכון. הגדרת
  `m_loc` קנונית היא הרפקטור בעל הערך הגבוה ביותר לקריאות
  ולביקורת חיצונית, אבל היא נוגעת ב־148 אתרים ולכן לא
  בוצעה בביקורת זו.
- שלוש הרכבות `m_loc≥92` מקבילות (`MlocChain.m_loc_ge_92_of_cited`,
  `Extra5ChainsA.m_loc_ge_92_of_cited_inputs`,
  `Extra5Assembly.assembly_*`): רק שרשרת אחת נצרכת
  בהרכבה ל־93; האחרות הן ביקורת־צולבת שימושית אך כדאי
  לסמן במפורש מי קנונית.
- `KqChecker.lean` ו־`KqDfsCert.lean` חסרי `#print axioms`
  בסוף הקובץ (כל שאר המודולים מלבד `Basic` יש להם); שער
  השלמות מכסה את משפטי־הכותרת, אבל תעודת ה־DFS עצמה לא
  מודפסת־אקסיומות מקומית.
- 27 `set_option` (בעיקר `exponentiation.threshold 512`,
  `maxRecDepth 8192`) — ה־perf guard מסמן אותם MEDIUM;
  כולם בקבצי שרשרת/תעודות ומוצדקים בהקשר, אך לא כולם עם
  הערת הצדקה צמודה.

## 2. ביקורת חישובית

צילום־רגע: 76 קבצי Python ב־`experiments/` (+2 ב־`src/`,
3 ב־`scripts/`), 3 קבצי C, 9 קבצים ב־`data/`.
`REPRODUCIBILITY.md` מאנוונטר 69+3 נכון לבוקר 30.12 — נוספו
מאז סקריפטי צהריים/ערב (סינתזה, twindow93, ell1branch,
neverbelo​w ועוד) שאינם באינוונטר.

### מה תקין

- **תעודות חישוביות ניתנות לאימות עצמאי קיימות היכן שזה
  קריטי**: שלילת `K=q` ב־92 מגובה בתעודת Lean מקוטעת
  (`KqChecker` + `KqDfsCert`: 17 מקטעי `kqAdvance 2500`,
  `kqIter_true` ב־`decide` בגרעין) ובשחזור Python עצמאי עם
  בקרות אי־ריקנות (`trackA_kqrepro`); שלילת `m_loc≤90`
  בשתי פורמליזציות (A: שרשראות מפורשות; B: תעודות Bool
  `LevelCert.check`/`chainCheck` עם `by decide` לכל m).
  אלה אינם "DFS בלי תעודה".
- אריתמטיקה נושאת־משקל בניסויי המחזורים היא מדויקת
  (`Fraction`/שלמים, מרווחי ln רציונליים); float משמש
  לניחוש/הדפסה ומאומת במדויק אחר כך (למשל twindow93).
  42 סקריפטים משתמשים ב־`Fraction`; 57 נוגעים ב־float/
  numpy/scipy/mpmath — בעיקר היוריסטיקות זנב/פוטנציאל,
  מסומנות ככאלה ביומן.
- `src/search.c`: שומר overflow מפורש לפני `3n+1`
  (`n > (UINT64_MAX-1)/3` → יציאה 3), תקרת צעדים, ושיאי
  ה־checkpoint עד 10^10 אומתו ב־big ints וברגרסיה.
- C נוספים: `trackA_coalescence` עם שומר overflow ו־seed
  xorshift קבוע; `trackA_cycle_extend` מדויק ב־`__int128`.
- אקראיות: כמעט הכול מזורע (בדרך כלל 20261229/20261230).
  שני קבצים מכילים את המילה random בלי seed מפורש אך בלי
  אקראיות בפועל (`trackA_signature` — וקטורים קבועים;
  `trackC_compression` — לבדוק/לתעד).

### ממצאים (מדורגים)

**גבוהה — גבולות/תעודות:**
1. **DFS של 93 בלי תעודה**: שלילת `K=2q` ב־`m_loc=93`
   (327 צמתים, אפס שורדים) ושלילת `K=q` ב־92 לפני התעודה
   הן חישוב Python מדויק עם ביקורת עצמאית, אבל ל־93 אין
   תעודת Lean ואין קובץ תעודה עצמאי; בנוסף ביקורת 20:00
   מצאה גבול `glo` מוסט ב־1, באג רדום `Tv=None` ב־companion
   ו־docstring מיושן ב־twindow93 — לפני כל טענת מיצוי
   ל־`t=1` אלה חייבים תיקון והרצה מחדש. `t=1` עצמו לא
   מוצה (400K–750K צמתים בלי שורד ובלי מיצוי) ומדווח
   בכנות כלא־מוצה.
2. **SMT אטום**: שלילות `m≤21, 23–25` תלויות בתקינות z3
   והקידוד; אין תעודת unsat ניתנת־לבדיקה עצמאית (רק
   core/proof ל־`m=3` כהדגמה). `m=22,26` היו `unknown`
   בריצה המתוסרטת — מתועד נכון ב־STATUS, אסור לקצר ל"כל
   `m≤25`".

**בינונית — שחזור ו־checkpoint:**
3. **checkpoint לא אטומי**: `src/search.c` כותב ב־
   `fopen(ckpt,"w")` (קיטום ואז כתיבה, בלי tmp+rename,
   בלי fsync, בלי checksum). קריסה באמצע משאירה קובץ
   חלקי; בקריאה, `fscanf != 5` מאפס רק את `start` אך
   משאיר ערכי שיא חלקיים שנטענו — מצב מעורב אפשרי.
   בנוסף `strtoull` בלי בדיקת `errno`/endptr (גם ב־
   coalescence), ו־`end+1`/`base+=chunk` עלולים לגלוש
   ב־`limit` קרוב ל־`UINT64_MAX` (לא רלוונטי ל־10^10,
   אבל הגבול המדווח צריך להיות הגבול הבטוח בפועל).
   ה־checkpoint עצמו אינו תעודה שכל `n≤10^10` הגיע ל־1.
4. **provenance חלקי ב־data/**: קבצי `*_results.json`,
   `cegis_potential_results.json`, `cyclic_experiment_results.txt`,
   `fourier_test_2026-12-30.txt` בלי seed/פרמטרים/גרסת־קוד
   בתוך הקובץ; `trackB_midday_cache.npz` (~21MB) בשורש,
   מחוץ ל־`data/`, בלי רשומת provenance (מוחרג מ־git
   כ־`*.npz`); בינארי `search` בשורש בלי רשומת build/hash
   (מוחרג מ־git). `data/lean_perf_*.json` כן מתועדים.
5. **אינוונטר מיושן**: `REPRODUCIBILITY.md` (69) מול בפועל
   (76 ב־experiments) — סקריפטי ערב אינם רשומים עם
   seed/תלויות/זמן־ריצה. 50 מ־81 סקריפטי Python בלי
   `__main__` guard (רצים בייבוא); בדיקות `assert` נעלמות
   תחת `python3 -O` (מתועד, אבל שברירי).

**נמוכה:**
6. תוצאות float אינן bit-reproducible בין גרסאות
   numpy/scipy/mpmath (מתועד); קבועי זנב מותאמים אינם
   קבועים נקיים (מתועד ב־STATUS).
7. סקריפטים שכותבים קבצים (12) דורסים פלט קודם בלי
   אזהרה; חלקם כותבים ל־`/tmp` (extra5chains) — התעודה
   שנוצרה שם אינה נשמרת בפרויקט.

לא שוכתבו ניסויים ולא תוקן קוד חישובי במסלול זה: התיקונים
הזולים־בטוחים היחידים היו תיעודיים (למטה). תיקון
checkpoint אטומי ו־`strtoull` הם קטנים אך משנים קוד
נושא־תוצאה ודורשים הרצת רגרסיה ייעודית — מומלצים כצעד
הבא, לא כעריכת־ביקורת שקטה.

## 3. סנכרון תיעוד

### אי־התאמות שנמצאו

- **README היה מיושן מהותית**: טען שאין משפט הרכבה, ש־
  `hTwin92` חזק מדי וספיקותו לא נבדקה, שאין git/מילון,
  ו־CI בנתיב לא־קיים (`collatz-lean/.github/...`) בלי שער
  `sorryAx`; ספירות (3,931 שורות יומן, 85 דוחות, 67
  סקריפטים, 7 קבצי data, 34 מודולים) היו של בוקר 30.12.
  **תוקן במסלול זה** (ראו רשימת תיקונים).
- **STATUS**: שורת ההערכה העצמאית עדיין אומרת "`hTwin92`
  בממשקו הנוכחי עלול להיות חזק מדי, ואין משפט הרכבה אחד"
  — סותר את טבלת־הטענות של אותו קובץ (שמעודכנת). לא נערך
  כאן (הרכז מסנתז); מומלץ לתקן בסינתזה. גם "4701 jobs"
  מול 4703 בביקורת/יומן.
- **REPRODUCIBILITY**: טוען CI "מעולם לא רץ ואין בו שער
  sorryAx" בנתיב `collatz-lean/.github/...` — בפועל
  `.github/workflows/ci.yml` בשורש כולל perf guard + שער
  שלמות + רגרסיה, אך אינו רץ ב־GitHub בלי הוספה ידנית
  (הרשאת workflows). הניסוח צריך להבחין מקומי מול GitHub.
  אינוונטר 69 מיושן (למעלה).
- **collatz-lean/README**: כותרת־תוצאה מצביעה על
  `m_loc_ge_93_of_cited` כראשית במקום משפט ההרכבה, מפת
  המודולים אינה כוללת `Composition93`/`PaperInputs93`/
  `MinimalCounterexample` כחלק מהתמונה העדכנית, וקישור
  הביקורת מצביע לנתיב שגוי (`~/workspace/collatz/trackB_audit...`
  במקום `reports/track-b/...`). לא נערך כאן מעבר ל־README
  הראשי; מומלץ עדכון.
- **scripts/README**: אינו מזכיר את `lean_perf_guard.py`,
  וטוען "no pinned requirements, some unseeded randomness"
  ו"אין remote" — שלושתם מיושנים.
- **SYSTEM מול RESEARCH_SYSTEM**: `RESEARCH_SYSTEM.md`
  (חדש הערב, טרם ב־git בעת הבדיקה) מסמן עצמו "מעמד: עדכני"
  ומשלים את SYSTEM, אבל README אינו מפנה אליו, וחלוקת
  הסמכות בין שני המסמכים עלולה להתפצל. מומלץ שורת הפניה
  ב־README וב־SYSTEM.
- **סימון עדכני/היסטורי**: דוחות `reports/` (104 קבצי md)
  אינם מסומנים שיטתית כעדכני/היסטורי/מוחלף; ראש
  `proof_notes.md` הוא סטטוס 28.12 (README מזהיר לקרוא
  מהסוף). שמות `extraN` אטומים. זהו חוב ניווט, לא חוב
  נכונות — הסטטוסים בתוך הדוחות כנים.
- קבצים בשורש מחוץ למבנה: `search` (בינארי),
  `trackB_midday_cache.npz` (21MB) — שניהם מוחרגי־git אך
  מפרים את כלל "בשורש רק מסמכים מרכזיים והיומן".

### מה מסונכרן היטב

טבלת־הטענות ב־STATUS מול היומן והקוד (כולל הסתייגויות
MinimalCounterexample וחסם־6 לצורת־שרשרת בלבד), מילון
הסימונים הקנוני, אזהרת שקילות `m_loc`, תיקון SMT, וסימון
דרגות (מאומת/נייר/מחושב/מצוטט/היוריסטי) — עקביים. אין
טענת הוכחה או חידוש בשום מסמך מרכזי.

## תיקונים שבוצעו במסלול זה

1. `README.md` בלבד (תיקון עובדתי קטן, מותר לפי ההנחיה):
   ספירות מעודכנות לערב 30.12.2026 עם סימון־תאריך מפורש;
   `hTwin92` מוחלש + משפט הרכבה `Composition93` במקום
   אזהרת־הביקורת המיושנת; שורת ההמרה מפנה להרכבה; סעיף
   המגבלות מתוקן (מילון ב־STATUS, git/GitHub, CI מקומי
   הדורש הוספה ידנית, שלושת השערים כולל perf guard).
   לא נערכו `proof_notes.md`/`STATUS.md`, לא שונו הגדרות
   Lean, ולא שוכתבו ניסויים.

## המלצות לפי סדר

1. סינתזה: תקן את פסקת ההערכה ב־STATUS; עדכן
   `collatz-lean/README`, `scripts/README`,
   `REPRODUCIBILITY` (CI + אינוונטר ערב) והפניה ל־
   `RESEARCH_SYSTEM.md` מ־README/SYSTEM.
2. תקן `glo`/`Tv`/docstring ב־twindow93 והרץ מחדש לפני
   כל טענת מיצוי `t=1`; שקול תעודת Lean ל־`K=2q` ב־93
   בדגם `KqDfsCert`.
3. checkpoint אטומי (tmp+rename+fsync) + בדיקת `strtoull`
   ב־`src/search.c`, עם רגרסיה; העבר `trackB_midday_cache.npz`
   ל־`data/` או תעד provenance.
4. רפקטור `def m_loc` + קבועי־קלט מצוטטים כהגדרות, למות
   שקילות למפות הסטנדרטיות, שינוי שם כפילות
   `accel_iterate_odd_pos`, `#print axioms` ל־KqChecker/
   KqDfsCert, הסרת `Basic.lean` — כל אחד עם build + שערים.
5. סימון דוחות כעדכני/היסטורי/מוחלף (אינדקס אחד מספיק).
