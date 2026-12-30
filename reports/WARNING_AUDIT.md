# ביקורת אזהרות Lean — WARNING_AUDIT

עודכן: 2026-12-30. מעמד: עדכני. מנגנון: `scripts/lean_warnings.py`, בסיס: `reports/warnings_baseline.json`.

## תמונת מצב

- רשומות אזהרה (אחרי כיווץ כפילויות מדויקות ואיגוד module-import לפי קובץ): **21**
- מופעי שורות־אזהרה גולמיים בלוג הבנייה: **337,752** (רובם replay של module-import; המספר אינו יציב בין הרצות ואינו שער)
- לפי חומרה: קריטי 0, גבוה 0, בינוני 0, נמוך 21
- לפי קטגוריה: module-import 21
- אזהרות חדשות מול הבסיס: **0**; תוקנו/נעלמו מהבסיס: **0**; קריטיות: **0**; קבצי module-import שגדלו: **0**
- lint: lake lint נתמך בגרסה אך אין lint driver מוגדר; --builtin-lint --linters=linter.all בנה הכול מחדש וחרג ממגבלת 20 דקות בביקורת הראשונה (בדיקת מודול בודד עבדה והציגה missingDocs ב-Basic), לכן אינו שער; לינטרי הטקסט המובנים מדווחים בבנייה ונתפסים בסריקה

## מודולים עם ריכוז האזהרות הגבוה ביותר (רשומות)

| קובץ | רשומות |
|---|---:|
| `CollatzLean/BlockCount.lean` | 1 |
| `CollatzLean/Bridge.lean` | 1 |
| `CollatzLean/Composition93.lean` | 1 |
| `CollatzLean/CycleBlocks.lean` | 1 |
| `CollatzLean/CycleBound.lean` | 1 |
| `CollatzLean/CycleSBound.lean` | 1 |
| `CollatzLean/DeltaEnclosure.lean` | 1 |
| `CollatzLean/Extra5Assembly.lean` | 1 |
| `CollatzLean/Extra5ChainsA.lean` | 1 |
| `CollatzLean/Extra5ChainsB.lean` | 1 |
| `CollatzLean/ExtraChain.lean` | 1 |
| `CollatzLean/HercherLemma9.lean` | 1 |

## אזהרות שנותרו (לא module-import)

אין. כל האזהרות האמיתיות תוקנו; נשאר רק רעש module-import המאוגד בבסיס.

## השוואה להרצה קודמת

- הרצה קודמת (2026-12-30T21:03:39): 21 רשומות, חומרה {'low': 21}, קטגוריות {'module-import': 21}.
- נוכחית: 21 רשומות, חומרה {'low': 21}. היסטוריה מלאה: `data/lean_warnings_history.json`.

## שער הוכחות

קריטי (sorry/sorryAx/אקסיומות לא צפויות) נכשל תמיד, גם אם היה בבסיס. הבדיקה המלאה היא `scripts/check_proof_integrity.py` (סריקת טוקנים + `#print axioms` ל־9 משפטי כותרת; אקסיומות לגיטימיות: propext/Classical.choice/Quot.sound בלבד).

## CI

צעד האזהרות ב־`.github/workflows/ci.yml` המקומי מריץ את הבדיקה על לוג הבנייה; הוספה ל־GitHub ידנית (אין הרשאת workflows לאפליקציה). השורות המדויקות בדוח המפגש וב־SYSTEM.md.
