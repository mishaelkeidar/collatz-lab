# ביקורת אזהרות Lean — WARNING_AUDIT

עודכן: 2026-12-30. מעמד: עדכני. מנגנון: `scripts/lean_warnings.py`, בסיס: `reports/warnings_baseline.json`.

## תמונת מצב

- רשומות אזהרה (אחרי כיווץ כפילויות מדויקות ואיגוד module-import לפי קובץ): **23**
- מופעי שורות־אזהרה גולמיים בלוג הבנייה: **654,124** (רובם replay של module-import; המספר אינו יציב בין הרצות ואינו שער)
- לפי חומרה: קריטי 0, גבוה 0, בינוני 0, נמוך 23
- לפי קטגוריה: module-import 23
- אזהרות חדשות מול הבסיס: **0**; תוקנו/נעלמו מהבסיס: **0**; קריטיות: **0**; קבצי module-import שגדלו: **0**
- lint: לא הורץ בהרצה זו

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

- הרצה קודמת (2026-12-30T22:30:51): 23 רשומות, חומרה {'low': 23}, קטגוריות {'module-import': 23}.
- נוכחית: 23 רשומות, חומרה {'low': 23}. היסטוריה מלאה: `data/lean_warnings_history.json`.

## שער הוכחות

קריטי (sorry/sorryAx/אקסיומות לא צפויות) נכשל תמיד, גם אם היה בבסיס. הבדיקה המלאה היא `scripts/check_proof_integrity.py` (סריקת טוקנים + `#print axioms` ל־9 משפטי כותרת; אקסיומות לגיטימיות: propext/Classical.choice/Quot.sound בלבד).

## CI

צעד האזהרות ב־`.github/workflows/ci.yml` המקומי מריץ את הבדיקה על לוג הבנייה; הוספה ל־GitHub ידנית (אין הרשאת workflows לאפליקציה). השורות המדויקות בדוח המפגש וב־SYSTEM.md.
