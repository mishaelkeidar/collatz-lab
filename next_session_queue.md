# Next session queue

אין פריטים פתוחים כרגע. פריט שנבדק מסומן כבוצע ואין בודקים אותו שוב.

## בוצע 2026-12-30 — characterize escaping orbit by infinite continuation conditions

השאלה נבדקה כבר באותו בוקר (מפגש שהתחיל ב־10:44, מכסה 78% בתחילתו), ולא נדחתה ל־14:00: אפיון מדויק קיים, אבל הוא או שקול לבריחה עצמה ולכן מעגלי כמנוף הוכחה, או חלש ממנה ועיוור־סימן, ומתקיים גם למחזורים שליליים ול־3n−1. אין לבדוק שוב במפגש של 14:00.

מישאל asked: did we check whether an escaping Collatz orbit can be characterized by infinite continuation conditions, without assuming in advance that the orbit escapes? If not, check at 14:00.

Partial prior work: survival set in Z2 (closed, perfect, nowhere dense, Hausdorff dimension ~0.9499555 modulo cited theorem), tail/stopping-time asymptotics, boundary-term obstruction from the two-point signature session (2026-12-30 morning): in an escaping orbit there is no complementary segment, boundary term is free, A/m can be 4/3 with no Diophantine constraint; the missing theorem is equivalent to the conjecture.

Task for 14:00 session: formalize "infinite continuation conditions" precisely (e.g. infinite exponent word with growth condition, nested residue classes / inverse limit, tail minima conditions); prove what characterization is possible without assuming escape; adversarially test whether the characterization distinguishes escaping from merely long finite orbits and 3n-1 controls; state exact gap. Credit מישאל's question. Check quota and state it; מישאל cancelled the 80% guard 2026-12-30, run to 100%.

## פתוח — מהסינתזה של 30.12 צהריים

הערה 30.12 19:41: מפגש נוסף התחיל עכשיו על פריטים 1–2; מפגש 20:00 המתוזמן לא יחזור עליהם אלא ימשיך מהמצב שיישאר ומהיומן.

1. פורמליזציית צורת־הנורמל לדוגמה נגדית מינימלית ב־Lean (דרך
   הכללת `gt_of_merge_into_cycle`), ותקיפת ענף `ell_i=1` לבסוף
   תמיד. ראו `reports/synthesis_2026-12-30.md` סעיף 1.
2. חלון־`T` אחיד על טווח `K` להכללת DFS של `K=q` ל־93.
3. ~~מילון סימונים ב־STATUS~~ — בוצע במפגש 20:00 של 30.12
   (סימונים קנוניים ב־STATUS.md; מילון מלא
   ב־reports/track-c/trackC_notation_2026-12-30_2000.md).
   באותו מפגש בוקרו פריטים 1–2 עצמאית: K=2q נשלל בביקורת,
   K=q לא מוצה (לתקן glo/Tv לפני טענת־מיצוי); ענף ell_i=1
   לא נסגר. ראו דוחות הביקורת עם סיומת _2000.

## עדכון מפגש נוסף ערב 30.12 (במקביל ל־20:00)
פריט 1 בוצע חלקית: צורת־הנורמל פורמלה ב־Lean בצורת־שרשרת
(MinimalCounterexample.lean); ענף ell=1 לא נסגר, מילת־k
מחזורית נשללה, דרוש תיקון לגרסת מינימומים מקומיים.
פריט 2: K=2q נשלל ב־93, K=q חסום (חלון חלש + חריץ־ספירה);
הבא: DFS דו־מינימומי אחרי תיקוני glo/Tv.
פריט 3 בוצע במפגש 20:00. לא לחזור על אלה כפי שהם.

## פתוח — ביקורת מאוחדת 30.12 ערב (RESEARCH_SYSTEM.md)

הערה 30.12 לילה (~23:51): מפגש נוסף התחיל עכשיו על פריטים 1–5
(A: פריט 3; B: פריטים 1–2; C: פריט 4 או 5). מפגש 08:00 מחר
לא יחזור עליהם כפי שהם אלא ימשיך מהיומן ומהתור המעודכן.

1. תיקון ניסוח ציטוט SdW (הנחה אחידה ∀m≤91 חזקה מהמקור;
   הנוסחה עצמה תקפה ב־92/93/94 לפי SdW 2010 Thm 3(d) —
   אימות חסם ב־m=93 מול המקור בוצע, לא לחזור).
2. הוכחת שקילות m_loc = m של Hercher/SdW ב־Lean (ניסוח
   בדוח track-a unified audit); בדיקת מסמכי Zenodo
   (m≤93/94/95) לפני כל טענת חידוש.
3. סגירת K=q ב־93: תיקוני glo/Tv, מיצוי t=1, תעודת Lean.
4. חיבור PaperInputs93 להרכבה; צמצום hTwin92.
5. ענף ell=1: חסם גובה ξ_W. אי־המשכיות מצבים: תעודת
   קידומת־סופית ל־S* נשללה לכל אופק — לא לחזור; רק
   קריטריון נקודה־שנייה+דבק, או פורמליזציית תעודת סוג II.
6. תיעוד/חישוב: READMEs ו־REPRODUCIBILITY מיושנים, סימון
   דוחות עדכני/היסטורי/מוחלף, checkpoint אטומי+checksum.

## פתוח — בקרת אזהרות Lean (30.12 לילה)

1. מעבר הדרגתי ל־`module` ב־21 קבצי CollatzLean עם רעש
   module-import (בסיס: reports/warnings_baseline.json) —
   קובץ־קובץ עם בנייה מלאה, לא השתקה.
2. הוספת צעד האזהרות ל־ci.yml ב־GitHub ידנית (שורות מדויקות
   בדוח המפגש); עד אז CI שם אינו אוכף אזהרות.
3. שקילת lint driver / הרצת לינטרים על תת־קבוצה (missingDocs
   ב־Basic נמצא בבדיקת מודול בודד) בלי בנייה מלאה של 20+ דקות.


## עדכון מפגש לילה 30.12 (בוצע / נותר)
בוצע: פריט 3 (K=q ב־93 נסגר חישובית־מותנה, בלי תעודת Lean);
פריט 2 חלקית (שקילות m_loc ב־Lean ברמת־מיקומים, Zenodo/Wang
נבדק — חידוש חסום; נותר גישור K+L פורמלי ומעקב טענות מאוחרות);
פריט 1 (תיעוד SdW תוקן; נותרו הנחות בצורת־תחומים ב־Lean);
פריט 4 חלקית (hKq92 כמשפט, הרכבה חדשה; נותר hTwin92 בלבד —
זהות־S ב־Lean + חסם שארית). פריט 5 לא נלקח: ell=1 נותר
(פיצול קידומות לפי גובה ξ_W, נקודה־שנייה+דבק). הבא לפי
עדיפות: hTwin92; תעודת/שחזור עצמאי מלא של מיצוי 93;
m_loc=94 (K∈? צמצום פארי חדש) רק עם ביקורת קלטים; ell=1.
