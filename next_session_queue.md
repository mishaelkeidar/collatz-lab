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
