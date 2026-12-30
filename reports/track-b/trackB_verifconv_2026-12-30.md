# מסלול B — המרת האימות סטנדרטי→מואץ פורמלה (30 בדצמבר 2026, בוקר)

## מה נבדק

- `PredVerification.lean`: `CitedVerification X0 := ∀ y, y % 2 = 1 → 0 < y → y ≤ X0 → ∃ t, accel^[t] y = 1` — זו בדיוק הצורה שהשרשרת צורכת ב־`X0 = 2^71`.
- `Connection.lean`: `accel`/`accelExp` מוגדרים בבחירה קלאסית, עם `accel_spec`: ל־`x` אי־זוגי חיובי, `1 ≤ accelExp x`, `accel x` אי־זוגי חיובי, ו־`2^(accelExp x) * accel x = 3x + 1`.
- לא הייתה קיימת מפת קולץ סטנדרטית בפרויקט; הוגדרה בקובץ החדש.
- גבול אדוורסרי: הצורה המואצת מרשה `y ≤ 2^71`, הסטנדרטית דורשת `n < 2^71`. אין פער: `2^71` עצמו זוגי, ולכן `y` אי־זוגי עם `y ≤ 2^71` מקיים בהכרח `y < 2^71`.

## מה הוכח פורמלית

קובץ חדש `collatz-lean/CollatzLean/VerificationConversion.lean` (246 שורות), רשום ב־`CollatzLean.lean`, מייבא רק `CollatzLean.PredVerification`:

- `collatz` — המפה הסטנדרטית: חצייה לזוגי, `3n+1` לאי־זוגי. בדיקות שפיות (`collatz_sanity`): `collatz 3 = 10`, `collatz^[2] 3 = 5`, `collatz 1 = 4`, `collatz^[3] 1 = 1`, `accel 3 = 5`.
- `StandardVerification N := ∀ n, 0 < n → n < N → ∃ t, collatz^[t] n = 1` — האימות המצוטט כהנחה מפורשת בדיוק בצורת הספרות (`standardVerification_iff` מאשר שאין היחלשות).
- `collatz_iterate_pow_two_mul`: `collatz^[k] (2^k * z) = z` לכל `z`.
- `collatz_iterate_accel`: צעד מואץ אחד = `accelExp y + 1` צעדים סטנדרטיים (`y ↦ 3y+1 = 2^a · accel y`, ואז `a` חציות).
- `accel_reaches_one_of_collatz` (ליבת ההמרה): אם המסלול הסטנדרטי של `y` אי־זוגי חיובי מגיע ל־1 ב־`t` צעדים, המסלול המואץ מגיע ל־1. אינדוקציה חזקה על `t`: קילוף צעד מואץ אחד בכל פעם; המקרה `t < accelExp y + 1` עם `t ≥ 1` בלתי אפשרי (הגעה ל־1 באמצע החציות הראשונות הייתה נותנת `2^(a-u) · accel y = 1` עם `a-u ≥ 1`), ו־`t = 0` פירושו `y = 1`.
- `citedVerification_of_standardVerification`: ל־`X0` זוגי, `StandardVerification X0 → CitedVerification X0`. הזוגיות היא בדיוק מה שסוגר את גבול `<` מול `≤`, ואי־אפשר להשמיטה בכלליות (ל־`X0` אי־זוגי הנקודה `y = X0` בתוך הטענה המואצת ומחוץ לסטנדרטית).
- `two_pow_71_even`, `odd_lt_two_pow_71_of_le` — סגירת הגבול במפורש.
- **משפט מרכזי `citedVerification_two_pow_71_of_standard`**: `StandardVerification (2^71) → CitedVerification (2^71)`, בלי שום הנחה נוספת.

## אימות

- `lake build` מלא עבר (4695 jobs), כולל בניית הקובץ החדש מהשורש.
- אין `sorry`/`admit` בקובץ (גם לא בהערות).
- `#print axioms` לכל המשפטים: אקסיומות סטנדרטיות בלבד (`propext`, `Classical.choice`, `Quot.sound`); המשפט המרכזי תלוי בדיוק בשלושתן, בלי `sorryAx`.

## מה נשאר / לא הוכח

- האימות עצמו לא הוכח ולא נטען שהוכח: `StandardVerification (2^71)` נשאר קלט חיצוני מצוטט — אבל מעכשיו הוא מנוסח בדיוק בצורת הספרות (מפה סטנדרטית, `n < 2^71`), וההמרה לצורה המואצת אינה עוד הנחת גשר ארוזה אלא משפט.
- לכן שלושת הקלטים המצוטטים של `m_loc ≥ 92` מתחדדים ל: (1) `StandardVerification (2^71)`; (2) פתיחת סימונס–דה־וגר; (3) נוסחת החסם העליון שלהם. מסלולים בורחים לא נגעו; אין הוכחה להשערה.
- הרכבה מפורשת עם `assembly_m_loc_ge_92_of_verification_and_chains` לא נכתבה בקובץ (היא הזנה ישירה של המשפט המרכזי כטיעון `hV`); אפשר להוסיפה בקובץ סינתזה אם רוצים את השרשרת כולה במשפט אחד מהצורה הסטנדרטית.

## צעד הבא

או הרכבת־הסינתזה שלעיל (זולה), או מקרה `K = q` ב־`m_loc = 92`, כפי שנרשם ביומן.
