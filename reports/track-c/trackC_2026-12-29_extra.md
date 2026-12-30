# מסלול ג — אימות פורמלי, 29 בדצמבר 2026 (מפגש נוסף)

**`cycle_bound` הוכח ב־Lean, בלי `sorry`, בצורתו המדויקת מהמפרט.**
אין כאן הוכחה של השערת קולץ, וגם לא של היעדר מחזורים: החסם רק קושר
את האיבר המינימלי במחזור לאורכו, והמסקנה `m ≥ 43` נשארת מותנית
בהנחת הספרות (בדיקה מתחת ל־2^71), שמופיעה כהיפותזה מפורשת.
`proof_notes.md` לא נערך.

## מה הוכח

בקובץ `collatz-lean/CollatzLean/CycleBound.lean` (364 שורות):

1. **`cycle_prod_equation`** (למה חדשה): משוואת המכפלה על תקופה אחת,
   `2 ^ (∑ i ∈ range m, a i) * (∏ i ∈ range m, x i) = ∏ i ∈ range m, (3 * x i + 1)`.
   ההזזה המחזורית `∏ i<m, x (i+1) = ∏ i<m, x i` נובעת מ־
   `prod_range_succ` מול `prod_range_succ'` ומ־`x m = x 0`;
   `∏ 2 ^ (a i) = 2 ^ ∑ a i` דרך `Finset.prod_pow_eq_pow_sum`.
2. **`cycle_bound`** — ההצהרה לא שונתה ולא הוחלשה, מילה במילה כפי
   שהייתה (סדרות מחזוריות `x a : Nat → Nat`, מסקנה
   `∃ i < m, 9 * x i ≤ 4 * m * 3 ^ m`, בלי אי־זוגיות ובלי `1 ≤ a i`).
   ה־`sorry` היחיד הוחלף בהוכחה מלאה לפי
   `reports/track-c/trackC_cycle_bound_formalization.md` §1:
   - מינימייזר `X = x i₀` דרך `Finset.exists_min_image` על `range m`.
   - מקרה `3 * X ≤ m`: החסם גס (`9X ≤ 3m ≤ 4m·3^m`).
   - מקרה `m < 3 * X`: מ־`Finset.prod_lt_prod₀` מתקבל
     `3 ^ m * P < ∏ (3 * x i + 1)` (כאן `P = ∏ x i`), ועם משוואת
     המכפלה וביטול `P > 0` יוצא `3 ^ m + 1 ≤ 2 ^ A`.
   - **קיצור ביחס למפרט §5 שלב 4**: במקום מכפלת מנות ב־ℚ, אי־השוויון
     העליון נעשה כולו ב־ℕ בצורה מוכפלת ב־`X ^ m`: לכל `i`,
     `X * (3 * x i + 1) ≤ x i * (3 * X + 1)` כי `X ≤ x i`, ולכן
     (`Finset.prod_le_prod₀`) מתקבל אחרי ביטול `P`:
     `X ^ m * (3 ^ m + 1) ≤ (3 * X + 1) ^ m`.
     זו בדיוק הצורה השלמה של `1 + 3^(−m) ≤ (1 + u)^m`.
   - מעבר ל־ℚ עם `u = 1 / (3 * X)`: מתקבל
     `3 ^ m + 1 ≤ 3 ^ m * (1 + u) ^ m`. ברנולי
     (`one_add_mul_le_pow`, עם `−2 ≤ −u`) נותן `1 − m·u ≤ (1 − u)^m`,
     ו־`1 − m·u ≥ 0` מהמקרה, ולכן
     `(1 − m·u) * (1 + u)^m ≤ (1 − u^2)^m ≤ 1` (האחרון: `pow_le_one₀`).
     שילוב נותן `1 ≤ m·u·(3^m + 1)`, כלומר `3 * X ≤ m * (3 ^ m + 1)`
     ב־ℚ, חזרה ל־ℕ ב־cast, וסגירה `9X ≤ 3m(3^m+1) ≤ 4m·3^m`
     כי `3 ≤ 3 ^ m`. בלי `exp`/`log`, כמתוכנן.
3. **`cycle_length_ge_43`** — לא שונה, אבל כעת הוא מוכח במלואו
   (הוא תלוי ב־`cycle_bound`), מודולו ההיפותזה המפורשת
   `∀ i < m, 2 ^ 71 ≤ x i`. Lean לא מוכיח את ההיפותזה הזו; שם נכנסת
   בדיקת הספרות.

## ייבוא

שבעה מודולים ספציפיים בלבד, לא `import Mathlib`: ארבעת המאומתים
מהבוקר (`Mathlib.Data.Finset.Max`,
`Mathlib.Algebra.BigOperators.Group.Finset.Basic`,
`Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset`,
`Mathlib.Algebra.Order.Ring.Pow`) ועוד שלושה לטקטיקות
(`Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp`,
`Mathlib.Tactic.Ring` — בלי האחרון `ring` אינה מוכרת).

## אימות (פקודות ותוצאות)

כל הפקודות עם `export PATH="$HOME/.elan/bin:$PATH"` מתוך
`~/workspace/collatz/collatz-lean` (Lean 4.37.1):

1. ההוכחה נכתבה תחילה בקובץ שריטה `/tmp/cycle_bound_scratch.lean`
   וקומפלה עם `lake env lean`: ניסיון ראשון נכשל (95 שניות זמן־קיר,
   בעיקר המתנה/טעינה) על `ring` לא מוכרת וחתימת
   `Nat.lt_of_mul_lt_mul_right`; שני על שמות
   `div_le_one`→`div_le_one₀` ו־`le_of_mul_le_mul_left` במקום
   `(mul_le_mul_left _).mp`, ועל `ring` מיותר אחרי `field_simp`
   שסגר את המטרה. אחרי התיקונים: **עבר** ב־9.1 שניות,
   `'Scratch.cycle_bound' depends on axioms: [propext, Classical.choice, Quot.sound]`.
2. ההוכחה הועברה ל־`CycleBound.lean` (כותרת ו־docstrings עודכנו;
   הצהרת `cycle_bound` זהה), ו־`time lake build` — **עבר**,
   11.7 שניות (`CollatzLean.CycleBound` נבנה ב־6.3 שניות).
   האזהרות היחידות: הצעת מעבר ל־module system של Mathlib לכל ייבוא;
   אין אזהרת `sorry`.
3. `grep -n sorry CycleBound.lean` — מופעים רק בהערות ("No `sorry`").
4. ביקורת אקסיומות (`#print axioms` בסוף הקובץ, פלט ה־build):
   - `cycle_prod_equation`, `cycle_bound`, `cycle_length_ge_43`
     ולמות הרצף: `[propext, Classical.choice, Quot.sound]` בלבד.
     **אין `sorryAx` בשום מקום בקובץ.**
   - `threshold_42_43`: כעת `[propext]` (בבוקר, בלי ייבוא Mathlib,
     לא היה תלוי בשום אקסיומה; עדיין סטנדרטי).

## מה נכשל / לא הוכח

- שום חלק מהמשימה לא נשאר פתוח: ההוכחה המלאה נסגרה, לא רק למת
  המכפלה. הכשלים היו רק שמות/חתימות בניסיונות הראשונים (למעלה).
- לא הוכח: קיום מחזור/היעדרו, החיבור למפת קולץ המואצת (קיום
  `a i = v2 (3 * x i + 1)`, אי־זוגיות), וההנחה `2 ^ 71 ≤ x i`.
  אלה מחוץ למפרט של החסם, כמתועד ב־
  `reports/track-c/trackC_cycle_bound_formalization.md` §3 ו־§5.

## צעד הבא מוצע

למת החיבור למפה: לכל `x` אי־זוגי חיובי קיים `a ≥ 1` ו־`y` אי־זוגי
עם `2 ^ a * y = 3 * x + 1` (דרך `Nat.factorization` או אינדוקציה על
חלוקה ב־2), ומשם שמחזור לא־טריוויאלי של המפה המואצת מקיים את הנחות
`cycle_bound` עם `x i ≠ 1`. במקביל, למה 1 מהיומן (צמצום לדוגמה
נגדית מינימלית `≡ 3 (mod 4)`) נשארת המועמדת הקצרה הבאה, על בסיס
למות הרצף שכבר הוכחו.
