#!/usr/bin/env python3
"""
בודק אילו מחלקות שארית מודולו 2^k מובטחות לרדת מתחת לערך ההתחלה
(עבור n גדול מספיק באותה מחלקה), על ידי מעקב סמלי אחרי המסלול:

    ערך נוכחי = (3^a * n + b) / 2^d

אם 3^a < 2^d, אז עבור n גדול מספיק הערך קטן מ־n.
הזוגיות בכל צעד נקבעת על ידי השארית מודולו 2^k כל עוד d < k.
"""


def uncovered_residues(k: int) -> list[int]:
    """מחזיר שאריות מודולו 2^k שלא הוכחה להן ירידה בשיטה זו."""
    bad = []
    for r in range(1 << k):
        a = d = b = 0
        for _ in range(200):
            if d >= k:
                break
            is_odd = ((pow(3, a) * r + b) // (1 << d)) % 2
            if is_odd:
                b = 3 * b + (1 << d)
                a += 1
            else:
                d += 1
            if d > 0 and pow(3, a) < (1 << d):
                break
        if not (d > 0 and pow(3, a) < (1 << d)):
            bad.append(r)
    return bad


if __name__ == "__main__":
    for k in [2, 3, 4, 5, 6, 8, 10, 12, 16]:
        bad = uncovered_residues(k)
        print(f"mod 2^{k}: {len(bad)} שאריות לא מכוסות "
              f"({len(bad) / (1 << k):.2%})")
