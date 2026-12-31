#!/usr/bin/env python3
"""
בדיקה ממצה של מחזורי קולץ עם m איברים אי־זוגיים, עבור m קטן.

במפה המואצת x -> (3x+1) / 2^a, כאשר a = v2(3x+1), מחזור
x_1,...,x_m עם חזקות a_1,...,a_m וסכום A מקיים:

    2^A = prod(3 + 1/x_i)

לכן 3^m < 2^A. אם m > 1 אז אף x_i אינו 1, כלומר x_i >= 3,
ולכן גם 2^A <= (10/3)^m. שני האי־שוויונים מגבילים את A
לטווח סופי קטן, ואפשר למנות את כל הרכבי a_1+...+a_m = A.

מהרכבת המפה m פעמים:
    x_1 = C / (2^A - 3^m),
    C = sum_{j=0}^{m-1} 3^(m-1-j) * 2^(a_1+...+a_j)   (סכום ריק = 0)

הסקריפט בודק לכל הרכב אם x_1 שלם אי־זוגי חיובי ואם המסלול
אכן חוזר לעצמו עם אותן חזקות a_i.
"""

import math
from itertools import combinations


def compositions(total: int, parts: int):
    """כל הווקטורים של שלמים חיוביים באורך parts שסכומם total."""
    for cuts in combinations(range(1, total), parts - 1):
        prev, result = 0, []
        for cut in cuts + (total,):
            result.append(cut - prev)
            prev = cut
        yield tuple(result)


def v2(n: int) -> int:
    if n <= 0:
        raise ValueError("v2 is defined here only for positive integers")
    return (n & -n).bit_length() - 1


def find_cycles(m: int):
    """מחזיר (מספר הרכבים שנבדקו, רשימת מחזורים שנמצאו)."""
    if m <= 0:
        raise ValueError("cycle period must be a positive integer")
    a_min = math.floor(m * math.log2(3)) + 1
    a_max = 2 if m == 1 else math.floor(m * math.log2(10 / 3))
    tested, found = 0, []
    for total in range(a_min, a_max + 1):
        denom = (1 << total) - 3 ** m
        if denom <= 0:
            continue
        for a in compositions(total, m):
            tested += 1
            c, prefix = 0, 0
            for j in range(m):
                c += (3 ** (m - 1 - j)) * (1 << prefix)
                prefix += a[j]
            if c % denom:
                continue
            x = c // denom
            if x <= 0 or x % 2 == 0:
                continue
            cycle, ok = [x], True
            for ai in a:
                if v2(3 * x + 1) != ai:
                    ok = False
                    break
                x = (3 * x + 1) // (1 << ai)
                cycle.append(x)
            if ok and cycle[-1] == cycle[0]:
                found.append((a, tuple(cycle[:-1])))
    return tested, found


if __name__ == "__main__":
    for m in range(1, 13):
        tested, found = find_cycles(m)
        print(f"m={m}: נבדקו {tested} הרכבים, נמצאו {found}")
