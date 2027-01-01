#!/usr/bin/env python3
"""
Exhaustive finite check of Collatz cycles with m odd terms.

For the accelerated map x -> (3x+1)/2^a, a = v2(3x+1), a cycle
with exponents a_1,...,a_m and sum A satisfies

    2^A = prod(3 + 1/x_i).

For m > 1 every odd term is at least 3, giving
3^m < 2^A <= (10/3)^m. These inequalities restrict A to a finite
range, allowing all positive compositions a_1+...+a_m=A to be checked.

Composing the map m times gives
    x_1 = C / (2^A - 3^m),
where
    C = sum_{j=0}^{m-1} 3^(m-1-j) * 2^(a_1+...+a_j).

This module preserves the original finite enumeration and validation
logic; it does not establish a general theorem about Collatz cycles.
"""

import math
from itertools import combinations


def compositions(total: int, parts: int):
    """Yield positive-integer tuples of length parts summing to total."""
    for cuts in combinations(range(1, total), parts - 1):
        prev, result = 0, []
        for cut in cuts + (total,):
            result.append(cut - prev)
            prev = cut
        yield tuple(result)


def v2(n: int) -> int:
    """Return the exponent of 2 dividing positive integer n."""
    if n <= 0:
        raise ValueError("v2 is defined here only for positive integers")
    return (n & -n).bit_length() - 1


def find_cycles(m: int):
    """Return (number of compositions tested, list of cycles found)."""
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


def main() -> None:
    for m in range(1, 13):
        tested, found = find_cycles(m)
        print(f"m={m}: tested {tested} compositions, found {found}")


if __name__ == "__main__":
    main()
