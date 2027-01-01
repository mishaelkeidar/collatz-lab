#!/usr/bin/env python3
"""Canonical Collatz sequence and stopping-time utilities.

The public legacy entry point remains src/collatz.py and delegates here.
"""

import argparse
import sys


def collatz_sequence(n: int) -> list[int]:
    """Return the complete trajectory from n to 1, including both endpoints."""
    if n <= 0:
        raise ValueError("המספר חייב להיות שלם חיובי")

    sequence = [n]
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
        sequence.append(n)
    return sequence


def steps_to_one(n: int, cache: dict[int, int]) -> int:
    """Return the stopping time, memoizing every visited value."""
    if n <= 0:
        raise ValueError("המספר חייב להיות שלם חיובי")
    if n == 1:
        return 0
    if n in cache:
        return cache[n]

    path = []
    current = n
    while current != 1 and current not in cache:
        path.append(current)
        current = current // 2 if current % 2 == 0 else 3 * current + 1

    steps = cache.get(current, 0)
    for value in reversed(path):
        steps += 1
        cache[value] = steps
    return cache[n]


def check_range(limit: int) -> tuple[int, int]:
    """Check starts 1..limit and return the longest-chain record (start, steps)."""
    if limit <= 0:
        raise ValueError("הגבול חייב להיות שלם חיובי")
    cache: dict[int, int] = {1: 0}
    longest_start, longest_steps = 1, 0

    for start in range(1, limit + 1):
        steps = steps_to_one(start, cache)
        if steps > longest_steps:
            longest_start, longest_steps = start, steps

    return longest_start, longest_steps


def main() -> int:
    parser = argparse.ArgumentParser(description="בדיקת השערת קולץ")
    parser.add_argument("number", nargs="?", type=int,
                        help="מספר יחיד לבדיקה, למשל 27")
    parser.add_argument("--range", type=int, metavar="N",
                        help="לבדוק את כל המספרים מ־1 עד N")
    args = parser.parse_args()

    if args.range:
        longest_start, longest_steps = check_range(args.range)
        print(f"כל המספרים מ־1 עד {args.range:,} הגיעו ל־1 ✓")
        print(f"השרשרת הארוכה ביותר: מתחילה ב־{longest_start:,}, "
              f"עם {longest_steps} צעדים")
        return 0

    if args.number is None:
        parser.print_help()
        return 1

    sequence = collatz_sequence(args.number)
    print(" → ".join(f"{value:,}" for value in sequence))
    print(f"צעדים עד 1: {len(sequence) - 1}")
    print(f"הערך הגבוה ביותר במסלול: {max(sequence):,}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
