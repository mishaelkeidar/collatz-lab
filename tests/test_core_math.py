from __future__ import annotations

import unittest

from core.mathematics.collatz import check_range, collatz_sequence, steps_to_one
from core.mathematics.cycle_check import compositions, find_cycles, v2
from src.collatz import collatz_sequence as legacy_collatz_sequence
from src.cycle_check import (
    compositions as legacy_compositions,
    find_cycles as legacy_find_cycles,
    v2 as legacy_v2,
)


class CollatzSequenceTests(unittest.TestCase):
    def test_known_sequences(self) -> None:
        self.assertEqual(collatz_sequence(1), [1])
        self.assertEqual(collatz_sequence(2), [2, 1])
        self.assertEqual(collatz_sequence(3), [3, 10, 5, 16, 8, 4, 2, 1])
        self.assertEqual((len(collatz_sequence(27)) - 1, max(collatz_sequence(27))),
                         (111, 9232))
        self.assertEqual(len(collatz_sequence(97)) - 1, 118)

    def test_legacy_import_delegates_to_canonical_implementation(self) -> None:
        self.assertIs(legacy_collatz_sequence, collatz_sequence)

    def test_sequence_rejects_non_positive_inputs(self) -> None:
        for value in (0, -1, -27):
            with self.subTest(value=value), self.assertRaises(ValueError):
                collatz_sequence(value)

    def test_steps_to_one_and_cache(self) -> None:
        cache = {1: 0}
        self.assertEqual(steps_to_one(27, cache), 111)
        self.assertEqual(steps_to_one(97, cache), 118)
        self.assertEqual(steps_to_one(27, cache), 111)
        self.assertEqual(cache[1], 0)

    def test_steps_to_one_rejects_non_positive_inputs(self) -> None:
        for value in (0, -1):
            with self.subTest(value=value), self.assertRaises(ValueError):
                steps_to_one(value, {1: 0})

    def test_range_record_holder(self) -> None:
        self.assertEqual(check_range(1000), (871, 178))

    def test_range_rejects_non_positive_limits(self) -> None:
        for value in (0, -1):
            with self.subTest(value=value), self.assertRaises(ValueError):
                check_range(value)


class CycleCheckTests(unittest.TestCase):
    def test_legacy_imports_delegate_to_canonical_implementation(self) -> None:
        self.assertIs(legacy_compositions, compositions)
        self.assertIs(legacy_find_cycles, find_cycles)
        self.assertIs(legacy_v2, v2)

    def test_compositions_are_positive_and_sum_to_total(self) -> None:
        actual = list(compositions(5, 2))
        self.assertEqual(actual, [(1, 4), (2, 3), (3, 2), (4, 1)])
        self.assertTrue(all(sum(item) == 5 and min(item) > 0 for item in actual))

    def test_v2(self) -> None:
        self.assertEqual([v2(n) for n in (1, 2, 4, 8, 12, 40)], [0, 1, 2, 3, 2, 3])

    def test_v2_rejects_non_positive_inputs(self) -> None:
        for value in (0, -1):
            with self.subTest(value=value), self.assertRaises(ValueError):
                v2(value)

    def test_trivial_one_cycle(self) -> None:
        tested, cycles = find_cycles(1)
        self.assertEqual(tested, 1)
        self.assertEqual(cycles, [((2,), (1,))])

    def test_two_odd_terms_have_no_admissible_exponent_compositions(self) -> None:
        self.assertEqual(find_cycles(2), (0, []))

    def test_find_cycles_rejects_non_positive_periods(self) -> None:
        for value in (0, -1):
            with self.subTest(value=value), self.assertRaises(ValueError):
                find_cycles(value)


if __name__ == "__main__":
    unittest.main()
