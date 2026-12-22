"""Compare the bitset test with the original ordered pair predicates."""
from itertools import combinations, product
from random import Random
import unittest

from bitcheck import separated


class SeparationTests(unittest.TestCase):
    def test_directed_pairs(self):
        rng = Random(7)
        alphabet = "ADNXY*"
        for _ in range(2000):
            width = rng.randrange(2, 11)
            edges = [{a + b for a, b in product(alphabet, repeat=2)
                      if rng.randrange(5) == 0} for _ in range(width)]

            def words():
                return ["".join(rng.choices(alphabet, k=width))
                        for _ in range(rng.randrange(12))]

            def direct(pairs):
                return all(any(a + b in e for a, b, e in zip(x, y, edges, strict=True))
                           for x, y in pairs)

            left, right = words(), words()
            self.assertEqual(separated(left, right, edges), direct(product(left, right)))
            self.assertEqual(separated(left, left, edges, True),
                             direct(combinations(left, 2)))

    def test_across_integer_word_boundaries(self):
        rows = [format(i, "08b") for i in range(256)]
        edges = [{"01"} for _ in range(8)]
        self.assertTrue(separated(rows, rows, edges, True))
        self.assertFalse(separated(rows, rows, edges))
        self.assertFalse(separated(rows, rows[:1], edges))
        rows[-1] = rows[0]
        self.assertFalse(separated(rows, rows, edges, True))


if __name__ == "__main__":
    unittest.main()
