"""Check the new products against the original cardinality equations."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys, unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_cascade as v
from graph import size, atom_ids
from verify import PAIRS, rules, old

# Each polynomial records degree in the seed weight and every call variable.
def product(a, b):
    out = Counter()
    for (d, x), m in a.items():
        for (e, y), n in b.items():
            out[d + e, tuple(sorted(x + y))] += m * n
    return out


class TestCascade(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = v.setup()

    def test_widths(self):
        width = self.data[4]
        child = ("a", "b", 0, 1, -1)
        self.assertEqual(width((child, child, 0, 0, -1)), 4)
        with self.assertRaises(AssertionError):
            width((child, child, 0, 0, -1), "spine")
        with self.assertRaises(AssertionError):
            width(("a", child, 0, 0, 0), "spine")
        with self.assertRaises(AssertionError):
            width(("a", "b", 999, 0, 0))
        with self.assertRaises(AssertionError):
            width(("a", "b"), "plain")

    def test_all_expansions(self):
        doc, tables, _, _, _, compiler = self.data

        @cache
        def poly(i):
            op, args = compiler.nodes[i]
            if op == "constant":
                out = Counter()
                for d, x, n in args:
                    out[d, ()] += n
                return out
            if op == "call":
                return Counter({(0, (args,)): 1})
            self.assertTrue(all(j < i for j in args))
            if op == "sum":
                return sum((poly(j) for j in args), Counter())
            self.assertEqual(op, "product")
            return product(poly(args[0]), poly(args[1]))

        @cache
        def bags(t):
            if type(t) == str:
                out = {
                    a: Counter(
                        {
                            (1, ()): sum(
                                len(doc["public"][i])
                                for i in atom_ids(t, a, set(), True)
                            )
                        }
                    )
                    for a in "BHVTIGXLJRKYZWNAD"
                }
            else:
                left, spec = expand(t)
                right = bags(t[1])
                out = {
                    a: sum((product(left[b], right[c]) for b, c in terms), Counter())
                    for a, terms in spec.items()
                }
            out["*"] = Counter({(0, ()): 1})
            return out

        def expand(t):
            left = bags(t[0]).copy()
            for pair, j in zip(PAIRS, t[2:]):
                if j >= 0:
                    for bit, a in enumerate(pair):
                        left[a] = Counter({(0, ((size(t[0]), j, bit),)): 1})
            spec = dict(rules(tuple(j >= 0 for j in t[2:])))
            if len(t) == 5:
                spec.update({a: old.std[a] for a in "NAD"})
            return left, spec

        largest = 0
        for k, row in enumerate(tables, 1):
            for h, ts in row:
                if h in ("base", "small"):
                    continue
                t = ts[0]
                expected = []
                for x, y, z in doc["inner"][0]:
                    suffix = z + y if h == "1" else y + z
                    if h == "p":
                        left, spec = expand(t)
                        expected.extend((a + suffix, left[u]) for u, a in spec[x])
                    else:
                        expected.append(("*" + suffix, bags(t)[x]))
                for (w, i), (w0, bag) in zip(
                    compiler.plan(k, h, t), expected, strict=True
                ):
                    self.assertEqual(w, w0)
                    self.assertEqual(poly(i), bag)
                    largest = max(largest, max(len(x) for d, x in bag))
        self.assertGreaterEqual(largest, 2)
        print("Largest number of public calls in one term", largest)

    def test_orientation(self):
        for x in range(7**5):
            y = x
            for _ in range(4):
                y = v.align(y)
            self.assertEqual(x, y)

    def test_ordered_product(self):
        # Repeated use of the same variable must retain the square.
        x = (1, 2, 0)
        left = Counter({(0, (x,)): 2, (1, ()): 3})
        self.assertEqual(
            product(left, left), {(0, (x, x)): 4, (1, (x,)): 12, (2, ()): 9}
        )


if __name__ == "__main__":
    unittest.main()
