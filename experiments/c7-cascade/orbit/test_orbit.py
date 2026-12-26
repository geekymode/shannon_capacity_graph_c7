"""Cross-check the compiled public expressions against the original role rules."""
from pathlib import Path
import sys, unittest
from collections import Counter
from functools import cache

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_orbit as v
from verify_orbit import old, profiles as p, baseline as h, PAIRS, rules
import geometry


def join(x, y):
    # Ignore all four projections. A term has an optional call and a degree.
    out = Counter()
    for (src, d), m in x.items():
        for (none, e), n in y.items():
            assert none is None
            out[src, d + e] += m * n
    return out


def forget(poly):
    out = Counter()
    for (src, d, _), n in poly.items():
        out[src, d] += n
    return out


class TestProfiles(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = v.setup()
        cls.doc, cls.tables, _, _, _, cls.seed, cls.plan = cls.data
        cls.mass = old.physical(cls.doc)
        cls.old_project = geometry.prepare(cls.doc, cls.mass)

    def test_order_four(self):
        for x in range(7**5):
            y = x
            for _ in range(4):
                y = p.align(y)
            self.assertEqual(x, y)

    def test_seed(self):
        for k in range(1, 12):
            poly = self.data[-2](k)
            self.assertEqual(forget(poly), {(None, k): 367**k})
            self.assertEqual(
                sum(n for (_, _, x), n in poly.items() if x[0] == -1),
                (367**k - 277**k) // 2,
            )

    def test_direct(self):
        for k, row in enumerate(self.tables, 1):
            for hkey, trees in row:
                if hkey not in ("base", "small"):
                    continue
                original = v.SHORT if hkey == "small" else self.doc["rows"][k - 1]
                for (w, poly), (u, w0) in zip(
                    self.data[-1](k, hkey, None), original, strict=True
                ):
                    self.assertEqual(w, w0)
                    counts = Counter()
                    for (src, d, x), n in poly.items():
                        self.assertIsNone(src)
                        counts[d, x[0] != -1, x[0] != 1] += n
                    self.assertEqual(counts, self.mass[u])

    def test_projected(self):
        @cache
        def bags(t):
            if type(t) == str:
                return {
                    a: Counter(
                        {
                            (None, 1): sum(
                                len(self.doc["public"][i])
                                for i in geometry.atom_ids(t, a, set(), True)
                            )
                        }
                    )
                    for a in "BHVTIGXLJRKYZWNAD"
                } | {"*": Counter({(None, 0): 1})}
            left, rule = expand(t)
            right = bags(t[1])
            return {
                a: sum((join(left[b], right[c]) for b, c in terms), Counter())
                for a, terms in rule.items()
            } | {"*": Counter({(None, 0): 1})}

        def expand(t):
            left = bags(t[0]).copy()
            for pair, j in zip(PAIRS, t[2:], strict=True):
                if j >= 0:
                    for bit, a in enumerate(pair):
                        left[a] = Counter({((p.size(t[0]), j, bit), 0): 1})
            return left, dict(
                rules(tuple(j >= 0 for j in t[2:])), **{a: old.std[a] for a in "NAD"}
            )

        for k, row in enumerate(self.tables, 1):
            for key, ts in row:
                if key not in ("0", "1", "p"):
                    continue
                t = ts[0]
                old_parts = self.__class__.old_project(
                    geometry.compact_tree(t), key == "p"
                )
                original = expand(t)[0] if key == "p" else bags(t)
                expected = []
                for (_, y, z), parts in zip(
                    self.doc["inner"][0], old_parts, strict=True
                ):
                    for a, last, n in parts:
                        expected.append(
                            (last + (z + y if key == "1" else y + z), original[a], n)
                        )
                for (w, poly), (w0, bag, n) in zip(
                    self.data[-1](k, key, t), expected, strict=True
                ):
                    self.assertEqual(w, w0)
                    self.assertEqual(forget(poly), bag)
                    self.assertEqual(
                        sum(
                            c
                            for (src, d, x), c in poly.items()
                            if src is None and x[0] == -1
                        ),
                        n,
                    )

    def test_later_alignment(self):
        # Public node 6 contains five words that separate from N after alignment.
        e = set(self.doc["seed"]["N"])
        words = self.doc["public"][6]
        self.assertEqual(sum(old.hood(p.align(w)).isdisjoint(e) for w in words), 5)
        self.assertEqual(sum(old.hood(w).isdisjoint(e) for w in words), 6)


if __name__ == "__main__":
    unittest.main()
