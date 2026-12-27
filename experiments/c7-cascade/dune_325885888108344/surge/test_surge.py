"""Check the new products against the original cardinality equations."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys, unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_surge as v
from custom_graph import size, atom_ids
from verify import PAIRS, rules, old

# Each polynomial records degree in the seed weight and every call variable.
def product(a, b):
    out = Counter()
    for (d, x), m in a.items():
        for (e, y), n in b.items():
            out[d + e, tuple(sorted(x + y))] += m * n
    return out


class TestSurge(unittest.TestCase):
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
        # Send the entire common suffix through each branch in turn,
        # checking every resulting formal monomial, including the call type.
        for flag in (0, 1):
            self.expansions(flag)

    def expansions(self, flag):
        doc, tables, _, _, _, compiler = self.data

        @cache
        def poly(i):
            op, args = compiler.nodes[i]
            if op == "constant":
                out = Counter()
                for d, x, n in args:
                    out[d, ()] += n
                return out
            if op in ("call", "unturned"):
                return Counter({(0, ((op, *args),)): 1})
            if op == "filter":
                return poly(args[0]) if args[1] == flag else Counter()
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
                op = "call"
                if isinstance(j, tuple):
                    if len(j) == 1 or flag:
                        op = "unturned"
                        j = j[-1]
                    else:
                        j = j[0]
                if j >= 0:
                    for bit, a in enumerate(pair):
                        left[a] = Counter({(0, ((op, size(t[0]), j, bit),)): 1})
            spec = dict(rules(tuple(isinstance(j, tuple) or j >= 0 for j in t[2:])))
            if len(t) == 5:
                spec.update({a: old.std[a] for a in "NAD"})
            return left, spec

        largest = 0
        for k, row in enumerate(tables, 1):
            for tag, ts in row:
                h, _ = v.decode(tag)
                if h in ("base", "small"):
                    continue
                t = ts[0]
                expected = []
                for x, y, z in doc["inner"][0]:
                    suffix = z + y if h == "1" else y + z
                    if h == "d":
                        expected.append(("**" + z, product(bags("a")[x], bags(t)[y])))
                    elif h == "p":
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
        # Cross-check the grouping against the original symbolic expansion.
        # Every call variable reserves its entire public width.
        available = set()
        for k, row in enumerate(tables, 1):
            for tag, ts in row:
                t = None if v.decode(tag)[0] in ("base", "small") else ts[0]
                for _, i in compiler.plan(k, tag, t):
                    collected = Counter()
                    for n, j in compiler.parts(i).items():
                        terms = poly(j)
                        for d, variables in terms:
                            self.assertEqual(n, d + sum(q[1] for q in variables))
                        self.assertTrue(0 <= n <= k)
                        if terms:
                            available.add(k - n)
                        collected.update(terms)
                    self.assertEqual(collected, poly(i))
        self.assertIn(0, available)
        self.assertIn(1, available)
        print("Numbers of free public blocks", sorted(available))
        self.assertGreaterEqual(largest, 2)
        print("Largest number of public calls in one term", largest)

    def test_unturned_sign(self):
        doc, _, _, _, _, compiler = self.data
        alt_even = set(doc["public"][5])
        alt_odd = set(doc["public"][0] + doc["public"][2])
        for x in range(7**5):
            if x in v.EXITS:
                continue
            inv = v.align(v.align(v.align(x)))
            e = bool(old.hood(x) & alt_even)
            o = bool(old.hood(x) & alt_odd)
            self.assertEqual(compiler.sign(inv), int(e) - int(o))
            self.assertEqual(compiler.sign(inv) == -1, not e)

    def test_trade_and_schedule(self):
        doc, tables, _, _, _, compiler = self.data
        leaves = compiler.leaves[len(doc["public"]) :]
        self.assertGreater(len(leaves), 0)
        for u in leaves:
            self.assertTrue(all(old.hood(x) & set(u) == {x} for x in u))
        switches = 0
        for k, row in enumerate(tables, 1):
            for tag, ts in row:
                h, _ = v.decode(tag)
                if (
                    h not in ("0", "1", "d")
                    or len(ts[0]) != 5
                    or type(ts[0][3]) != tuple
                ):
                    continue
                seen = set()

                def scan(i):
                    if i in seen:
                        return
                    seen.add(i)
                    op, args = compiler.nodes[i]
                    if op in ("sum", "product"):
                        for j in args:
                            scan(j)

                for _, i in compiler.plan(k, h, ts[0]):
                    scan(i)
                filters = [
                    compiler.nodes[i][1]
                    for i in seen
                    if compiler.nodes[i][0] == "filter"
                ]
                # Some middle-column trees reuse a shape with an unused
                # switch. Check actual rI and sI terms in this column.
                spec = rules(tuple(type(i) == tuple or i >= 0 for i in ts[0][2:]))
                col = int(h == "d")
                roles = {
                    a for w in doc["inner"][0] for a, b in spec[w[col]] if a in "rs"
                }
                if not roles:
                    self.assertEqual(filters, [])
                    continue
                switches += 1
                self.assertEqual(len(filters), 2)
                self.assertEqual({a for _, a in filters}, {0, 1})
                self.assertEqual(filters[0][0], filters[1][0])
        self.assertGreater(switches, 0)

    def test_column_obligations(self):
        from two_columns import first
        from decimal_surge import cells as boxes
        from itertools import combinations

        doc, tables, _, _, _, compiler = self.data
        self.assertTrue(any(v.decode(h)[0] == "d" for row in tables for h, ts in row))
        cells = [boxes.box(doc["public"][index]) for index in first]
        words = doc["inner"][0]
        for i, j in combinations(range(len(words)), 2):
            if words[i][2] + words[j][2] in old.full:
                continue
            if words[i][0] + words[j][0] in old.full:
                self.assertTrue(cells[i].isdisjoint(cells[j]))
            else:
                self.assertIn(words[i][1] + words[j][1], old.full)

    def test_replacements(self):
        doc, tables, _, _, _, compiler = self.data
        from decimal_surge import cells

        data = set().union(*(set(n) for n in doc["public"] if type(n[0]) == int))
        counts = Counter(z for x in data for z in cells.cells(x))
        self.assertEqual(
            compiler.iso,
            {x for x in data if all(counts[z] == 1 for z in cells.cells(x))},
        )
        for k, row in enumerate(tables, 1):
            for tag, ts in row:
                h, j = v.decode(tag)
                if j is None:
                    continue
                projected = h not in ("base", "small")
                rows = compiler.plan(k, tag, ts[0] if projected else None)
                w, i = rows[-1]
                self.assertEqual(set(w), {"*"})
                last = compiler.atom(compiler.idiso)
                if k == 1:
                    self.assertEqual(i, last)
                else:
                    op, (a, b) = compiler.nodes[i]
                    self.assertEqual((op, b), ("product", last))
                    op, idx = compiler.nodes[a]
                    self.assertEqual(op, "sum")
                    self.assertCountEqual(
                        [compiler.nodes[x] for x in idx],
                        [("unturned", (k - 1, j, q)) for q in range(2)],
                    )
                if projected:
                    ordinary = compiler.plan(k, h, ts[0])
                else:
                    base = v.SHORT if h == "small" else doc["rows"][k - 1]
                    ordinary = [(w, compiler.raw(x)) for x, w in base]
                for (w, a), (u, b) in zip(ordinary, rows[:-1], strict=True):
                    self.assertEqual(w, u)
                    self.assertEqual(compiler.trim(a), b)

    def test_private_escape(self):
        doc = self.data[0]
        from reduced import escapes
        from decimal_surge import cells

        symbols = escapes(doc["seed"])
        union = set().union(*doc["seed"].values())
        occupied = cells.box(symbols)
        self.assertTrue(
            all(occupied.isdisjoint(cells.cells(x)) for x in union - symbols)
        )
        self.assertEqual(len(symbols), 30)

    def test_prefixes(self):
        doc, _, _, _, _, graph = self.data
        from decimal_surge import cells

        blocks = set().union(
            *doc["seed"].values(),
            *(x for x in doc["public"] if type(x[0]) == int),
            *graph.leaves[len(doc["public"]) :]
        )
        reserved = cells.box(v.EXITS)
        self.assertEqual(len(reserved), 64)
        for _ in range(4):
            self.assertTrue(all(reserved.isdisjoint(cells.cells(x)) for x in blocks))
            blocks = set(map(v.align, blocks))
        self.assertEqual(len(doc["seed"]["N"]), 320)
        self.assertEqual(len(doc["seed"]["B"]), 357)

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
