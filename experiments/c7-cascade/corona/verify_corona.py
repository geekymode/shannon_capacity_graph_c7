"""Validate and verify Corona (6 local leaf exchanges + two-sided public completions)."""
from collections import Counter
from decimal import Decimal, localcontext, ROUND_FLOOR
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
import json, sys, unittest

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "surge"))
import check_surge as integer
import decimal_surge as decimal
import test_surge
from reduced import decode, reduce_doc, EXITS
from custom_graph import align

sys.path.insert(0, str(HERE.parent / "zenith"))
import evaluate as zenith_eval

from corona_graph import Graph, EXCHANGES_4, EXCHANGES_6
import corona_eval as weights

schedule = HERE / "schedule.json"
rate = (HERE / "rate.txt").read_text().strip() if (HERE / "rate.txt").exists() else "3.25885879313101"
scaled = Fraction(rate) * integer.DEN
assert scaled.denominator == 1 and 3 < Fraction(rate) < 4


def setup(path=schedule, *, exchanges=EXCHANGES_6, use_fill_neg=True):
    prev = integer.prev
    old = integer.old
    prev.check_rules()
    doc = json.loads(prev.BASE.read_bytes())
    old.physical(doc)
    old.physical(
        dict(
            doc,
            rows=[integer.SHORT] + doc["rows"][1:],
            trees=[["a", "a"]] + doc["trees"][1:],
        )
    )
    alt = {a: doc["public"][u] for a, u in integer.ATOMS.items()}
    for a in integer.ATOMS:
        assert len(alt[a]) == len(doc["seed"][a])
    for a in "NAD":
        assert set(alt[a]) == set(map(align, doc["seed"][a]))
    old.physical(dict(seed=alt, public=[], rows=[], trees=[]))
    doc = reduce_doc(doc)
    sched = json.loads(path.read_bytes())
    tables = integer.freeze(sched["tables"])
    forest = integer.freeze(sched["terminal"])
    depth = sched["depth"]
    assert type(depth) is int and depth > 0 and len(tables) == len(doc["rows"])
    words = doc["inner"][0]
    assert len(forest) == 3
    for w in words:
        assert len(w) == 3 and w.strip("*") and set(w) <= set("*BHVTIGXLJRKYZW")
    for w, v in combinations(words, 2):
        assert any(x + y in old.full for x, y in zip(w, v))

    @cache
    def width(t, mode="main"):
        if isinstance(t, str):
            assert t in ("a", "b")
            return 1
        assert type(t) is tuple and len(t) in (2, 5)
        if len(t) == 2:
            assert mode == "main"
            return width(t[0]) + width(t[1])
        k = width(t[0], "plain" if mode == "plain" else "spine")
        h = width(t[1], "main" if mode == "main" else "plain")
        for index in t[2:]:
            assert type(index) is int and index >= -1
            if index >= 0:
                assert (
                    mode != "plain" and k <= len(tables) and index < len(tables[k - 1])
                )
        return k + h

    def ordinary(t, key):
        if isinstance(t, str) or len(t) != 5:
            return t
        out = list(t)
        for pos, j in enumerate(t[2:], 2):
            if type(j) is tuple:
                if key == "p":
                    assert pos in (2, 3) and len(j) == 1
                else:
                    assert pos == 3 and len(j) == 2
                k = width(t[0], "spine")
                assert k <= len(tables)
                assert all(type(u) is int and 0 <= u < len(tables[k - 1]) for u in j)
                out[pos] = j[0]
        return tuple(out)

    even = set(doc["seed"]["N"])
    odd = set(doc["seed"]["A"] + doc["seed"]["D"])

    def sign(x):
        a, b = bool(old.hood(x) & even), bool(old.hood(x) & odd)
        assert a or b
        return int(a) - int(b)

    compiler = Graph(doc, integer.SHORT, sign, exchanges=exchanges)
    assert len(sched["fill"]) == len(tables)
    compiler.chosen = dict(enumerate(sched["fill"], 1))
    fill_neg = sched.get("fill_neg", [-1] * len(tables))
    assert len(fill_neg) == len(tables)
    compiler.chosen_neg = dict(
        enumerate(fill_neg if use_fill_neg else [-1] * len(tables), 1)
    )
    for k, j in compiler.chosen.items():
        assert type(j) is int and -1 <= j < len(tables[k - 1])
    for k, j in compiler.chosen_neg.items():
        assert type(j) is int and -1 <= j < len(tables[k - 1])
    kinds = Counter()
    for k, opts in enumerate(tables, 1):
        for tag, trees in opts:
            key, index = decode(tag)
            if index is not None:
                assert key != "p" and (
                    index == 0 if k == 1 else 0 <= index < len(tables[k - 2])
                )
            kinds[key] += 1
            if key == "base":
                assert len(trees) == len(doc["trees"][k - 1])
            elif key == "small":
                assert k == 1 and len(trees) == 2
            else:
                assert key in ("0", "1", "p", "d") and len(trees) == 3
                t = trees[0]
                root = ordinary(t, key)
                if key == "p":
                    assert (
                        type(t) == tuple and len(t) == 5 and width(t[0], "spine") == k
                    )
                else:
                    assert width(root) + int(key == "d") == k
                    if key == "d":
                        assert trees[1] == "a"
                width(root)
                compiler.filled(k, tag, t)
                trees = trees[1:]
            for t in trees:
                width(t)
    # Check every added exchanged leaf avoids EXITS in all 4 orientations and respects iso_pub.
    for words_added in compiler.leaves[len(doc["public"]) :]:
        for x in words_added:
            r = x
            for _ in range(4):
                assert old.hood(r).isdisjoint(EXITS)
                r = align(r)
            assert old.hood(x) & compiler.iso <= {x}
    print("Checked projections, alternate seed, isometry, row pairs, joins and calls")
    print(
        "Depth",
        depth,
        "table counts",
        dict(kinds),
        "terminal widths",
        list(map(width, forest)),
    )
    return doc, tables, forest, depth, width, compiler


def validate(raw):
    tables = integer.freeze(raw["tables"])
    routes = raw["routes"]
    assert len(routes) == raw["depth"] > 0
    sizes = list(map(len, routes[0]))
    assert len(sizes) == len(tables)
    for stage in routes:
        assert list(map(len, stage)) == sizes
        for row, options in zip(stage, tables, strict=True):
            assert len(row) <= len(options)
            assert all(type(j) is int and 0 <= j < len(options) for j in row)
    for key in ("fill", "fill_neg"):
        assert len(raw[key]) == len(sizes)
        for j, size in zip(raw[key], sizes, strict=True):
            assert type(j) is int and -1 <= j < size

    def visit(t):
        if isinstance(t, str):
            return 1
        k = visit(t[0])
        h = visit(t[1])
        for descriptor in t[2:]:
            for j in descriptor if type(descriptor) is tuple else (descriptor,):
                assert type(j) is int and (
                    j == -1 or (k <= len(sizes) and 0 <= j < sizes[k - 1])
                )
        return k + h

    for k, options in enumerate(tables, 1):
        for tag, trees in options:
            _, j = integer.decode(tag)
            if j is not None:
                assert j == 0 if k == 1 else 0 <= j < sizes[k - 2]
            for t in trees:
                visit(t)
    for t in integer.freeze(raw["terminal"]):
        visit(t)
    return routes


class TestCorona(test_surge.TestSurge):
    @classmethod
    def setUpClass(cls):
        cls.data = setup(schedule)
        validate(json.loads(schedule.read_bytes()))

    def test_bad_route(self):
        raw = json.loads(schedule.read_bytes())
        raw["routes"][1][0][0] = len(raw["tables"][0])
        with self.assertRaises(AssertionError):
            validate(raw)

    def test_missing_slot(self):
        raw = json.loads(schedule.read_bytes())
        raw["routes"][-1][0].pop()
        with self.assertRaises(AssertionError):
            validate(raw)

    def test_fill_uses_active_slots(self):
        raw = json.loads(schedule.read_bytes())
        size = len(raw["routes"][0][0])
        self.assertLess(size, len(raw["tables"][0]))
        raw["fill"][0] = size
        with self.assertRaises(AssertionError):
            validate(raw)

    def test_fill_neg_uses_active_slots(self):
        raw = json.loads(schedule.read_bytes())
        size = len(raw["routes"][0][2])
        self.assertLess(size, len(raw["tables"][2]))
        raw["fill_neg"][2] = size
        with self.assertRaises(AssertionError):
            validate(raw)

    def test_new_exchanges_separate_from_exits_and_iso(self):
        doc, _, _, _, _, compiler = self.data
        pub0 = set(doc["public"][0])
        guards = set(doc["public"][2]) | set(doc["public"][3]) | set(doc["public"][5])
        for y, x in EXCHANGES_6[4:]:
            self.assertIn(y, pub0)
            self.assertEqual(integer.old.hood(x) & pub0, {y})
            self.assertTrue(integer.old.hood(x).isdisjoint(guards))
            self.assertTrue(integer.old.hood(x).isdisjoint(compiler.iso))
            r = x
            for _ in range(4):
                self.assertTrue(integer.old.hood(r).isdisjoint(EXITS))
                r = align(r)

    def test_reordering_options_preserves_weights(self):
        data = list(self.data)
        data[3] = 2
        stages = json.loads(schedule.read_bytes())["routes"][:2]
        n = int(scaled)
        expected = weights.weight(data, stages, n)
        data[1] = tuple(row[::-1] for row in data[1])
        for stage in stages:
            for ids, options in zip(stage, data[1], strict=True):
                ids[:] = [len(options) - 1 - j for j in ids]
        self.assertEqual(weights.weight(data, stages, n), expected)

    def test_evaluator_matches_zenith_when_restricted(self):
        # With EXCHANGES_4 and fill_neg=[-1]*11, Corona's evaluator must match Zenith identically.
        zpath = HERE.parent / "zenith" / "schedule.json"
        raw = json.loads(zpath.read_bytes())
        stages = raw["routes"]
        raw["routes"] = [stages[0], stages[1], stages[len(stages) // 2], stages[-1]]
        raw["depth"] = 4
        z_data = list(integer.setup(zpath))
        z_data[3] = 4
        c_data = list(setup(zpath, exchanges=EXCHANGES_4, use_fill_neg=False))
        c_data[3] = 4
        n = int(scaled)
        for upper in (True, False):
            self.assertEqual(
                zenith_eval.weight(z_data, raw["routes"], n, upper),
                weights.weight(c_data, raw["routes"], n, upper),
            )
        doc = json.loads(decimal.BASE.read_bytes())
        counts = decimal.cells.check(doc)
        with localcontext() as ctx:
            ctx.prec = 80
            ctx.rounding = ROUND_FLOOR
            self.assertEqual(
                zenith_eval.calculate(doc, raw, counts, Decimal(rate)),
                weights.calculate(
                    doc, raw, counts, Decimal(rate), exchanges=EXCHANGES_4
                ),
            )

    def test_static_schedule(self):
        cpath = HERE.parent / "crest" / "schedule.json"
        data = list(setup(cpath, exchanges=EXCHANGES_4, use_fill_neg=False))
        data[3] = 2
        stage = [list(range(len(row))) for row in data[1]]
        n = int(scaled)
        zdata = list(integer.setup(cpath))
        zdata[3] = 2
        self.assertEqual(
            weights.weight(data, [stage] * 2, n), integer.weight(zdata, n)
        )


def enclosure():
    data = setup(schedule)
    routes = validate(json.loads(schedule.read_bytes()))
    n = int(scaled)
    scale = integer.SCALE
    lo = weights.weight(data, routes, n) - scale
    hi = weights.weight(data, routes, n + 1, upper=True) - scale
    print("Excess at", n, "/", integer.DEN, "at least", lo, "/", scale)
    print("Excess at", n + 1, "/", integer.DEN, "at most", hi, "/", scale)
    assert lo > 0 > hi
    print("PASS strict lower endpoint", rate)


def directed():
    doc = json.loads(decimal.BASE.read_bytes())
    counts = decimal.cells.check(doc)
    with localcontext() as ctx:
        ctx.prec = 80
        ctx.rounding = ROUND_FLOOR
        t = Decimal(rate)
        assert len(t.as_tuple().digits) <= 16 and Fraction(t) == Fraction(rate)
        raw = json.loads(schedule.read_bytes())
        validate(raw)
        value = weights.calculate(doc, raw, counts, t)
        print("Directed decimal weight at", t, "at least", value)
        assert value > 1
        print("PASS cell-box projections and decimal arithmetic")


if __name__ == "__main__":
    if sys.argv[1:] == ["integer"]:
        enclosure()
    elif sys.argv[1:] == ["decimal"]:
        directed()
    elif sys.argv[1:] == ["tests"]:
        unittest.main(argv=[sys.argv[0]])
    else:
        sys.exit("Choose integer, decimal or tests")
