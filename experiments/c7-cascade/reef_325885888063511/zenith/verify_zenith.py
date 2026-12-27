"""Run Surge's checkers with Zenith's schedule and explicit rational endpoint."""
from decimal import Decimal, localcontext, ROUND_FLOOR
from fractions import Fraction
from pathlib import Path
import json, sys, unittest

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "surge"))
import check_surge as integer
import decimal_surge as decimal
import test_surge

sys.path.insert(0, str(HERE.parent / "peak"))
import weights as original

sys.path.insert(0, str(HERE))
import evaluate as weights

schedule = HERE / "schedule.json"
rate = (HERE / "rate.txt").read_text().strip()
scaled = Fraction(rate) * integer.DEN
assert scaled.denominator == 1 and 3 < Fraction(rate) < 4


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
    for j, size in zip(raw["fill"], sizes, strict=True):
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


class TestZenith(test_surge.TestSurge):
    @classmethod
    def setUpClass(cls):
        cls.data = integer.setup(schedule)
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

    def test_reordering_options_preserves_weights(self):
        # Reverse each dictionary, leaving all previous-round slot numbers alone.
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

    def test_evaluator_equivalence(self):
        # Include the first transition and a late stage with many shared options.
        raw = json.loads(schedule.read_bytes())
        stages = raw["routes"]
        raw["routes"] = [stages[0], stages[1], stages[len(stages) // 2], stages[-1]]
        raw["depth"] = 4
        data = list(self.data)
        data[3] = raw["depth"]
        n = int(scaled)
        for upper in (True, False):
            self.assertEqual(
                original.weight(data, raw["routes"], n, upper),
                weights.weight(data, raw["routes"], n, upper),
            )
        doc = json.loads(decimal.BASE.read_bytes())
        counts = decimal.cells.check(doc)
        with localcontext() as ctx:
            ctx.prec = 80
            ctx.rounding = ROUND_FLOOR
            args = (doc, raw, counts, Decimal(rate))
            self.assertEqual(original.calculate(*args), weights.calculate(*args))

    def test_static_schedule(self):
        data = list(integer.setup(HERE.parent / "crest" / "schedule.json"))
        data[3] = 2
        stage = [list(range(len(row))) for row in data[1]]
        n = int(scaled)
        self.assertEqual(weights.weight(data, [stage] * 2, n), integer.weight(data, n))


def enclosure():
    data = integer.setup(schedule)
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
