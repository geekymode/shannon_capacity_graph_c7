"""Run Surge's checkers with Crest's schedule and explicit rational endpoint."""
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

schedule = HERE / "schedule.json"
rate = (HERE / "rate.txt").read_text().strip()
scaled = Fraction(rate) * integer.DEN
assert scaled.denominator == 1 and 3 < Fraction(rate) < 4


class TestCrest(test_surge.TestSurge):
    @classmethod
    def setUpClass(cls):
        cls.data = integer.setup(schedule)


def enclosure():
    data = integer.setup(schedule)
    n = int(scaled)
    scale = integer.SCALE
    lo = integer.weight(data, n) - scale
    hi = integer.weight(data, n + 1, upper=True) - scale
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
        value = decimal.calculate(doc, json.loads(schedule.read_bytes()), counts, t)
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
