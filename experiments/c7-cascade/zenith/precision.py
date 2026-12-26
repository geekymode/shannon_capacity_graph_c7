"""Check the decimal result against integer bounds at the same argument."""
from pathlib import Path
from fractions import Fraction
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_zenith import HERE, integer, rate, scaled, schedule, validate, weights


def compare(high):
    lower = (HERE / "integer.log").read_text().splitlines()[2].split()
    decimal = (HERE / "decimal.log").read_text().splitlines()[0].split()
    assert int(lower[2]) == scaled and decimal[4] == rate
    lo = Fraction(int(lower[-3]), int(lower[-1]))
    hi = Fraction(high, integer.SCALE)
    x = Fraction(decimal[-1]) - 1
    print("Same-argument upper excess", hi)
    print("Decimal minus lower", float(x - lo))
    print("Upper minus decimal", float(hi - x))
    assert 0 < lo <= x <= hi


if __name__ == "__main__":
    data = integer.setup(schedule)
    routes = validate(json.loads(schedule.read_bytes()))
    compare(weights.weight(data, routes, int(scaled), upper=True) - integer.SCALE)
