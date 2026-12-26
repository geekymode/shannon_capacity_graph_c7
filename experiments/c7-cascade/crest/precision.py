"""Enclose the decimal reading with the integer evaluator at the same argument."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_crest import integer, scaled, schedule
from fractions import Fraction

if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    data = integer.setup(schedule)
    lo = Fraction(
        int((here / "integer.log").read_text().splitlines()[2].split()[-3]),
        integer.SCALE,
    )
    x = Fraction((here / "decimal.log").read_text().splitlines()[0].split()[-1]) - 1
    hi = Fraction(
        integer.weight(data, int(scaled), upper=True) - integer.SCALE, integer.SCALE
    )
    print("Same-argument upper excess", hi)
    print("Decimal minus lower", float(x - lo))
    print("Upper minus decimal", float(hi - x))
    assert 0 < lo <= x <= hi
