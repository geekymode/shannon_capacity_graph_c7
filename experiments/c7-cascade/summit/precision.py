"""Enclose the decimal reading with the integer evaluator at the same argument."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import json
from verify_summit import integer, scaled, schedule, validate, weights
from fractions import Fraction

if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    data = integer.setup(schedule)
    lo = Fraction(
        int((here / "integer.log").read_text().splitlines()[2].split()[-3]),
        integer.SCALE,
    )
    hi = Fraction(
        weights.weight(
            data, validate(json.loads(schedule.read_bytes())), int(scaled), upper=True
        )
        - integer.SCALE,
        integer.SCALE,
    )
    x = Fraction((here / "decimal.log").read_text().splitlines()[0].split()[-1]) - 1
    print("Same-argument upper excess", hi)
    print("Decimal minus lower", float(x - lo))
    print("Upper minus decimal", float(hi - x))
    assert 0 < lo <= x <= hi
