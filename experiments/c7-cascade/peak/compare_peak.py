"""Repeat the final routing choices from the start, at the same depth."""
from pathlib import Path
from fractions import Fraction
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_peak import schedule, integer, weights, validate, HERE

if __name__ == "__main__":
    data = integer.setup(schedule)
    routes = validate(json.loads(schedule.read_bytes()))
    stage = routes[-1]
    fixed = [stage] * len(routes)
    rate = (HERE.parent / "crest" / "rate.txt").read_text().strip()
    n = Fraction(rate) * integer.DEN
    assert n.denominator == 1
    hi = weights.weight(data, fixed, int(n), upper=True) - integer.SCALE
    print("Final choices held fixed for", len(routes), "rounds")
    print("Excess at", rate, "at most", hi, "/", integer.SCALE)
    assert hi < 0
