"""Compare both endpoints at the original Surge depth."""
from pathlib import Path
from fractions import Fraction
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_crest import integer, schedule, scaled, rate
import json

if __name__ == "__main__":
    old_depth = json.loads((integer.HERE / "schedule.json").read_bytes())["depth"]
    data = list(integer.setup(schedule))
    assert old_depth < data[3]
    data[3] = old_depth
    previous = Fraction(integer.RATE) * integer.DEN
    assert previous.denominator == 1
    low = integer.weight(data, int(previous)) - integer.SCALE
    high = integer.weight(data, int(scaled), upper=True) - integer.SCALE
    print("Rounds", old_depth)
    print("Excess at", integer.RATE, "at least", low, "/", integer.SCALE)
    print("Excess at", rate, "at most", high, "/", integer.SCALE)
    assert low > 0 > high
