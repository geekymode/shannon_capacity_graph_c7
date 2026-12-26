"""Check the weight before the extra rounds at the certified lower endpoint."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_summit import schedule, integer, validate, weights, rate, scaled

if __name__ == "__main__":
    raw = json.loads(schedule.read_bytes())
    routes = validate(raw)
    n = 290
    assert len(routes) == 360 and all(row == routes[n - 1] for row in routes[n:])
    data = list(integer.setup(schedule))
    data[3] = n
    hi = weights.weight(data, routes[:n], int(scaled), upper=True) - integer.SCALE
    print("Rounds", n)
    print("Excess at", rate, "at most", hi, "/", integer.SCALE)
    assert hi < 0
