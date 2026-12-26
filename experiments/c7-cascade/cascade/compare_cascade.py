"""Separate the effect of two public branches from later schedule changes."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_cascade as c

if __name__ == "__main__":
    old = c.setup(c.HERE.parent / "orbit/schedule.json")
    first = c.setup(c.HERE / "first.json")
    assert old[2:4] == first[2:4]
    changed = 0
    for k, (a, b) in enumerate(zip(old[1], first[1], strict=True), 1):
        for (h, ts), (g, us) in zip(a, b, strict=True):
            assert h == g
            if ts != us:
                assert h in ("0", "1") and k >= 4 and ts[1:] == us[1:]
                changed += 1
    print("Changed public first trees", changed, flush=True)
    endpoint = 325885804167644
    higher = 325885812000000
    assert c.weight(old, endpoint) > c.SCALE
    assert c.weight(old, endpoint + 1, True) < c.SCALE
    print("Recovered earlier endpoint", endpoint, "/", c.DEN, flush=True)
    lo = c.weight(first, higher) - c.SCALE
    print("Before refitting at 3.25885812 lower excess", lo, "/", c.SCALE, flush=True)
    assert lo > 0
    hi = c.weight(first, c.NUM, True) - c.SCALE
    print("Before refitting at new endpoint upper excess", hi, "/", c.SCALE, flush=True)
    assert hi < 0
