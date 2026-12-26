"""Compare the classification rules on the same 85-round schedules."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_orbit as v
from verify_orbit import baseline as h

if __name__ == "__main__":
    old = h.HERE / "schedule.json"
    new = v.HERE / "schedule.json"
    ctrl = h.setup(new)
    x = h.weight(ctrl, h.NUM, True) - h.SCALE
    print(
        "New schedule with old split at",
        h.RATE,
        "upper excess",
        x,
        "/",
        h.SCALE,
        flush=True,
    )
    y = v.weight(v.setup(old), h.NUM) - v.SCALE
    print(
        "Old schedule with new split at",
        h.RATE,
        "lower excess",
        y,
        "/",
        v.SCALE,
        flush=True,
    )
    assert y > 0
    z = v.weight(v.setup(new), 325885804000000) - v.SCALE
    print(
        "New schedule with new split at 3.25885804 lower excess",
        z,
        "/",
        v.SCALE,
        flush=True,
    )
    assert z > 0
