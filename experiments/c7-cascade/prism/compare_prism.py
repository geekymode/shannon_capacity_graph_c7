"""Replay the old schedule with leaf trades, then remove the new choices."""
import sys
from pathlib import Path
import json
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_prism as v


def standard_calls(schedule):
    changed = 0
    for row in schedule["tables"]:
        for h, ts in row:
            if h not in ("0", "1", "p") or len(ts[0]) != 5:
                continue
            root = ts[0]
            for i in (2, 3):
                if isinstance(root[i], list):
                    # The sole prefix switch was entry 2 in Cascade.
                    root[i] = 2 if h == "p" else root[i][0]
                    changed += 1
    assert changed == 21
    return schedule


if __name__ == "__main__":
    old = v.setup(v.HERE.parent / "cascade/schedule.json")
    lower = v.weight(old, 325885812132297) - v.SCALE
    print(
        "Old schedule with leaf exchanges at Cascade endpoint, excess at least",
        lower,
        "/",
        v.SCALE,
        flush=True,
    )
    assert lower > 0
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "plain.json"
        path.write_text(
            json.dumps(
                standard_calls(json.loads((v.HERE / "schedule.json").read_bytes()))
            )
        )
        plain = v.setup(path)
        upper = v.weight(plain, v.NUM, True) - v.SCALE
        print(
            "New schedule reverting the 21 call choices at new endpoint, excess at most",
            upper,
            "/",
            v.SCALE,
            flush=True,
        )
        assert upper < 0
