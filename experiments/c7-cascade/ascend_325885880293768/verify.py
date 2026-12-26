"""Check a saved schedule at a fixed argument with Zenith's two verifiers."""
from pathlib import Path
from fractions import Fraction
import json, sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "zenith"))
import verify_zenith as v


def load(folder):
    v.schedule = folder / "schedule.json"
    v.rate = (folder / "rate.txt").read_text().strip()
    v.scaled = Fraction(v.rate) * v.integer.DEN
    assert v.scaled.denominator == 1 and 3 < Fraction(v.rate) < 4


def run(folder, mode):
    load(folder)
    if mode == "decimal":
        v.directed()
    elif mode == "tests":
        v.unittest.main(module=v, argv=[sys.argv[0]])
    elif mode == "integer":
        data = v.integer.setup(v.schedule)
        choices = v.validate(json.loads(v.schedule.read_bytes()))
        scale = v.integer.SCALE
        lo = v.weights.weight(data, choices, int(v.scaled)) - scale
        print("Excess at", v.rate, "at least", lo, "/", scale)
        assert lo > 0
        print("PASS strict lower endpoint", v.rate)
    else:
        raise ValueError(mode)


if __name__ == "__main__":
    if len(sys.argv) == 2:
        run(here, sys.argv[1])
    else:
        for mode in ("integer", "decimal", "tests"):
            run(here, mode)
