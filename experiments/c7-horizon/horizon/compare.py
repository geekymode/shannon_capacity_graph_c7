"""Hold the depth fixed and test the contribution of leaf changes."""
import sys
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
import geometry

if __name__ == "__main__":
    data = c.setup()
    threshold = 325885800000000
    old = 325885793668075
    print(
        "Surplus at the earlier endpoint at least",
        c.weight(data, old) - c.SCALE,
        "/",
        c.SCALE,
    )
    lo = c.weight(data, threshold) - c.SCALE
    print("Surplus at 3.258858 at least", lo, "/", c.SCALE)
    choose = geometry.atom_ids
    with patch.object(
        geometry, "atom_ids", lambda t, a, need, fixed: choose(t, a, need, True)
    ):
        control = c.setup()
        hi = c.weight(control, threshold, True) - c.SCALE
    print("Without leaf changes at 3.258858 at most", hi, "/", c.SCALE)
    assert lo > 0 > hi
