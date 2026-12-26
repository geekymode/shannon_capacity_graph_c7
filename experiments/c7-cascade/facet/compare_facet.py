"""Disable the private escape sequences while keeping the trees fixed."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_facet as v

if __name__ == "__main__":
    data = v.setup()
    hi = v.weight(data, v.NUM, upper=True, use_escapes=False) - v.SCALE
    print("Without private escape sequences at", v.RATE, "excess at most", hi, "/", v.SCALE)
    assert hi < 0
