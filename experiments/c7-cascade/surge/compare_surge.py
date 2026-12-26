"""Keep the same schedule and turn off completion of public wildcards."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_surge as v

if __name__ == "__main__":
    data = v.setup()
    compiler = data[-1]
    compiler.filled = compiler.plan
    hi = v.weight(data, v.NUM, upper=True) - v.SCALE
    print("Without completions at", v.RATE, "excess at most", hi, "/", v.SCALE)
    assert hi < 0
