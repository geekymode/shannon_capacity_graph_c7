"""Check the integer enclosure, decimal pass and structural tests offline."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
for script, log in [
    ("check_prism.py", "integer.log"),
    ("decimal_prism.py", "decimal.log"),
    ("test_prism.py", None),
]:
    output = subprocess.check_output([sys.executable, "-B", "-I", str(here / script)])
    sys.stdout.buffer.write(output)
    sys.stdout.buffer.flush()
    if log and output.splitlines() != (here / log).read_bytes().splitlines():
        raise SystemExit(f"Output differs from {log}")
