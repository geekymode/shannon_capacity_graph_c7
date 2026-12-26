"""Run both numerical checks and the structural tests offline."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent


def run(job):
    script, log = job
    output = subprocess.check_output([sys.executable, "-B", "-I", str(here / script)])
    if log and output.splitlines() != (here / log).read_bytes().splitlines():
        raise SystemExit(f"Output differs from {log}")
    return output


if __name__ == "__main__":
    jobs = [
        ("check_surge.py", "integer.log"),
        ("decimal_surge.py", "decimal.log"),
        ("test_surge.py", None),
    ]
    with ThreadPoolExecutor(max_workers=2) as pool:
        for output in pool.map(run, jobs):
            sys.stdout.buffer.write(output)
            sys.stdout.buffer.flush()
