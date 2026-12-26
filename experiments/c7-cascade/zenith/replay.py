"""Compare fresh arithmetic outputs against the saved enclosures, then test the schedule."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess, sys

here = Path(__file__).resolve().parent


def run(mode):
    out = subprocess.check_output(
        [sys.executable, "-B", "-I", str(here / "verify_zenith.py"), mode]
    )
    if (
        mode != "tests"
        and out.splitlines() != (here / (mode + ".log")).read_bytes().splitlines()
    ):
        raise SystemExit("Output differs from " + mode + ".log")
    return out


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=2) as pool:
        for output in pool.map(run, ["integer", "decimal", "tests"]):
            sys.stdout.buffer.write(output)
            sys.stdout.buffer.flush()
