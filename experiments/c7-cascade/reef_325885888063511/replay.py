"""Check the pinned inputs, then run the selected fixed-schedule verifications."""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
WITNESS = ROOT / "witness"
RATE = "3.25885888063511"


def check_files():
    entries = (ROOT / "SHA256SUMS").read_text().splitlines()
    for line in entries:
        digest, name = line.split("  ", 1)
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Checksum mismatch in {name}")
    if (WITNESS / "rate.txt").read_text().strip() != RATE:
        raise SystemExit("Wrong endpoint")
    print(f"Matched {len(entries)} SHA-256 digests for {RATE}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "mode",
        nargs="?",
        default="all",
        choices=["all", "hashes", "tests", "integer", "decimal"],
    )
    mode = parser.parse_args().mode
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer with assertions enabled")
    check_files()
    if mode == "hashes":
        return
    for step in ["tests", "integer", "decimal"] if mode == "all" else [mode]:
        print(f"Running {step}", flush=True)
        result = subprocess.run(
            [sys.executable, "-B", "-I", str(WITNESS / "verify_compass.py"), step],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if step == "tests":
            if (
                "Ran 42 tests in " not in result.stdout
                or "OK" not in result.stdout.splitlines()
            ):
                raise SystemExit("Unexpected structural test results")
        elif (
            result.stdout.splitlines()
            != (WITNESS / f"{step}.log").read_text().splitlines()
        ):
            raise SystemExit(f"The {step} result differs from the recorded evidence")


if __name__ == "__main__":
    main()
