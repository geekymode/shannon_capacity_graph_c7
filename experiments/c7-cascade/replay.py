"""Verify the 85-round Cascade witness offline, from any working directory."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
for line in (root / "SHA256SUMS").read_text().splitlines():
    expected, name = line.split("  ", 1)
    if sha256((root / name).read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Digest mismatch for {name}")

for script, log in [
    ("check_cascade.py", "integer.log"),
    ("decimal_cascade.py", "decimal.log"),
    ("test_cascade.py", None),
]:
    output = subprocess.check_output(
        [sys.executable, "-B", "-I", str(root / "cascade" / script)], cwd=root
    )
    sys.stdout.buffer.write(output)
    sys.stdout.buffer.flush()
    if log and output.splitlines() != (root / "cascade" / log).read_bytes().splitlines():
        raise SystemExit(f"Output differs from {log}")
