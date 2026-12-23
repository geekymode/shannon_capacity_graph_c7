#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -I - <<'PY'
from hashlib import sha256
from pathlib import Path
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Checksum mismatch for {name}")
print("PASS checksums")
PY
python3 -I -B replay.py
python3 -I -B verify_data.py
python3 -I -B geometry.py
python3 -I -B check_groups.py
python3 -I -B negative.py
python3 -I -B check_evidence.py
echo "PASS certificate and recorded Lean transcripts. Run bash rebuild.sh to recompile Lean."
