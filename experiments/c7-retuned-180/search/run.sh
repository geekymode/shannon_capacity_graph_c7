#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 retune.py base.json "$tmp/candidate.json" 4
python3 - "$tmp/candidate.json" <<'PY'
import json,sys
if json.load(open(sys.argv[1]))!=json.load(open('../strongest.json')):
    sys.exit('Different search result')
print('PASS reproduced the witness')
PY
