#!/usr/bin/env bash
# End-to-end replay of all six stages of the Champagne-to-Horizon progression,
# including SHA-256 verification and the independent clean-room verifier.
set -euo pipefail
cd "$(dirname "$0")"

echo "=== 0. Verify SHA-256 manifest ==="
shasum -a 256 -c SHA256SUMS

echo "=== 1. Stage 1: Champagne 15-round baseline (3.25885684) ==="
python3 -B -I source/iterated/iter_check.py source/iterated/iter.json 325885684 100000000 15

echo "=== 2. Stage 2: 52-round schedule patch (3.25885710244) ==="
python3 -B -I source/experiments/c7-iter52/replay.py source/iterated

echo "=== 3. Stage 3: pairpass3 208-row 51-round witness (3.25885763677835) ==="
python3 -B -I pairpass3/replay.py

echo "=== 4. Stage 4: multilist 65-round witness (3.25885767862812) ==="
python3 -B -I multilist/verify.py
python3 -B -I multilist/audit.py
python3 -B multilist/test_verify.py -v

echo "=== 5. Stage 5: spine 85-round witness (3.25885793668075) ==="
python3 -B -I spine/check.py
python3 -B -I spine/decimal_audit.py
python3 -B spine/test_spine.py -v

echo "=== 6. Stage 6: horizon 85-round witness (3.25885802096476) ==="
python3 -B -I horizon/check.py
python3 -B -I horizon/decimal_audit.py
python3 -B -I horizon/test_horizon.py -v
python3 -B -I horizon/compare.py

echo "=== 7. Independent clean-room audit (scale 10^60, zero shared code, 8/8 tamper controls) ==="
python3 -B -I horizon/clean_audit.py

echo "ALL SIX STAGES AND CLEAN-ROOM AUDIT PASSED"
