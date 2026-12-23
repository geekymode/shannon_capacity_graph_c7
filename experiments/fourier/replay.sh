#!/bin/sh
# Rebuild the experiment without changing the baseline checkout.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
mt="$root/matching-ten-rate"
front=0
if [ "${1:-}" = --front ]; then front=1; shift; fi
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
git clone -q --no-checkout "${1:-https://github.com/brainsandmolecules/shannon-c7-9a.git}" "$d/source"
git -C "$d/source" checkout -q --detach 32e990195b273c6f06d80fec1907b44c5afac74e
E="$d/source/v2/trial60"
python3 -B "$root/experiments/kamieth-tree/apply.py" "$E"
# The default FrontData now belongs to the later tree polish. Verify the
# earlier export against its original digest before applying this trial.
python3 -B - "$root/C7Lean" "$E/schedule.json" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
sys.path.insert(0, sys.argv[1])
import generate_front
generate_front.SCHEDULE_SHA256 = 'bcace206c018c897e52bab317b7b3a1b8c2c716624e4eb820225f096242fcf27'
raw = generate_front.export(Path(sys.argv[2]).read_bytes())
assert sha256(raw).hexdigest() == 'a8e9367ee181cac4285d73c19d5856a2e6fda983a9d2d502606f03ad3af0ec50'
print('PASS FrontData.lean matches the pinned schedule export')
PY
python3 -B "$here/apply.py" "$E"
if [ "$front" = 1 ]; then
    sh "$here/check_front.sh" "$E/schedule.json" "$d"
    exit
fi
python3 -B "$E/scope.py" "$E"
python3 -B "$mt/audit.py" "$E/packings.json"
u=0a939e165ae0679b2c36bb6efc2550636bdbe60f
url="${2:-https://raw.githubusercontent.com/nazeeh111/open-mathematics/$u/problems/40-shannon-capacity-c7/matching}"
cd "$d"
curl -fsSL --retry 3 "$url/arxiv.tar.gz" -o base.tar.gz
echo '05b062d5e18e42edb935ec9584769090a91cccd6fb9b028b7de43f378af1024e  base.tar.gz' | shasum -a 256 -c -
tar xzf base.tar.gz anc
cd anc
curl -fsSL --retry 3 "$url/search.py" -o matching/search.py
echo '07cf03f145b9295aa4d378d4ebf914576e0d9dea678098e942f2698b130be46d  matching/search.py' | shasum -a 256 -c - >/dev/null
git apply "$E/../pools.patch"
echo '686b4d43639e29b223625c136fa430b17338a0954d61fca31dc0b8f57d684b29  matching/search.py' | shasum -a 256 -c -
cc -O3 -UNDEBUG -std=c11 audit/allpairs.c -o allpairs
cc -O3 -UNDEBUG -std=c11 audit/bilateral.c -o bilateral
mv "$E/schedule-totals.json" "$d/previous.json"
if python3 -c 'import gmpy2' 2>/dev/null; then
    python3 -Bu "$E/verify.py"
else
    python3 -Bu "$E/verify.py" --slow
fi
python3 -Bu "$E/audit_modes.py"
# Pin the two new inputs and keep the manifest pin and exporter unchanged.
mkdir "$d/Seven"
cp "$root/C7Lean/Seven/CoupledData.lean" "$d/Seven/"
sed -e 's/2bb9ad9cec149cc3c59494aa810f8c1b8199cbeaf23bb829948b06adeec9a149/e11d6297caa78a3bebefe89547d1ffe66702b3d9a308d320a4d84ba17293f724/' \
    -e 's/a432621409dbe9395797bbb787154af0e59122af695c0604dcf5f9498455f1b7/7c096555dc00a8ff2e9509b9d6576c03631411294178d222c43347ef55e6cb51/' \
    "$root/C7Lean/generate_coupled.py" > "$d/generate_coupled.py"
python3 -B "$d/generate_coupled.py" --check "$E"
python3 -Bu "$mt/Lean/export_tables.py" "$E"
python3 -B "$E/geometry.py" "$E"
cp -R "$mt/Lean" "$d/Lean"
cp "$E/packings.json" "$here/weights.json" "$E/schedule-totals.json" "$E/tables.json" "$d/"
cd "$d/Lean"
python3 -B generate.py ..
cat "$here/Improved.lean" >> Certificate.lean
lean -j1 Certificate.lean
