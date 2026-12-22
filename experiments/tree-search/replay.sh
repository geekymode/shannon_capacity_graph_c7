#!/bin/sh
# Rebuild the experiment without changing the baseline checkout.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
mt="$root/matching-ten-rate"
d=$(mktemp -d)
trap 'if [ -n "${geom:-}" ]; then wait "$geom" || true; fi; rm -rf "$d"' EXIT
git clone -q --no-checkout "${1:-https://github.com/champagnej/c7-matching-9a.git}" "$d/source"
git -C "$d/source" checkout -q --detach 4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c
E="$d/source/v14/trial60"
python3 -B "$mt/pack.py" "$E/tiles.py"
python3 -B "$root/matching-ternary-placement/refit.py" "$E/schedule.json"
python3 -B "$root/matching-ten-graph/graph.py" "$E/base.json"
python3 -B "$root/matching-ten-graph/refit.py" "$E/schedule.json"
python3 -B "$here/apply.py" "$E"
python3 -B "$mt/scope.py" "$E"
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
# Check the original geometry while the arithmetic readers use bitsets.
mkdir "$d/geometry"
cp "$E/geometry.py" "$E/tiles.py" "$E/base.json" "$E/schedule.json" "$d/geometry/"
python3 -B "$d/geometry/geometry.py" > "$d/geometry.log" &
geom=$!
python3 -B "$mt/install.py" "$E/tiles.py"
if python3 -c 'import gmpy2' 2>/dev/null; then
    python3 -Bu "$E/verify.py"
else
    python3 -Bu "$E/verify.py" --slow
fi
python3 -Bu "$E/audit_modes.py"
python3 -Bu "$mt/Lean/export_tables.py" "$E"
wait "$geom"
geom=
cat "$d/geometry.log"
cp -R "$mt/Lean" "$d/Lean"
cp "$E/packings.json" "$here/weights.json" "$E/schedule-totals.json" "$E/tables.json" "$d/"
cd "$d/Lean"
python3 -B generate.py ..
cat "$here/Improved.lean" >> Certificate.lean
lean -j1 Certificate.lean
