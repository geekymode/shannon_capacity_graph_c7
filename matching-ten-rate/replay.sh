#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
v=4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c
u=0a939e165ae0679b2c36bb6efc2550636bdbe60f
git clone -q --no-checkout "${1:-https://github.com/champagnej/c7-matching-9a.git}" "$d/source"
git -C "$d/source" checkout -q --detach "$v"
E=$d/source/v14/trial60
python3 -B "$here/audit.py" "$here/packings.json"
python3 -B "$here/pack.py" "$E/tiles.py"
python3 -B "$here/refit.py" "$E/schedule.json"
python3 -B "$here/scope.py" "$E"
python3 -B "$E/geometry.py"
if [ "${DIRECT:-0}" != 1 ]; then
    python3 -B "$here/install.py" "$E/tiles.py"
fi
url="https://raw.githubusercontent.com/nazeeh111/open-mathematics/$u/problems/40-shannon-capacity-c7/matching"
curl -fsSL --retry 3 "$url/arxiv.tar.gz" -o "$d/base.tar.gz"
cd "$d"
echo "05b062d5e18e42edb935ec9584769090a91cccd6fb9b028b7de43f378af1024e  base.tar.gz" | shasum -a 256 -c -
tar xzf base.tar.gz anc
cd anc
curl -fsSL --retry 3 "$url/search.py" -o matching/search.py
git apply "$E/../pools.patch"
echo "686b4d43639e29b223625c136fa430b17338a0954d61fca31dc0b8f57d684b29  matching/search.py" | shasum -a 256 -c -
cc -O3 -UNDEBUG -std=c11 audit/allpairs.c -o allpairs
cc -O3 -UNDEBUG -std=c11 audit/bilateral.c -o bilateral
if python3 -c 'import gmpy2' 2>/dev/null; then
    python3 -Bu "$E/verify.py"
else
    python3 -Bu "$E/verify.py" --slow
fi
python3 -Bu "$E/audit_modes.py"
python3 -Bu "$here/Lean/export_tables.py" "$E"
mkdir -p "$d/proof"
cp -R "$here/Lean" "$d/proof/"
cp "$here/packings.json" "$here/weights.json" "$E/schedule-totals.json" "$E/tables.json" "$d/proof/"
sh "$d/proof/Lean/replay-lean.sh"
