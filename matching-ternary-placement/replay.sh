#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
mt="$here/../matching-ternary"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
v=4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c
u=0a939e165ae0679b2c36bb6efc2550636bdbe60f
git clone -q --no-checkout "${1:-https://github.com/champagnej/c7-matching-9a.git}" "$d/source"
git -C "$d/source" checkout -q --detach "$v"
E=$d/source/v14/trial60
python3 -B "$mt/pack.py" "$E/tiles.py"
python3 -B "$here/refit.py" "$E/schedule.json"
python3 -B "$mt/scope.py" "$E"
python3 -B "$E/geometry.py"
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
run_reader() {
    if [ "${FAST_PAIRS:-0}" = 1 ]; then
        python3 -Bu "$here/bitsets.py" "$@"
    else
        python3 -Bu "$@"
    fi
}
if python3 -c 'import gmpy2' 2>/dev/null; then
    run_reader "$E/verify.py"
else
    run_reader "$E/verify.py" --slow
fi
run_reader "$E/audit_modes.py"
python3 -Bu "$mt/Lean/export_tables.py" "$E"
mkdir "$d/Lean"
cp "$mt/packings.json" "$here/weights.json" "$E/schedule-totals.json" "$E/tables.json" "$d/"
cp "$mt/Lean/Core.txt" "$mt/Lean/Balance.txt" "$mt/Lean/generate.py" "$mt/Lean/lean-toolchain" "$d/Lean/"
cd "$d/Lean"
python3 generate.py ..
cat >> Certificate.lean <<'LEAN'
theorem Seven.Ternary.improvedPlacement :
    Seven.Ternary.threshold > 3258852543150092100000000000000 := by decide
#print axioms Seven.Ternary.improvedPlacement
LEAN
lean -j1 Certificate.lean
