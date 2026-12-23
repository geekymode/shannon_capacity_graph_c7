#!/bin/sh
# Rebuild inputs from pinned upstream commits and replay the exact checks.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
shared="$root/matching-ten-rate/Lean"
case "$#" in
  0) d=$(mktemp -d); trap 'rm -rf "$d"' EXIT ;;
  1) mkdir "$1"; d=$(cd "$1" && pwd) ;;
  *) echo 'Usage: sh replay.sh [new-output-directory]' >&2; exit 2 ;;
esac
export PYTHONUNBUFFERED=1
git clone -q --no-checkout https://github.com/brainsandmolecules/shannon-c7-9a.git "$d/kamieth"
git -C "$d/kamieth" -c core.autocrlf=false checkout -q --detach 32e990195b273c6f06d80fec1907b44c5afac74e
prior="$d/kamieth/v2/trial60"
python3 -B "$here/../kamieth-tree-polish/apply.py" "$prior"
rb=77c94e0da00b95dc0ab53ecc6358930acce7bb32
git clone -q --no-checkout https://github.com/champagnej/c7-matching-9a.git "$d/parent"
git -C "$d/parent" -c core.autocrlf=false checkout -q --detach "$rb"
E="$d/parent"
python3 -B "$E/right-branches/check.py"
cd "$d"
url="https://raw.githubusercontent.com/nazeeh111/open-mathematics/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching"
curl -fsSL --retry 3 "$url/arxiv.tar.gz" -o base.tar.gz
echo '05b062d5e18e42edb935ec9584769090a91cccd6fb9b028b7de43f378af1024e  base.tar.gz' | shasum -a 256 -c -
tar xzf base.tar.gz anc
cd anc
# Isolate git apply even when the output directory is inside another checkout.
git init -q .
curl -fsSL --retry 3 "$url/search.py" -o matching/search.py
echo '07cf03f145b9295aa4d378d4ebf914576e0d9dea678098e942f2698b130be46d  matching/search.py' | shasum -a 256 -c -
for patch in v14/pools recursive/arithmetic right-branches/precision; do
  git -c core.autocrlf=false apply "$E/$patch.patch"
done
cc -O3 -UNDEBUG -std=c11 audit/allpairs.c -o allpairs
cc -O3 -UNDEBUG -std=c11 audit/bilateral.c -o bilateral
cp -R "$E/right-branches/test" .
for f in structure geometry_arms contact_check; do cp "$E/right-branches/$f.py" .; done
python3 -B "$here/apply.py" test "$prior"
python3 -B structure.py test data/bpz_seed.json
python3 -B geometry_arms.py
python3 -B contact_check.py
for step in verify audit_modes expand_modes; do
  entry=test/$step.py
  if [ "$step" = expand_modes ]; then
    set -- "$shared/export_tables.py" test
  else
    set -- "$entry"
  fi
  if ! python3 -B "$@" >"$step.log" 2>&1; then
    cat "$step.log" >&2
    exit 1
  fi
  cat "$step.log"
done
python3 -B "$here/check.py" .
python3 -B "$here/instantiate.py" test "$d/RightLean"
mkdir "$d/finite"
cd "$d/finite"
cp "$shared/lean-toolchain" .
python3 -B "$here/generate.py" "$d/anc/test"
lean -j1 Certificate.lean
