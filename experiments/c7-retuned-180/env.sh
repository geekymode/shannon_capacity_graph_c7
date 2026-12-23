#!/bin/bash
set -eu
cd "$(dirname "${BASH_SOURCE[0]}")"
packages=${PACKAGES:-"$PWD/final/.lake/packages"}
cd "${1:-final}"
export LEAN_PATH="$PWD"
manifest=$(python3 -c 'import json
for p in json.load(open("lake-manifest.json"))["packages"]:
    print(p["name"],p["rev"])')
while read -r name pinned; do
  rev=$(git -C "$packages/$name" rev-parse HEAD)
  echo "$name $rev"
  test "$pinned" = "$rev"
  export LEAN_PATH="$LEAN_PATH:$packages/$name/.lake/build/lib/lean"
done <<< "$manifest"
lean --version
