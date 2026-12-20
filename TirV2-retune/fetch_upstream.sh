#!/bin/sh
# Downloads the pinned upstream files (not redistributed here) and checks their SHA-256 digests.
set -e
T=https://raw.githubusercontent.com/theslyprofessor/opt-certs-2026-12/059163751e408b5b9ebebb0ce750ddda023480d0/C_9a_v2
D=https://raw.githubusercontent.com/theslyprofessor/c7-shannon-capacity-c9a/8c3d9778e2ace149828f429f8b56c2635d6d86a9/data
mkdir -p data
for f in verify_c9a_v2.py layout_v2.json side_patch.json mira_sides.json; do curl -fsSL -o "$f" "$T/$f"; done
for f in bpz_seed.json rules.json exchanges.txt rectangles.json.gz certificate.json; do curl -fsSL -o "data/$f" "$D/$f"; done
shasum -a 256 -c <<'SUMS'
3bf59186d05a673a77b8f9530e0aec08e5d9ad252c4b39c2f8d633d9acd6ce30  verify_c9a_v2.py
c022619ffaeb5963fd3ebe3a9f619ee976868bf1432d8bbeb3c9a5c4edcad667  layout_v2.json
9b1354147e6bfff86a81f0ce3651dd06c7651f79125fab147e5788b4203ecedc  side_patch.json
39e6fe7d71f208f5716c07d3b31298fd749ad8ab2e65a18b0d6323b2d77fc1d1  mira_sides.json
fc10630c2b33803fbac4987fb3d195cfa0c7af308e1cc46a66a0f39e74fdc5e8  data/bpz_seed.json
074adea9b28907e5a14cb40a1f7f34509e6c0a99d103ad915cd8c6044e479e80  data/rules.json
6c51c1bb85045e7afb575f1d570ea9e13ac52211375a646f854b645b3c9be131  data/exchanges.txt
3ce42a57757da666b9ed07b705b023d28907be6bf02f97636f247e7f3092055c  data/rectangles.json.gz
e50245bf8d594265c91cc90c134feca20cec0a47618e0d6f308c0d1d8c73fcf1  data/certificate.json
9ea3334738d64c3e0c8a982f6a8a16156f02e256b7d8d409c451d81f15febd1a  retuned.json
SUMS
