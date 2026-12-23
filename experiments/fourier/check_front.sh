#!/bin/sh
# Build private copies so the earlier menus and their proof stay reproducible.
set -eu
cd "$(dirname "$0")/../../C7Lean"
modules="FrontData Front FrontLayer Reservations StepLaw Adaptive CoupledData Coupled Compile ModeLaw RoleTrace"
python3 -B - "$1" "$2" $modules <<'PY'
import json
from pathlib import Path
import sys

import generate_front

raw = Path(sys.argv[1]).read_bytes()
out = Path(sys.argv[2])
modules = sys.argv[3:]
generate_front.SCHEDULE_SHA256 = 'e11d6297caa78a3bebefe89547d1ffe66702b3d9a308d320a4d84ba17293f724'
data = generate_front.export(raw).decode()
num = json.loads(raw)['numerator']
assert num == 3258852560175694000000000000000
print('Checking the refitted 107 menus and numerator', num)
for name in modules:
    text = data if name == 'FrontData' else Path(f'Seven/{name}.lean').read_text()
    if name == 'FrontLayer':
        old = '325885255932 / 100000000000'
        assert text.count(old) == text.count('3258852559320000000000000000000') == 1
        text = text.replace(old, f'{num // 10**15} / 1000000000000000')
        text = text.replace('3258852559320000000000000000000', str(num))
        text += '\n#print axioms Seven.Front.rate_eq\n'
    # Only import paths change in the downstream proofs.
    for dep in modules:
        text = text.replace(f'import Seven.{dep}\n', f'import Fourier{dep}\n')
    (out / f'Fourier{name}.lean').write_text(text)
PY
lake build Seven.LayerBound Seven.SharedDraw
lake env sh -ec '
    d=$1
    shift
    export LEAN_PATH="$d:$LEAN_PATH" LEAN_NUM_THREADS=1
    for name do
        lean -j1 -R "$d" -o "$d/Fourier$name.olean" "$d/Fourier$name.lean"
        leanchecker -v "Fourier$name"
    done
' sh "$2" $modules
