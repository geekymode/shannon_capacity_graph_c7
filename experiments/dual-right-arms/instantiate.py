"""Build a separate C7Lean source tree with the 3.2588531940278 dual-right-arm schedule and 24,020-letter costs."""
from pathlib import Path
import shutil
import subprocess
import sys

trial, destination = [Path(arg).resolve() for arg in sys.argv[1:]]
source = Path(__file__).resolve().parents[2] / 'C7Lean'
shutil.copytree(source, destination, ignore=shutil.ignore_patterns('.lake', '__pycache__'))


def replace(file, old, new, count=1):
    path = destination / file
    text = path.read_text()
    if text.count(old) != count:
        raise ValueError(f'Unexpected source in {file}')
    path.write_text(text.replace(old, new))


for name in ('generate_front.py', 'generate_coupled.py'):
    replace(name, '2bb9ad9cec149cc3c59494aa810f8c1b8199cbeaf23bb829948b06adeec9a149',
            '56d4aeececbd21d0685bb1d3dd86bc3cd656ee9793702eabafff898693b432a7')
replace('generate_coupled.py',
        'a432621409dbe9395797bbb787154af0e59122af695c0604dcf5f9498455f1b7',
        'b7cc9c83f500bce46c108066935a23a17a0a36e5148618ce3fa23498011a6fdb')
replace('Seven/FrontLayer.lean', '325885255932 / 100000000000', '32588531940278 / 10000000000000', 1)
replace('Seven/FrontLayer.lean', '3258852559320000000000000000000', '3258853194027800000000000000000', 1)
# Dual right-branch allocation uses the exact same 4 regions / 24,020 letters per block.
replace('Seven/LayerBound.lean', '2100', '24020', 2)
for script, data in [('generate_front.py', trial / 'schedule.json'),
                     ('generate_coupled.py', trial)]:
    subprocess.run([sys.executable, '-B', script, str(data)], cwd=destination, check=True)
print('PASS exported 3.2588531940278 Lean instance with 24020-letter costs')
