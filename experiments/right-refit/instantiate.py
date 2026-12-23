"""Build a separate C7Lean source tree with the right-branch schedule and costs."""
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
            'e4f10f29008fa79eeaa6708f72fedadb2dbc33e7f696f6f47300e2fa6a955478')
replace('generate_coupled.py',
        'a432621409dbe9395797bbb787154af0e59122af695c0604dcf5f9498455f1b7',
        'b7cc9c83f500bce46c108066935a23a17a0a36e5148618ce3fa23498011a6fdb')
replace('Seven/FrontLayer.lean', '325885255932', '325885306574', 2)
# Champagne's right-branch allocation uses 24020 letters, including the
# original 2100. Charge the full amount in both the loss and the boundary.
replace('Seven/LayerBound.lean', '2100', '24020', 2)
for script, data in [('generate_front.py', trial / 'schedule.json'),
                     ('generate_coupled.py', trial)]:
    subprocess.run([sys.executable, '-B', script, str(data)], cwd=destination, check=True)
print('PASS exported 3.25885306574 Lean instance with 24020-letter costs')
