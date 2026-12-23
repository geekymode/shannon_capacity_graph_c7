"""Specialize a clean copy of the iter51 Lean checks to the new input."""

from pathlib import Path
import shutil
import subprocess
import sys
import json
import tempfile

WEIGHT = 1000000000001411117407860456970055266291475117554083958388258


def replace(file, old, new, count=1):
    text = file.read_text()
    if text.count(old) != count:
        raise ValueError(f'Unexpected version of {file.name}')
    file.write_text(text.replace(old, str(new)))


def prepare(doc, dest, parent, num, den):
    dest = dest.resolve()
    shutil.copytree(parent, dest, ignore=shutil.ignore_patterns(
        '.lake', '*.olean', '*.ilean', '*.log', 'data.txt', '*.md', '*.py', '__pycache__',
    ))
    # Only the rational constants, two dimensions and expected integer change.
    for name in ('Iter52.lean', 'Families52.lean', 'Soundness52.lean'):
        replace(dest / name, '325885710741', num)
        replace(dest / name, '100000000000', den)
    replace(dest / 'Geometry52.lean', 'ws.size != 306', f'ws.size != {12 + len(doc["public"])}')
    rows = sum(map(len, doc['rows']))
    replace(dest / 'Geometry52.lean', 'rows.length != 214', f'rows.length != {rows}')
    replace(dest / 'Soundness52.lean', '.size = 306', f'.size = {12 + len(doc["public"])}', 3)
    replace(dest / 'Soundness52.lean', '3.25885710741', '3.25885749276528')
    replace(dest / 'Proof52.lean',
            '1000000000006684130917092687413294516342360896838228147235355', WEIGHT)
    # The original generator also checks the numerator and denominator.
    with tempfile.TemporaryDirectory() as td:
        temp = Path(td)
        generator = temp / 'gen.py'
        shutil.copyfile(parent / 'gen.py', generator)
        replace(generator, '325885710741', num)
        replace(generator, '100000000000', den)
        (temp / 'iter.json').write_text(json.dumps(doc))
        args = dict(numerator=num, denominator=den, yz=doc['yz'],
                    later=doc['later'], forest=doc['inner'][1])
        schedule = temp / 'schedule.json'
        schedule.write_text(json.dumps(args))
        result = subprocess.check_output(
            [sys.executable, '-I', '-B', '-S', generator, temp, schedule], cwd=dest,
        )
        assert int(result) == 134
