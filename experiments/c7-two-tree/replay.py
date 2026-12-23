"""Check the two-tree certificate with both unchanged iterated-code verifiers."""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / 'c7-iter51'
REV = 'c59c1cd47f37592ab201237984a53ed03434d751'
URL = f'https://raw.githubusercontent.com/champagnej/c7-matching-9a/{REV}/iterated/'
PINS = {
    'iter.json': '9d667e11996c5b85f21221d6644a7f6e9c517f8d2893cb6bb1babf1905e297b9',
    'iter_check.py': '14fb2e347f44e28784f96bca1e609a56ac5ae6c97e46ac608c4915b7a1e5661c',
    'iter_audit.py': '034884441368702005b823c6764ab100952f7e59472badb6762caf62875abe26',
}
PARENT_SHA = '9dc9cba70417f7f46f3f69e048ce01603acb3ec7bef432e11ff00a65d3666308'
TRIAL_SHA = '7c7d5bd849f972c34ce6ee9ab143dfbb1034bf1521a94ef734affb385f84cf60'
NUM, DEN = 325885749276528, 10**14


def pinned(raw, digest, name):
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f'Wrong SHA-256 for {name}')
    return raw


def inputs(directory, local):
    for name, digest in PINS.items():
        if local:
            raw = (local / name).read_bytes()
        else:
            with urlopen(URL + name, timeout=60) as response:
                raw = response.read()
        (directory / name).write_bytes(pinned(raw, digest, name))

    original = json.loads((directory / 'iter.json').read_bytes())
    base = json.loads(pinned((PARENT / 'schedule.json').read_bytes(), PARENT_SHA, 'parent schedule'))
    trial = json.loads(pinned((HERE / 'schedule.json').read_bytes(), TRIAL_SHA, 'new schedule'))
    original['inner'][1] = base['forest']
    original['later'] = base['later']
    assert base['yz'] == original['yz'] == 5
    assert (trial['numerator'], trial['denominator']) == (NUM, DEN)
    candidate = deepcopy(original)
    for key in ('public', 'rows', 'trees', 'later'):
        candidate[key] = trial[key]
    assert len(candidate['public']) == 4057
    assert list(map(len, candidate['rows'])) == [34] + [14] * 10
    assert candidate['start'] == 1 and [n for n, _ in trial['later']] == [40, 1, 6, 2, 1]
    return original, candidate


def verify(directory, data, num, den):
    (directory / 'new.json').write_text(json.dumps(data))
    for script in ('iter_check.py', 'iter_audit.py'):
        subprocess.run(
            [sys.executable, '-I', '-B', '-S', script, 'new.json', str(num), str(den), '51'],
            cwd=directory, check=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('local', type=Path, nargs='?', help='pinned iterated directory')
    parser.add_argument('--lean', type=Path, help='create a fresh Lean verification directory')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Enable assertions')
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        _, trial = inputs(work, args.local)
        verify(work, trial, NUM, DEN)
        if args.lean:
            from prepare_lean import prepare

            prepare(trial, args.lean, PARENT / 'lean', NUM, DEN)


if __name__ == '__main__':
    main()
