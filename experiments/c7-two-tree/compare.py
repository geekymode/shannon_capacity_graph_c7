"""Reconstruct the comparison cases and bracket each threshold by one integer unit."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import runpy
import tempfile

from cosine import rounded_solvers
from replay import HERE, NUM, DEN, inputs, pinned, verify


def cases(original, trial):
    yield 'original', original, 325885710741, 10**11

    transfer = deepcopy(original)
    # Six products needed by the three-tree version are absent from the final graph.
    delta = json.loads(pinned(
        (HERE / 'transfer.json').read_bytes(),
        'b60dcbee300bcc2cf2f72e02747e268d01a1c210b44e221744eeb2a8c4c231b0',
        'transfer comparison',
    ))
    transfer['public'] = trial['public'] + delta['extra']
    transfer['rows'] = trial['rows'][:1] + delta['rows'] + trial['rows'][3:]
    assert [[s for _, s in r] for r in transfer['rows']] == [
        [s for _, s in r] for r in original['rows']
    ]
    yield 'public only', transfer, 325885711284031, DEN

    two = deepcopy(trial)
    for (n, table), (m, previous) in zip(two['later'], original['later'], strict=True):
        assert n == m
        table[3:] = previous[3:]
    yield 'two trees', two, 325885748423143, DEN

    compact = deepcopy(trial)
    compact['public'] = original['public']
    compact['rows'] = deepcopy(original['rows'])
    # Relabel the width-four pattern using only the old width-two and width-three nodes.
    keys = list(dict(original['rows'][3]))
    for k in (1, 2):
        old = list(dict(original['rows'][k]))
        lookup = dict(zip(keys, (old[i] for i in (2, 1, 0, 5, 6, 5, 4, 7)), strict=True))
        compact['rows'][k] = [[lookup[i], t] for i, t in original['rows'][3]]
    compact_graph(compact)
    assert len(compact['public']) == 274
    yield 'compact', compact, 325885748670408, DEN
    yield 'refitted', trial, NUM, DEN


def compact_graph(doc):
    """Keep one copy of each reachable set or union of products."""
    public, mapping, unique = [], {}, {}

    def add(i):
        if i < 0:
            return i
        if i not in mapping:
            node = doc['public'][i]
            key = (tuple(sorted((add(a), add(b)) for a, b in node))
                   if isinstance(node[0], list) else tuple(sorted(node)))
            if key not in unique:
                unique[key] = len(public)
                public.append(key)
            mapping[i] = unique[key]
        return mapping[i]

    doc['rows'] = [[[add(i), s] for i, s in group] for group in doc['rows']]
    doc['public'] = public


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('local', type=Path, nargs='?')
    parser.add_argument('--both', action='store_true', help='also run both verifiers for each case')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Enable assertions')
    with tempfile.TemporaryDirectory() as td:
        directory = Path(td)
        original, trial = inputs(directory, args.local)
        checker = runpy.run_path(str(directory / 'iter_check.py'))
        checker['laws']()
        floor, ceil_neg, scale = rounded_solvers(checker)
        for name, data, num, den in cases(original, trial):
            mass = checker['physical'](data)
            lo = floor(data, mass, num, den, 51, False)[0][0] - scale
            hi = -ceil_neg(data, mass, num + 1, den, 51, False)[0][0] - scale
            assert lo > 0 > hi
            print(f'{name:<12}  {num}/{den}  {len(mass)} nodes  {sum(map(len, data["rows"]))} rows',
                  lo, hi, flush=True)
            if args.both:
                verify(directory, data, num, den)


if __name__ == '__main__':
    main()
