"""Rebuild the width-six example from its shared prefix and two-factor suffixes."""

import json
from itertools import combinations, product
from pathlib import Path

from phase import ROOT, balls

here = Path(__file__).resolve().parent
plan = json.loads((ROOT / 'matching-split-9a/plan.json').read_bytes())
v8 = json.loads((ROOT / 'matching-v8-graph/graph.json').read_bytes())['additional']
codes = (
    plan['atoms'] | plan['refinement']['additional']
    | {'v8_' + key: words for key, words in v8.items()}
    | json.loads((here / 'graph.json').read_bytes())['additional']
)
factors = {
    'A1': ('D', 'D'),
    'A2': ('v8_a2', 'D'),
    'A3': ('v8_a2', 'v8_a2'),
    'A4': ('D', 'v8_a2'),
    'B1': ('fourier_1041', 'D'),
    'B2': ('q2x196', 'fourier_1006'),
    'B3': ('v8_slice453', 'v8_a2'),
    'B4': ('fourier_1034', 'q2x195'),
    'B5': ('fourier_1028', 'q2x196'),
}
near = {t: set(balls(codes[t]).ravel()) for t in set.union(*map(set, factors.values()))}
pieces = {i: set(product(codes[a], codes[b])) for i, (a, b) in factors.items()}
edges = [(i, j) for i, j in combinations(factors, 2)
         if all(not near[x].isdisjoint(codes[y]) for x, y in zip(factors[i], factors[j]))]
assert len(edges) == 9 and all(i[0] != j[0] for i, j in edges)
solutions = {}
for selected in product((False, True), repeat=len(pieces)):
    keep = frozenset(i for i, ok in zip(pieces, selected) if ok)
    if all(i not in keep or j not in keep for i, j in edges):
        solutions[keep] = sum(len(pieces[i]) for i in keep)
left, right = (frozenset(i for i in pieces if i.startswith(s)) for s in 'AB')
assert {k for k, n in solutions.items() if n >= 2025} == {left, right}
before, after = (set.union(*(pieces[i] for i in side)) for side in (left, right))
assert len(before) == len(after) == 2025 and len(before & after) == 2017
masks = json.loads((here / 'local.json').read_bytes())['masks']


def parity(pairs):
    # Masks 1 and 2 fix one parity. Mask 3 permits both.
    fixed = [(masks[str(x)], masks[str(y)]) for x, y in pairs]
    return [sum((a != b) == odd for a, b in fixed if 3 not in (a, b)) for odd in (0, 1)]


assert parity(before - after) == [0, 4] and parity(after - before) == [4, 0]
print('PASS two maximum choices, 2017 common suffixes, +4 even-only and -4 odd-only')
print(' '.join(f'{i} -- {j}' for i, j in edges))
