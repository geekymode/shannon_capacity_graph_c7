"""Reproduce the first coordinated edits on the two-factor products."""

from functools import cache
from itertools import combinations
import json
from pathlib import Path

from ortools.sat.python import cp_model

from phase import ROOT, balls, inputs

plan = json.loads((ROOT / 'matching-split-9a/plan.json').read_bytes())
r = plan['refinement']
data = json.loads(Path(__file__).with_name('local.json').read_bytes())
codes = {k: set(v) for k, v in (plan['atoms'] | r['additional']).items()}
products = {
    c: [
        [r['nodes'][a] if a >= 0 else '*', r['nodes'][b] if b >= 0 else '*']
        for a, b in r['nodes'][i]
    ]
    for c, i in r['roots'][1].items()
}
# A wildcard prefix needs no edit. Its suffix still protects all incident products.
rows = [
    (c, a, b) for c, terms in (products | data['helpers']).items() for a, b in terms
]
price = data['prices']
mask = {int(x): m for x, m in data['masks'].items()}


@cache
def near(name):
    return set(balls(sorted(codes[name])).ravel())


def separated(a, b):
    return '*' not in (a, b) and codes[a].isdisjoint(near(b))


def obligations():
    """A pair still needs separation if its right factors can meet."""
    graph = [{i} for i in range(len(rows))]
    for (i, (c, a, b)), (j, (d, x, y)) in combinations(enumerate(rows), 2):
        if c != d and ''.join(sorted(c + d)) not in data['edges']:
            continue
        if not separated(b, y):
            assert separated(a, x)
            graph[i].add(j)
            graph[j].add(i)
    return graph


def utility(i, z):
    c, _, b = rows[i]
    p, h = price[c]
    if b == '*':
        return p * 3.25885254561465**5
    even, odd = data['hist'][b]
    only_odd = {1: odd, 2: even, 3: 0}[mask[z]]
    return p * len(codes[b]) + (h - p) * only_odd


def solve(group, adj):
    """Each variable says whether one occurrence keeps or adds one word."""
    original = [codes.get(a, set()) for _, a, _ in rows]
    free = {i for i, (c, a, _) in enumerate(rows) if c in price and a != '*'}
    fixed = [s - group if i in free else s for i, s in enumerate(original)]
    touch = {z: set(balls([z])[0]) for z in group}
    m = cp_model.CpModel()
    x = {}
    for i in sorted(free):
        allowed = [
            z
            for z in sorted(group)
            if all(touch[z].isdisjoint(fixed[j]) for j in adj[i])
        ]
        assert (original[i] & group).issubset(allowed)
        for z in allowed:
            x[i, z] = m.new_bool_var('')
        if not fixed[i]:
            m.add(sum(x[i, z] for z in allowed) >= 1)
    for (i, z), (j, w) in combinations(x, 2):
        if j in adj[i] and w in touch[z]:
            m.add_at_most_one(x[i, z], x[j, w])
    scale = 1e12 / max(utility(i, z) for i, z in x)
    m.maximize(
        sum(
            (round(scale * utility(i, z)) + (8 if z in original[i] else -8)) * v
            for (i, z), v in x.items()
        )
    )
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = 5
    status = solver.solve(m)
    assert status == cp_model.OPTIMAL, solver.status_name(status)
    gain = 0.0
    for (i, z), v in x.items():
        if solver.value(v):
            fixed[i].add(z)
        gain += (solver.value(v) - (z in original[i])) * utility(i, z)
    # Check the proposed codes without using solver variables or the filtered domains.
    for i in free:
        assert fixed[i]
        for z in fixed[i] & group:
            for j in adj[i]:
                assert touch[z].isdisjoint(fixed[j] - ({z} if j == i else set()))
    return gain, sum(s != t for s, t in zip(original, fixed, strict=True))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    groups = inputs()[-1]
    assert set(mask) == set().union(*groups)
    adj = obligations()
    total = 0.0
    for group in groups:
        gain, edits = solve(set(group), adj)
        print(
            group,
            'changed occurrences',
            edits,
            'estimated gain (1e-12)',
            round(gain, 7),
        )
        total += gain
    assert abs(total - 49.51473367) < 1e-5
    print('Total estimated gain (1e-12)', round(total, 7))
