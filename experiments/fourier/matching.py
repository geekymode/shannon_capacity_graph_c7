"""Test role-specific spectra against exact partner counts, within one seed family."""

from collections import Counter
from functools import reduce
from itertools import combinations
from operator import or_

import numpy as np
from scipy.stats import spearmanr

from phase import balls, check, closure, guide, image, target
from signatures import (
    ATOMS,
    CORE,
    EXTRA,
    FULL,
    MODES,
    completion_stats,
    openings,
    power,
)


def bits(words):
    return sum(1 << int(x) for x in words)


def alignments():
    kernel = target(EXTRA)
    hits = check(CORE, kernel, guide(CORE, kernel, 1))
    other, mobile = closure(ATOMS['A'] + ATOMS['D'] + ATOMS['N'])
    focused = bits(other)
    pools = {}
    for i, t in sorted(hits):
        c = bits(image(CORE, i, t))
        if c in pools:
            continue
        moved = image(np.array(sorted(EXTRA)), i, t)
        if c == focused:
            assert set(moved) == mobile
        columns = image(FULL.ravel(), i, t).reshape(FULL.shape)
        pools[c] = [c | bits(x) for x in columns]
    assert len(pools) == 8 and focused in pools
    assert len(set().union(*pools.values())) == 8 * 243
    return pools, focused


def count(pools, focused, h, shortlist=None):
    """An ordered triple (U,V,X) works here if X has no double contact."""
    clouds = {x: bits(balls([x])[0]) for x in EXTRA}
    copies = list(map(frozenset, FULL))
    left = np.zeros(243, int)
    aux = np.zeros(243, int)
    shared = Counter()
    split = Counter()
    pairs = 0
    for i, j in combinations(range(243), 2):
        if shortlist is not None and not (shortlist[0][i] and shortlist[0][j]):
            continue
        u, v = copies[i], copies[j]
        common = u & v
        if len(common) != 10 - h:
            continue
        pairs += 2
        p = reduce(or_, (clouds[x] for x in u - v))
        q = reduce(or_, (clouds[x] for x in v - u))
        forbidden = p & q
        for c, variants in pools.items():
            if forbidden & c:
                continue
            for z, x in enumerate(variants):
                if shortlist is not None and not shortlist[1][z]:
                    continue
                if x & forbidden:
                    continue
                left[i] += 1
                left[j] += 1
                if c == focused:
                    aux[z] += 2
                shared[common] += 2
                a, d = (x & q).bit_count(), (x & p).bit_count()
                split[a, d] += 1
                split[d, a] += 1
    assert left.sum() == sum(shared.values()) == sum(split.values())
    return pairs, left, aux, shared, split


def stats(x, y):
    return ', '.join(
        f'{m} {spearmanr(x[:, MODES.index(m)], y).statistic:+.4f}'
        for m in ['3', '13', '22222']
    )


def shortlist(values, swaps):
    # Take up to ten from each swap count, retaining all ties at the cutoff.
    keep = np.zeros(len(values), bool)
    for n in np.unique(swaps):
        idx = np.flatnonzero(swaps == n)
        keep[idx] = values[idx] >= np.sort(values[idx])[-min(10, len(idx))]
    return keep


def concordance(values, swaps, y):
    a, b = np.where((swaps[:, None] == swaps) & (y[:, None] > 0) & (y == 0))
    diff = np.round(values[a] - values[b], 8)
    return len(a), 0.5 + 0.5 * np.sign(diff).mean()


def main():
    assert set(openings(CORE)) == EXTRA
    pools, focused = alignments()
    full = [np.r_[CORE, row] for row in FULL]
    ref = [set(row) for row in full]
    for side, touched in [('H', 'D'), ('V', 'A')]:
        assert set(ATOMS['B'] + ATOMS[side]) in ref
        cloud = set(balls(ATOMS[side]).ravel())
        assert cloud.intersection(ATOMS['A'] + ATOMS['D'] + ATOMS['N']) == set(
            ATOMS[touched]
        )
    spectra = [power(x) for x in full]
    x = np.stack([p for p, _, _ in spectra])
    swaps = np.array([(np.isin(FULL, row).sum(axis=1) == 9).sum() for row in FULL])
    print('367 words, distinct distance profiles', len({s for _, _, s in spectra}))
    print('One-word swaps', stats(x, swaps))
    mixed = x[:, MODES.index('13')]
    selected = [shortlist(v, swaps) for v in (-mixed, mixed)]
    print('Screened counts', [int(s.sum()) for s in selected])
    for h in [8, 7, 6, 9, 10]:
        pairs, left, aux, shared, split = count(pools, focused, h)
        print(f'h={h}, {pairs} ordered pairs, {left.sum()} compatible triples')
        for label, y, score in [('left', left, -mixed), ('auxiliary', aux, mixed)]:
            if y.any():
                s = swaps[y > 0]
                print(label, 'positive', len(s), 'swaps', (min(s), max(s)), stats(x, y))
                print(
                    'Equal-swap comparisons and accuracy', *concordance(score, swaps, y)
                )
        if left.any():
            first = [selected[0], np.ones(len(FULL), bool)]
            tested, saved, _, _, _ = count(pools, focused, h, first)
            print(
                'First two codes only',
                tested,
                'pairs,',
                tested * len(pools) * len(FULL),
                'triples, retained',
                saved.sum(),
            )
            if h == 8:
                assert (tested, saved.sum()) == (110, 340)
            tested, saved, _, _, counts = count(pools, focused, h, selected)
            print(
                'Shortlist',
                tested * 8 * selected[1].sum(),
                'of',
                pairs * 8 * 243,
                'triples, retained',
                saved.sum(),
                'including',
                counts[19, 26],
                'at 19/26',
            )
            if h == 8:
                assert (
                    tested * len(pools) * selected[1].sum(),
                    saved.sum(),
                    counts[19, 26],
                ) == (50160, 320, 10)
        if h != 8:
            continue
        assert (pairs, left.sum(), split[19, 26]) == (1520, 340, 10)
        assert not np.any((left > 0) & (aux > 0))
        assert left[ref.index(set(ATOMS['B'] + ATOMS['H']))] == 8
        assert (
            aux[pools[focused].index(bits(ATOMS['A'] + ATOMS['D'] + ATOMS['N']))] == 50
        )
        sub = [
            frozenset((x, y))
            for x, y in combinations(sorted(EXTRA), 2)
            if y not in balls([x])[0]
        ]
        small = [np.r_[CORE, sorted(t)] for t in sub]
        counts = np.array([completion_stats(row)[0] for row in small])
        assert all(n == sum(t.issubset(r) for r in FULL) for t, n in zip(sub, counts))
        links = np.array([shared[t] for t in sub])
        sig = [power(row) for row in small]
        a = np.stack([s[0] for s in sig])
        print('359 words, distinct distance profiles', len({s[2] for s in sig}))
        print('Completions', stats(a, counts))
        print('Partners', stats(a, links))
        best = [set(r) for r in small].index(set(ATOMS['B']))
        assert counts[best] == counts.max() == 108 and links[best] == links.max() == 16
        print(
            'Joint counts (extensions, partners)',
            Counter(zip(counts.tolist(), links.tolist())),
        )
        print(
            'Dominant pair share',
            np.mean([s[1] for s in sig]) / (16 * a[:, MODES.index('22222')].mean()),
        )


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
