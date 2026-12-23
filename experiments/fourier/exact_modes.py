"""Rank two Fourier orbits exactly in the real seventh cyclotomic field."""

from itertools import combinations

import numpy as np
from scipy.stats import spearmanr

from matching import alignments, count, shortlist
from phase import balls, DIGITS
from signatures import CORE, EXTRA, FULL, completion_stats


def signature(points, modes):
    """Sum |F(k)|² as a + b*u + d*u² over k in modes, with u = 2*cos(pi/7)."""
    phase = DIGITS[points] @ modes.T % 7
    counts = np.stack([(phase == v).sum(axis=0) for v in range(7)])
    h = [int((counts * np.roll(counts, j, axis=0)).sum()) for j in range(4)]
    return h[0] - 2 * h[1] + h[2], h[2] - h[3], h[1] - h[2]


def bounds(coefs):
    # Isolate the largest root of u³ - u² - 2u + 1 by integer bisection.
    n = 1 << 48
    lo, hi = 3*n//2, 2*n
    while hi - lo > 1:
        x = (lo + hi) // 2
        if x**3 - x*x*n - 2*x*n*n + n**3 < 0:
            lo = x
        else:
            hi = x
    a, b, d = coefs
    linear = [b*lo*n, b*hi*n]
    quad = [d*lo*lo, d*hi*hi]
    return a*n*n + min(linear) + min(quad), a*n*n + max(linear) + max(quad)


def rank(codes, mode):
    digits = np.sort(np.minimum(DIGITS, 7 - DIGITS), axis=1)
    modes = DIGITS[(digits == [0] * (5-len(mode)) + mode).all(axis=1)]
    sig = [signature(points, modes) for points in codes]
    items = sorted(set(sig), key=bounds)
    for u, v in zip(items, items[1:]):
        assert bounds(u)[1] < bounds(v)[0]
    print(len(codes), 'codes, orbit', mode, 'frequencies', len(modes), 'distinct powers', len(items))
    return np.array([items.index(s) for s in sig])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    partial = [np.r_[CORE, x, y] for x, y in combinations(sorted(EXTRA), 2) if y not in balls([x])[0]]
    r3 = rank(partial, [3])
    extensions = [completion_stats(p)[0] for p in partial]
    print('P3 vs completions', round(spearmanr(r3, extensions).statistic, 6))
    r13 = rank([np.r_[CORE, p] for p in FULL], [1, 3])
    swaps = np.array([(np.isin(FULL, row).sum(axis=1) == 9).sum() for row in FULL])
    pools, focused = alignments()
    hits = count(pools, focused, 8)[1]
    i, j = np.where((swaps[:, None] == swaps) & (hits[:, None] > 0) & (hits == 0))
    assert len(i) == 1620 and np.all(r13[i] < r13[j])
    kept = [shortlist(-r13, swaps), np.ones(len(FULL), bool)]
    pairs, found, *_ = count(pools, focused, 8, kept)
    assert (pairs, found.sum(), hits.sum()) == (110, 340, 340)
    print('PASS 1620 strict P13 orderings and 340 hits in', pairs*8*243, 'triples')
