"""Power spectra and exact completion counts for the C7 seed comparison."""

from functools import cache
from itertools import combinations, product
import json

import numpy as np
from scipy.fft import fftn, ifftn

from phase import D, DIGITS, P, RADIX, ROOT, balls, closure, groups

ATOMS = json.loads((ROOT / 'matching-split-9a/plan.json').read_bytes())['atoms']
CORE, EXTRA = closure(ATOMS['B'] + ATOMS['H'])
PROFILE = np.sort(np.minimum(DIGITS, 7 - DIGITS), axis=1) @ RADIX
KEY, BIN, SIZE = np.unique(PROFILE, return_inverse=True, return_counts=True)
MODES = [''.join(str(x) for x in DIGITS[k] if x) for k in KEY[1:]]
# FFT uses last-index-fastest order. This index is unchanged by reversal.
PEAK = int(np.array([2, 5, 2, 5, 2]) @ RADIX)


def completions():
    """List every full extension of the common 357 words."""
    paths, edges = groups(EXTRA)
    options = [
        [(x, y) for x, y in combinations(t, 2) if y not in edges[x]] for t in paths
    ]
    assert all(len(opts) == 3 for opts in options)
    return np.array([sum(seq, ()) for seq in product(*options)])


FULL = completions()


@cache
def blocked(word):
    """Reuse the 243-word neighborhoods across codes with overlapping seeds."""
    mask = np.zeros(P, dtype=np.uint8)
    mask[balls([word])[0]] = 1
    return int.from_bytes(np.packbits(mask, bitorder='little'), 'little')


def openings(points):
    mask = 0
    for x in map(int, points):
        assert 0 <= x < P and not mask & (1 << x), 'input is not a code'
        mask |= blocked(x)
    raw = np.frombuffer(mask.to_bytes((P + 7) // 8, 'little'), dtype=np.uint8)
    return np.flatnonzero(np.unpackbits(raw, count=P, bitorder='little') == 0)


def completion_stats(points):
    """Count every independent eight-subset of the unblocked words."""
    assert len(points) == 359
    free = openings(points)
    x = DIGITS[free]
    dist = abs(x[:, None] - x[None, :])
    compatible = ((dist >= 2) & (dist <= 5)).any(axis=2)
    assert len(free) < 63
    masks = compatible @ (1 << np.arange(len(free)))

    @cache
    def count(pool, n):
        if n == 0:
            return 1
        if pool.bit_count() < n:
            return 0
        j = pool.bit_length() - 1
        return count(pool ^ (1 << j), n) + count(pool & int(masks[j]), n - 1)

    conflicts = (len(free) * (len(free) - 1) - int(compatible.sum())) // 2
    # Trace of the cubed compatibility matrix counts ordered legal triples.
    triples = int(np.trace(np.linalg.matrix_power(compatible.astype(int), 3))) // 6
    return count((1 << len(free)) - 1, 8), len(free), conflicts, triples


def power(points):
    """Return 55 orbit means and an integer key invariant under torus isometries."""
    raw = fftn(np.bincount(points, minlength=P).reshape(D))
    energy = abs(raw) ** 2
    corr = ifftn(energy).real.ravel()
    pairs = np.rint(corr)
    assert max(abs(corr - pairs)) < 1e-7
    assert pairs[0] == len(points) and pairs.sum() == len(points) ** 2
    signature = np.bincount(BIN, pairs).astype('<i4').tobytes()
    p = energy.ravel() / len(points)
    means = np.bincount(BIN, p) / SIZE
    return means[1:].round(10), float(p[PEAK]), signature
