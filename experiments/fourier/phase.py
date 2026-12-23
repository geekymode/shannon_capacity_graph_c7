"""Rank cyclic shifts of five-letter C7 codes by the phase of each marginal."""

import argparse
import itertools
import json
from pathlib import Path
from time import process_time

import numpy as np

P = 7**5
D = (7,) * 5
RADIX = 7 ** np.arange(5)
DIGITS = (np.arange(P)[:, None] // RADIX % 7).astype(np.int16)
STEPS = np.array(list(itertools.product((-1, 0, 1), repeat=5)), dtype=np.int16)
PERM, SIGN = map(
    np.array,
    zip(
        *itertools.product(
            itertools.permutations(range(5)), itertools.product((1, -1), repeat=5)
        )
    ),
)
ROOT = Path(__file__).resolve().parents[2]


def balls(points):
    """The 243 confusable words for each input, including the input itself."""
    return ((DIGITS[points, None, :] + STEPS) % 7) @ RADIX


def closure(points):
    """Find the connected component under swaps of a single word."""
    todo = [frozenset(points)]
    seen = set(todo)
    neighborhoods = {}
    while todo:
        words = todo.pop()
        for x in words:
            if x not in neighborhoods:
                neighborhoods[x] = balls([x])[0]
        hoods = np.stack([neighborhoods[x] for x in words])
        counts = np.bincount(hoods.ravel(), minlength=P)
        assert (counts[list(words)] == 1).all()
        # A replacement outside the deleted word's neighborhood would have
        # to be open before deletion. This component has no such words.
        assert counts.min() > 0
        counts[list(words)] = 0
        for x, near in zip(words, hoods):
            for y in near[counts[near] == 1]:
                candidate = words - {x} | {int(y)}
                if candidate not in seen:
                    seen.add(candidate)
                    todo.append(candidate)
    fixed = set.intersection(*map(set, seen))
    movable = set().union(*seen) - fixed
    assert (len(seen), len(fixed), len(movable)) == (243, 357, 20)
    return np.array(sorted(fixed)), movable


def groups(points):
    edges = {x: set(balls([x])[0]) & points - {x} for x in points}
    remaining = set(points)
    components = []
    while remaining:
        group = set()
        todo = {min(remaining)}
        while todo:
            x = todo.pop()
            group.add(x)
            todo.update(edges[x] - group)
        components.append(sorted(map(int, group)))
        remaining -= group
    return components, edges


def target(movable):
    """Count how many outer edges would have both endpoints touched."""
    components, edges = groups(movable)
    assert [len(c) for c in components] == [4] * 5
    kernel = np.zeros(P, dtype=np.int16)
    for c in components:
        assert sorted(len(edges[x]) for x in c) == [1, 1, 2, 2]
        for x in c:
            if len(edges[x]) == 1:
                (y,) = edges[x]
                a, b = balls([x, y])
                kernel[np.intersect1d(a, b)] += 1
    return kernel


def marginal(values, h):
    # Each column of DIGITS is an independent copy of Z/7.
    return np.array(
        [np.fft.fft(np.bincount(col, weights=values))[h] for col in DIGITS.T]
    )


def guide(core, kernel, h):
    x = marginal(np.bincount(core, minlength=P), h)[PERM]
    y = marginal(kernel, h)
    phase = np.where(SIGN == 1, x.conj(), x) * y
    # Minimize the sum of five cosines by minimizing each separately.
    score = (phase[:, :, None] * np.exp(2j * np.pi * h * np.arange(7) / 7)).real
    return score.argmin(axis=2) @ RADIX


def image(core, i, t):
    return ((DIGITS[core][:, PERM[i]] * SIGN[i] + DIGITS[t]) % 7) @ RADIX


def check(core, kernel, shifts):
    return {
        (i, int(t)) for i, t in enumerate(shifts) if not kernel[image(core, i, t)].any()
    }


def exhaustive(core, kernel):
    """Full cross-correlation. Check the zeroes again in integer coordinates."""
    from scipy.fft import irfftn, rfftn

    k = rfftn(kernel.astype(float).reshape(D))
    hits = set()
    error = 0.0
    for i in range(len(PERM)):
        x = np.bincount(image(core, i, 0), minlength=P)
        raw = irfftn(rfftn(x.reshape(D)).conj() * k, s=D).ravel()
        counts = np.rint(raw)
        error = max(error, float(np.max(abs(raw - counts))))
        assert counts.min() >= 0
        for t in np.flatnonzero(counts == 0):
            assert not kernel[image(core, i, t)].any()
            hits.add((i, int(t)))
    assert error < 1e-7
    print(f'Maximum distance to an integer {error:.3g}')
    return hits


def exact(core, kernel):
    """Each bit t says whether a word x may be translated by t."""
    allowed = (kernel == 0).reshape(D)
    masks = []
    for x in DIGITS:
        # Coordinates are stored least significant first.
        ok = np.roll(allowed, -x[::-1], axis=range(5))
        masks.append(int.from_bytes(np.packbits(ok, bitorder='little'), 'little'))
    hits = set()
    for i in range(len(PERM)):
        shifts = (1 << P) - 1
        for x in image(core, i, 0):
            shifts &= masks[x]
            if not shifts:
                break
        while shifts:
            t = shifts.bit_length() - 1
            hits.add((i, t))
            shifts ^= 1 << t
    return hits


def inputs():
    atoms = json.loads((ROOT / 'matching-split-9a/plan.json').read_bytes())['atoms']
    core, movable = closure(atoms['B'] + atoms['H'])
    other, moved = closure(atoms['A'] + atoms['D'] + atoms['N'])
    patches, edges = groups(movable | moved)
    assert [len(g) for g in patches] == [6] * 5
    return core, target(movable), other, patches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--full',
        action='store_true',
        help='check all shifts by integer masks and SciPy FFT',
    )
    args = parser.parse_args()
    core, kernel, other, patches = inputs()
    print(f'{len(PERM)} orientations, {P} shifts each, {len(PERM) * P} candidates')
    reference = None
    for h in (1, 2, 3, 0):
        start = process_time()
        # Magnitudes are invariant under translation. Break all ties randomly.
        shifts = (
            guide(core, kernel, h)
            if h
            else np.random.default_rng(7112026).integers(P, size=len(PERM))
        )
        hits = check(core, kernel, shifts)
        label = f'harmonic {h}' if h else 'random ties'
        print(
            f'{label:12} {len(hits):2} hits in {process_time() - start:.3f} CPU seconds'
        )
        if h == 1:
            reference = hits
        if h == 2:
            assert hits == reference
    distinct = {tuple(sorted(image(core, i, t))) for i, t in reference}
    assert (len(reference), len(distinct)) == (40, 8)
    assert tuple(other) in distinct
    print('The eight images include the second 357-word core.')
    if args.full:
        start = process_time()
        assert exact(core, kernel) == reference
        print(f'All integer masks agree in {process_time() - start:.3f} CPU seconds')
        start = process_time()
        assert exhaustive(core, kernel) == reference
        print(f'Full FFT agrees in {process_time() - start:.3f} CPU seconds')
    print('Five groups of movable words', patches)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
