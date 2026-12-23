"""Recover 55 orbit powers using 19 representatives and integer distance counts."""

import argparse
from itertools import combinations
from statistics import median
from time import process_time

import numpy as np

from phase import balls, DIGITS, RADIX
from signatures import BIN, CORE, EXTRA, FULL, KEY, MODES, SIZE, power


def twice(label):
    return ''.join(sorted(label.translate(str.maketrans('123', '231'))))


def conjugate(coeffs):
    """Substitute u -> 2 - u², reducing modulo u³ - u² - 2u + 1."""
    a, b, d = coeffs.T
    return np.stack([a + 2*b + 3*d, d, -b-d], axis=1)


def direct(label):
    # Sum seventh roots over this frequency orbit for each distance class.
    k = DIGITS[BIN == MODES.index(label) + 1]
    residues = DIGITS[KEY] @ k.T % 7
    h = [(residues == j).sum(axis=1) for j in range(4)]
    return np.stack([h[0] - 2*h[1] + h[2], h[2] - h[3], h[1] - h[2]], axis=1)


def transform():
    tables = {}
    for m in MODES:
        if m in tables:
            continue
        tables[m] = direct(m)
        n = twice(m)
        if n != m:
            tables[n] = conjugate(tables[m])
            tables[twice(n)] = conjugate(tables[n])
    return tables


def distances(x, y):
    diff = (DIGITS[x, None, :] - DIGITS[y]) % 7
    return BIN[diff @ RADIX]


def profiles():
    # Compute all interactions with the 357-word core just once.
    fixed = np.bincount(distances(CORE, CORE).ravel(), minlength=len(KEY))
    cross = {v: 2*np.bincount(distances([v], CORE).ravel(), minlength=len(KEY)) for v in EXTRA}
    pairs = [(x, y) for x, y in combinations(sorted(EXTRA), 2) if y not in balls([x])[0]]
    for group in (pairs, FULL):
        for movable in group:
            a = np.array(movable)
            hist = sum((cross[v] for v in a), fixed)
            hist += np.bincount(distances(a, a).ravel(), minlength=len(KEY))
            yield np.r_[CORE, a], hist


def powers(table):
    matrix = np.stack([table[m] for m in MODES], axis=1).reshape(len(KEY), -1)
    u = 2*np.cos(np.pi/7)
    for code, hist in profiles():
        coeffs = (hist @ matrix).reshape(-1, 3)
        yield code, hist, (coeffs @ [1, u, u*u]) / (len(code)*SIZE[1:])


def benchmark():
    codes = [code for code, _ in profiles()]
    times = [[], [], []]
    for rep in range(6):  # Rotate order and discard the warmup.
        for pos in range(3):
            method = (pos + rep) % 3
            start = process_time()
            if method == 0:
                ref = np.array([power(code)[0] for code in codes])
            else:
                table = transform() if method == 2 else {m: direct(m) for m in MODES}
                values = np.array([p for _, _, p in powers(table)])
            elapsed = process_time() - start
            if method:
                assert np.max(abs(ref - values)) < 1e-9
            if rep:
                times[method].append(elapsed)
    for name, samples in zip(['FFT and inverse', '55 direct', '19 direct'], times):
        print(f'{name:16} {median(samples):.4f} CPU seconds')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--time', action='store_true', help='compare methods on all 418 codes')
    args = parser.parse_args()
    table = transform()
    assert set(table) == set(MODES)
    assert [m for m in MODES if twice(m) == m] == ['123']
    for m in MODES:
        assert np.array_equal(table[m], direct(m))
        assert np.array_equal(conjugate(table[m]), table[twice(m)])
    print('PASS 18 triples and one fixed orbit, all 55 integer transforms match')
    seen = set()
    for i, (code, hist, values) in enumerate(powers(table), 1):
        ref, _, signature = power(code)
        assert hist[0] == len(code) and hist.sum() == len(code)**2
        assert hist.astype('<i4').tobytes() == signature
        assert max(abs(values-ref)) < 1e-9
        seen.add(signature)
    assert i == 418 and len(seen) == 66
    print('PASS all 22990 orbit powers for 418 codes, 66 distinct distance profiles')
    if args.time:
        benchmark()
