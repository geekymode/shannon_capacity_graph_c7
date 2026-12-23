"""Fit on one set of punctured codes, then score three disjoint sets of codes."""

import json
from itertools import combinations
from pathlib import Path

import numpy as np

from phase import balls
from signatures import CORE, EXTRA, FULL, MODES, completion_stats, power

N = 512
SCORES = [
    'conflicts',
    'peak',
    '22222',
    '3',
    'ridge',
    'conflicts+ridge',
    'conflicts+triples',
    'conflicts+triples+ridge',
]
# Columns in a measurement row
COUNT, FREE, EDGES, TRIPLES, PEAK, FIRST = range(6)


def measure(x):
    spectrum, spike, signature = power(x)
    return np.r_[completion_stats(x), spike, spectrum], signature


def sample(seed, seen, training=False):
    gen = np.random.default_rng(seed)
    for k in range(1, 9):
        rows = []
        for _ in range(4 * N):
            # Retain 357-k common words and 2+k movable words, hence 359.
            x = np.r_[
                gen.choice(CORE, 357 - k, replace=False),
                gen.choice(FULL[gen.integers(len(FULL))], 2 + k, replace=False),
            ]
            values, signature = measure(x)
            if not training and signature in seen:
                continue
            seen.add(signature)
            rows.append(values)
            if len(rows) == N:
                break
        assert len(rows) == N
        yield np.array(rows)


def center(group, values):
    values = values.copy()
    for g in np.unique(group):
        values[group == g] -= values[group == g].mean(axis=0)
    return values


def fit(train):
    """Unit ridge penalty on standardized within-opening-count residuals."""
    group = train[:, FREE]
    x = center(group, train[:, FIRST:])
    y = center(group, np.log(train[:, COUNT]))
    scale = np.maximum(x.std(axis=0), 1e-9)
    x /= scale
    return np.linalg.solve(x.T @ x + np.eye(x.shape[1]), x.T @ y) / scale


def evaluate(test, coefficients):
    n, opened, edges, triples, peak = test[:, :FIRST].T
    sig = test[:, FIRST:]
    scores = np.column_stack(
        (
            -edges,
            peak,
            sig[:, MODES.index('22222')],
            -sig[:, MODES.index('3')],
            sig @ coefficients,
        )
    )
    i, j = np.where((opened[:, None] == opened) & (n[:, None] > n))
    diff = np.round(scores[i] - scores[j], 8)
    credit = 0.5 + 0.5 * np.sign(diff)
    tied = edges[i] == edges[j]
    base, spectral = credit[:, 0], credit[:, -1]
    triple = 0.5 + 0.5 * np.sign(triples[i] - triples[j])
    credit = np.column_stack(
        (
            credit,
            np.where(tied, spectral, base),
            np.where(tied, triple, base),
            np.where(tied, np.where(triple == 0.5, spectral, triple), base),
        )
    )
    return dict(
        pairs=len(i),
        hits=credit.sum(axis=0).tolist(),
        double_ties=int(tied.sum()),
        double_hits=credit[tied].sum(axis=0).tolist(),
    )


def confirm(seen, weights, seed):
    results = []
    print('New sample', seed, *SCORES, flush=True)
    for k, (data, weight) in enumerate(
        zip(sample(seed, seen), weights, strict=True), 1
    ):
        r = evaluate(data, weight)
        results.append(r)
        print(k, r['pairs'], r['hits'], flush=True)
    for f, g in [('pairs', 'hits'), ('double_ties', 'double_hits')]:
        n = sum(x[f] for x in results)
        hits = np.sum([x[g] for x in results], axis=0)
        print(
            'Total',
            n,
            'correct',
            hits,
            'proportion',
            np.round(hits / n, 5) if n else '-',
        )
    return results


def main():
    # Keep all original 359-word codes and every signed or translated copy out of the tests.
    seen = {
        power(np.r_[CORE, x, y])[2]
        for x, y in combinations(sorted(EXTRA), 2)
        if y not in balls([x])[0]
    }
    weights = [fit(data) for data in sample(704367, seen, training=True)]
    print('Training finished', len(seen), 'distinct distance profiles', flush=True)
    trials = {
        str(seed): confirm(seen, weights, seed) for seed in [704368, 704370, 704371]
    }
    return dict(
        modes=MODES,
        scoring=SCORES,
        coefficients=np.array(weights).tolist(),
        trials=trials,
    )


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '--output',
        type=Path,
        help='optional file for fitted coefficients and test counts',
    )
    args = parser.parse_args()
    results = main()
    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + '\n')
