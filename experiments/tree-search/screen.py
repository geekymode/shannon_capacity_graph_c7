"""Rank joint assignments at the frozen a272b01 prices. No certificate is produced."""

import json
import math
import os
import sys
from functools import cache
from pathlib import Path
from time import perf_counter

os.environ["OPENBLAS_NUM_THREADS"] = os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np

letters = "ABDFHNVWXYZJK*"
menu = Path(__file__).with_name("menu.json")
if __name__ == "__main__" and len(sys.argv) == 2:
    menu = Path(sys.argv[1])
data = json.loads(menu.read_bytes())


@cache
def factors(tree, tie):
    """Weights on a private tree. X and Y come from the packing search separately."""
    if len(tree) == 1:
        assert tree in ("a", "b") and tie in ("YD", "AX")
        a, d, n, b, h = data["seed"]
        if tree == "b":
            a, d = d, a
        j, k = (a + n, d) if tie == "YD" else (a, d + n)
        return a, d, n, b, h, j, k
    assert tree[0] == "(" and tree[-1] == ")"
    depth = 0
    for i, c in enumerate(tree[1:-1], 2):
        depth += (c == "(") - (c == ")")
        if not depth:
            break
    a, d, n, b, h, j, k = factors(tree[1:i], tie)
    p, q, r, u, v, _, _ = factors(tree[i:-1], tie)
    return (
        a * r + n * q,
        d * r + n * p,
        n * r + (a + d) * (p + q),
        b * u + h * (p + q) + v * (a + d),
        h * r + n * v,
        q + j * r,
        p + k * r,
    )


def profile(tree, tie, x, y):
    a, d, n, b, h, j, k = factors(tree, tie)
    return a, b, d, n, h, n, h, n, x, y, n, j, k, 1.0


values = np.array([profile(*row) for row in data["profiles"]])
width = np.array([(len(row[0]) + 2) // 3 for row in data["profiles"]])


@cache
def frontier(columns, shared):
    """Drop duplicate or dominated weights on the letters a column actually uses."""
    v = values[:, columns]
    if shared:
        v = np.column_stack((v, -width))
    unique = np.unique(v.round(14), axis=0, return_index=True)[1]
    return np.array(
        [
            i
            for i in unique
            if not np.any(np.all(v >= v[i] - 2e-14, axis=1) & np.any(v > v[i] + 2e-14, axis=1))
        ]
    )


def best(shape, shared, words, prices):
    private = [j for j, k in enumerate(shape) if k >= 19]
    assert 1 <= len(private) <= 3 and len(prices) == len(words) and min(prices) >= 0
    current = [shape[j] - 19 for j in private]
    columns = [[letters.index(w[j]) for w in words] for j in private]
    indices = [frontier(tuple(sorted(set(col))), shared) for col in columns]
    matrices = [values[np.ix_(ids, col)] for ids, col in zip(indices, columns)]

    def score(selection):
        return math.fsum(
            p * math.prod(values[i, col[r]] for i, col in zip(selection, columns))
            for r, p in enumerate(prices)
        )

    if len(private) == 1:
        scores = matrices[0] @ prices
    elif len(private) == 2:
        scores = (matrices[0] * prices) @ matrices[1].T
    else:
        a, b, c = matrices
        scores = ((a[:, None, :] * b[None, :, :]) * prices) @ c.T
        if shared:
            x, y, z = (width[ids] for ids in indices)
            scores[x[:, None, None] + y[None, :, None] + z[None, None, :] > 40] = -np.inf
    pos = np.unravel_index(scores.argmax(), scores.shape)
    selected = [int(ids[i]) for ids, i in zip(indices, pos)]
    winner = score(selected)
    assert abs(winner - scores[pos]) < 1e-14
    delta = (winner - score(current)) / data["slope"]
    return delta, shape, selected, scores.size


if __name__ == "__main__":
    start = perf_counter()
    results = sorted((best(*ctx) for ctx in data["contexts"]), reverse=True)
    elapsed = perf_counter() - start
    print(
        f"{len(values)} profiles, {len(results)} contexts, {sum(r[3] for r in results):,} scores in {elapsed:.3f} s"
    )
    print("Estimated change    Original list       Private profile indices")
    for delta, shape, chosen, _ in results:
        if delta > 1e-15:
            print(f"{delta:+.9e}    {str(shape):20s}{chosen}")
    print(f"Sum above 1e-15 = {sum(d for d, *_ in results if d > 1e-15):.12g}")
