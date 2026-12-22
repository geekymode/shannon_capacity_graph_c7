"""Check every combination in the most valuable two-column list against scalar sums."""

import math
from statistics import median
from timeit import repeat

import screen as s
import numpy as np


def test_screen():
    results = sorted([s.best(*ctx) for ctx in s.data["contexts"]], reverse=True)
    assert sum(r[3] for r in results) == 16_815_689
    gains = [r[0] for r in results if r[0] > 1e-15]
    assert len(gains) == 10 and abs(sum(gains) - 1.473038019e-9) < 1e-16
    assert results[0][1:] == ([5, 23, 26], [368, 125], 20758)
    _, _, words, prices = next(ctx for ctx in s.data["contexts"] if ctx[0] == [5, 23, 26])
    cols = [[s.letters.index(w[j]) for w in words] for j in (1, 2)]
    ids = [s.frontier(tuple(sorted(set(c))), False) for c in cols]
    a, b = [s.values[np.ix_(i, c)] for i, c in zip(ids, cols)]
    left, right = a.tolist(), b.tolist()

    def scalar():
        return np.array(
            [[math.fsum(w * x * y for w, x, y in zip(prices, u, v)) for v in right] for u in left]
        )

    def batch():
        return (a * prices) @ b.T

    ref, fast = scalar(), batch()
    err = np.abs(ref - fast).max()
    assert err < 1e-15 and ref.argmax() == fast.argmax()
    i, j = np.unravel_index(ref.argmax(), ref.shape)
    assert [ids[0][i], ids[1][j]] == [368, 125]
    print(f"PASS {ref.size} scores, maximum absolute difference {err:.3g}")
    print(f"Median scalar {1000 * median(repeat(scalar, number=1, repeat=5)):.4f} ms")
    print(f"Median batch {10 * median(repeat(batch, number=100, repeat=5)):.4f} ms")


if __name__ == "__main__":
    test_screen()
