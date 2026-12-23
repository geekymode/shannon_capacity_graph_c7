"""Exact small checks for the k-point obstruction in hierarchy.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, prod

if not __debug__:
    raise RuntimeError("Enable assertions")


def polynomial(d):
    # In the binomial basis, P = sum_i c[i] binom(m,i) / den.
    den = 2 ** (d + 1) - 1
    c = [
        (-1) ** i * sum(2 ** (d - j) * comb(j, i) for j in range(i, d + 1))
        for i in range(d + 1)
    ]
    assert c[0] == den and max(map(abs, c)) <= 2 * den
    # Expand its square in that basis by the size h of a union of two sets.
    # The sum of binom(m,h) / 2**m for m >= 0 is 2 at every h.
    total = sum(
        2 * x * y * comb(h, i) * comb(i, i + j - h)
        for i, x in enumerate(c)
        for j, y in enumerate(c)
        for h in range(max(i, j), i + j + 1)
    )
    assert total - den**2 == den


def psd(a):
    # Fraction-free symmetric elimination, including singular rows.
    last = 1
    for i, row in enumerate(a):
        pivot = row[i]
        if pivot == 0:
            assert not any(row[i:])
            continue
        assert pivot > 0, (i, pivot)
        for j in range(i + 1, len(a)):
            for h in range(j, len(a)):
                q, r = divmod(pivot * a[j][h] - row[j] * row[h], last)
                assert r == 0
                a[j][h] = q
        last = pivot


def subsets(t):
    for j in range(len(t) + 1):
        yield from combinations(t, j)


def kernel(x, y):
    # Rational toy kernel on C7 squared. Multiply every entry of S by 9.
    b = [3, 3, -2, 1, 1, -2, 3]
    return 9 - b[(x - y) % 7] * b[(x // 7 - y // 7) % 7]


def example(size):
    vertices = range(49)
    weights = Counter()
    for t in combinations(vertices, 4):
        w = prod(kernel(i, j) for i, j in combinations(t, 2))
        if w:
            for s in subsets(t):
                weights[s] += w
    # A common denominator for the falling-factorial rescaling.
    y = {
        s: w * comb(size, len(s)) * (12 // comb(4, len(s))) for s, w in weights.items()
    }

    def event(a, b):
        return sum((-1) ** len(d) * y.get(tuple(sorted(a + d)), 0) for d in subsets(b))

    # Translation moves a member of each nonempty support to zero.
    assert sum(y[x,] for x in vertices) == size * y[()]
    for j in range(4):
        for rest in combinations(range(1, 49), j):
            t = (0,) + rest
            if j < 3:
                assert sum(
                    y.get(tuple(sorted(t + (x,))), 0) for x in vertices if x not in t
                ) == (size - len(t)) * y.get(t, 0)
            for a in subsets(t):
                assert event(a, tuple(x for x in t if x not in a)) >= 0

    # Signed coordinate permutations reduce the second point to 9 distances.
    cases = [(), (0,)] + [
        (0, i + 7 * j) for i, j in combinations_with_replacement(range(4), 2) if j
    ]
    count = 0
    for t in cases:
        for n in range(len(t) + 1):
            a, b = t[:n], t[n:]
            # Pinned variables are zero or one. Include the constant row.
            rows = [()] + [(i,) for i in vertices if i not in t]
            mat = [[event(a + tuple(set(x + z)), b) for z in rows] for x in rows]
            psd(mat)
            count += 1
    print(
        "PASS C7 squared, k=4, M=%d, size identities, events and %d PSD tests"
        % (size, count)
    )


if __name__ == "__main__":
    for degree in range(33):
        polynomial(degree)
    print("PASS exact polynomial error identity for degrees 0 through 32")
    example(6)
