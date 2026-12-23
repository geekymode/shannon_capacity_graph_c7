"""Verify the two-word tests in upper.md with integers in Z[2 cos(pi/7)]."""

from itertools import combinations_with_replacement, permutations, product
import json
from pathlib import Path

ZERO = (0, 0, 0)
ONE = (1, 0, 0)
R = (0, 1, 0)
D = 10**10
LO, HI = 18019377358, 18019377359
# 2 cos(2 pi j / 7), indexed by the absolute cyclic distance of j.
TWICE = [(2, 0, 0), (-2, 0, 1), (1, 1, -1), (0, -1, 0)]


def mul(u, v):
    a, b, c = u
    d, e, f = v
    # r^3 = r^2 + 2r - 1 and r^4 = 3r^2 + r - 1.
    h = b * f + c * e
    return (
        a * d - h - c * f,
        a * e + b * d + 2 * h + c * f,
        a * f + b * e + c * d + h + 3 * c * f,
    )


def add(*args):
    return tuple(map(sum, zip(*args, strict=True)))


def cubic(x):
    return x**3 - x * x * D - 2 * x * D**2 + D**3


# The cubic is strictly increasing above 3/2 and changes sign here.
assert cubic(LO) < 0 < cubic(HI)


def positive(u):
    a, b, c = u
    return (
        a * D * D + b * D * (LO if b >= 0 else HI) + c * (LO if c >= 0 else HI) ** 2 > 0
    )


def cyclic(x):
    return min(x % 7, -x % 7)


def expand(row, n, key):
    raw = row['coefficients']
    vals = {tuple(map(int, k)): tuple(v) for k, v in raw.items()}
    assert all(
        len(u) == 3 and all(type(i) is int for i in u) and positive(u)
        for u in vals.values()
    )
    den = row['den']
    assert type(den) is int and den > 0
    table = {z: vals.get(key(z), ZERO) for z in product(range(7), repeat=n)}
    assert len(vals) == len(raw) and set(vals) <= set(map(key, table))
    assert table[(0,) * n] == (den, 0, 0)
    return table


def four(row):
    def orbit(z):
        return tuple(sorted(map(cyclic, z)))

    g = expand(row, 4, orbit)
    unit = g[(0,) * 4]
    for z, u in g.items():
        if not any(z):
            continue
        a, b, c, d = orbit(z)
        possible = d >= 2 and c > 0 and (a, b, c, d) != (0, 0, 1, 3)
        assert (u != ZERO) == possible
        assert positive(add(unit, mul((-10, 0, 0), u)))
    # g is even and invariant under signed permutations of the four coordinates.
    for k in combinations_with_replacement(range(4), 4):
        s = add(
            *(
                mul(v, TWICE[cyclic(sum(a * b for a, b in zip(k, z)))])
                for z, v in g.items()
            )
        )
        assert positive(s) if 3 in k or not any(k) else s == ZERO
    total = add(*g.values())
    expected = unit
    for _ in range(4):
        total = mul(total, (2, 1, 0))
        expected = mul(expected, (0, 7, 0))
    assert total == expected
    print('G passed all 2401 entries and 35 Fourier orbits. Mass equals theta^4.')


def condition(pair, row):
    x = tuple(map(int, pair))
    n = len(x)
    perms = [p for p in permutations(range(n)) if tuple(x[i] for i in p) == x]

    def rep(z):
        other = tuple((a - b) % 7 for a, b in zip(x, z))
        return min(tuple(w[i] for i in p) for w in (z, other) for p in perms)

    values = expand(row, n, rep)
    target = values[x]
    assert target == values[(0,) * n]
    # Convolve along each axis with r K = [r,1,0,0,0,0,1].
    for i in range(n):

        def shift(z, s):
            return z[:i] + ((z[i] + s) % 7,) + z[i + 1 :]

        values = {
            z: add(mul(R, v), values[shift(z, -1)], values[shift(z, 1)])
            for z, v in values.items()
        }
        target = mul(target, R)
    assert set(values.values()) == {target}
    print(
        'Pair',
        pair,
        'passed both endpoint tests and all',
        len(values),
        'convolution equations.',
    )


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')

    data = json.loads(Path(__file__).with_name('blocks.json').read_bytes())
    four(data['G'])
    for pair in ('12', '22', '23', '33', '113'):
        condition(pair, data[pair])
