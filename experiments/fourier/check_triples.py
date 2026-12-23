"""Check a separating linear combination for the four-letter triple table."""

from collections import defaultdict
from functools import cache
from itertools import permutations, product
import json
from pathlib import Path

from check_blocks import ONE, R, ZERO, add, cyclic, mul, positive

ZERO_WORD = (0,) * 4
POWERS = [ONE]
for _ in range(4):
    POWERS.append(mul(POWERS[-1], R))


def key(x, y):
    """Unordered triple of words modulo translations and signed permutations."""
    cols = tuple(
        (cyclic(a), cyclic(b), cyclic(a - b)) for a, b in zip(x, y, strict=True)
    )
    return orbit(tuple(sorted(cols)))


@cache
def orbit(cols):
    for side in zip(*cols, strict=True):
        # A distinct confusable pair or a pair excluded by a forced endpoint.
        pattern = tuple(sorted(v for v in side if v))
        if pattern and (max(pattern) == 1 or pattern in ((2,), (3,), (1, 3))):
            return None
    return min(
        tuple(sorted((v[i], v[j], v[k]) for v in cols))
        for i, j, k in permutations(range(3))
    )


def verify():
    weights = json.loads(Path(__file__).with_name('triples.json').read_bytes())
    coeff = defaultdict(lambda: ZERO)
    rows = 0
    for pattern, terms in weights.items():
        x = tuple(map(int, pattern))
        assert len(x) == 4 and all(0 <= i < 7 for i in x)
        base = key(x, ZERO_WORD)
        assert base is not None
        for target, w in terms:
            assert type(w) is int and type(target) is int and 0 <= target < 7**4
            z = tuple(target // (7**i) % 7 for i in reversed(range(4)))
            # Multiply K^4 * T(x,.) = T(x,0) by w r^4.
            coeff[base] = add(coeff[base], mul((-w, 0, 0), POWERS[4]))
            for step in product((-1, 0, 1), repeat=4):
                y = tuple((a + b) % 7 for a, b in zip(z, step))
                variable = key(x, y)
                if variable is not None:
                    coeff[variable] = add(
                        coeff[variable], mul((w, 0, 0), POWERS[step.count(0)])
                    )
            rows += 1
    assert (rows, len(coeff)) == (4696, 2811)
    assert all(positive(c) for c in coeff.values())
    origin = coeff[key(ZERO_WORD, ZERO_WORD)]
    assert positive(add(origin, (-80, 0, 0)))
    print(rows, 'equalities give', len(coeff), 'positive coefficients.')
    print('Coefficient of T(0,0) = 1 in the basis 1, r, r^2', origin)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    verify()
