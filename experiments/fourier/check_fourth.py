"""Check the single-letter contractions in the fourth-moment test."""

from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product

from check_blocks import ONE, R, TWICE, add, cyclic, mul, positive

if not __debug__:
    raise RuntimeError("Enable assertions")


def scale(n, u):
    return tuple(n * x for x in u)


def power(u, n):
    return reduce(mul, [u] * n, ONE)


def below(u, limit):
    return positive(add(limit, u)) and positive(add(limit, scale(-1, u)))


# Inverse of r = 2 cos(pi/7) modulo its cubic.
inv = (2, 1, -1)
assert mul(R, inv) == ONE
a = add(ONE, scale(2, inv))
ell = [ONE] + [scale(-1, mul(inv, TWICE[cyclic(3 * j)])) for j in range(1, 7)]
assert ell[1] == ell[6] == ONE
assert all(positive(add(ONE, scale(-2, mul(v, v)))) for v in ell[2:6])
rho = add(*(mul(v, v) for v in ell))
assert positive(add(power(rho, 4), scale(-6, power(a, 5))))
assert positive(add(rho, scale(-1, a)))

edges = list(combinations(range(4), 2))
words = list(product(range(7), repeat=4))
letters = [tuple(ell[i] for i in z) for z in words]
# Rows for the five multiplicity patterns, plus the mixed moment with z[0] pinned.
patterns = [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]
indices = [tuple(i for i, n in enumerate(p) for _ in range(n)) for p in patterns]
powers = [[reduce(mul, (row[i] for i in ids)) for row in letters] for ids in indices]
limits = [scale(4 * 7 ** (4 - len(p)), power(a, len(p))) for p in patterns]


def check(i, chosen, terms):
    if i == len(edges):
        for vals, limit in zip(powers, limits, strict=True):
            assert below(
                add(*(mul(x, y) for x, y in zip(terms, vals, strict=True))), limit
            )
        # First 7**3 words have first letter zero.
        h = add(*(mul(terms[j], letters[j][1]) for j in range(7**3)))
        if chosen == [(0, 1)]:
            assert h == scale(49, rho)
        else:
            assert below(h, scale(49 * 3, ONE))
        return
    check(i + 1, chosen, terms)
    j, k = edges[i]
    check(
        i + 1,
        chosen + [edges[i]],
        [mul(t, ell[(z[j] - z[k]) % 7]) for t, z in zip(terms, words, strict=True)],
    )


assert positive(add(rho, scale(-3, ONE)))
check(0, [], [ONE] * len(words))
print("PASS 320 fourth-moment and 64 mixed-moment contractions in the cubic field")

# Explicit constants for n >= 128. Monotone inequalities need only the endpoint.
n = 128
assert positive(add(a, scale(-2, ONE))) and positive(add(scale(7, ONE), scale(-3, a)))
assert positive(add(scale(112, ONE), scale(-25, power(a, 2))))
assert positive(add(rho, scale(-4, ONE)))
assert positive(add(scale(2, rho), scale(-3, a)))
assert 3**n > 2048 * 2049 and 2048 * 2**n >= 10**6
assert positive(add(scale(211, ONE), scale(-100, a)))
assert F(700, 211) ** 512 > 2049 * F(3268, 1000) ** 512
assert 15 * F(4, 5) ** n < F(1, 100) and 18 * F(3, 7) ** n < F(1, 2)
assert F(99, 100) ** 4 > F(9, 10) and F(101, 100) ** 4 < F(11, 10)
lam = F(1, 10**6)
assert (1 + 9 * lam) ** 4 < 2 and (1 + 9 * lam) ** 2 - 1 < 19 * lam
assert 19 * (8 * lam + F(576, 2048**2)) < F(1, 96) and 76 * lam < F(1, 5)
assert 63 * F(3, 4) ** n < F(1, 10) and F(3, 2) ** n > 10 * 2049
assert F(3, 2) ** n > 1100 * 16 * 2049**5
print("PASS explicit fourth-moment separation from length 128")
