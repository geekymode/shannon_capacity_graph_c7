"""Numerical sanity checks of upper.md. Requires NumPy and Python 3.10+."""
from itertools import product

import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")

rng = np.random.default_rng(20261222)
c = np.cos(np.pi / 7)
a = 1 + 1 / c
t = 7 / a
kappa = np.full(7, a)
kappa[3:5] -= 7 / (2 * c)


def close(actual, expected):
    np.testing.assert_allclose(actual, expected, atol=2e-10, rtol=2e-10)


def tensor(x, n):
    out = x
    for _ in range(n - 1):
        out = np.kron(out, x)
    return out


def pairs():
    q = (c + np.cos(6 * np.pi * np.arange(7) / 7)) / (1 + c)
    k = np.array([1, 1 / (2 * c), 0, 0, 0, 0, 1 / (2 * c)])
    close(np.fft.fft(q), [t, 0, 0, t / (2 * c), t / (2 * c), 0, 0])
    close(q[[0, 1, 6]], [1, 0, 0])
    assert q.min() > -1e-12 and np.fft.fft(k).real.min() > -1e-12
    close(k.sum(), a)
    for j in range(1, 6):
        v = tensor(q, j).reshape((7,) * j)
        close(v[np.ix_(*([[0, 1, 6]] * j))].sum(), 1)
        close(v[np.ix_(*([(-np.arange(7)) % 7] * j))], v)
        for width in range(j, 6):
            mass = (v.sum() - 1) / (t**width - 1)
            assert -1e-12 <= mass <= 1 + 1e-12
    print("Pair weights and separate slices through width five agree.")


def hermitian(n):
    z = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
    return (z + z.conj().T) / 2


def spectral(x, power):
    return np.sum(abs(np.linalg.eigvalsh(x)) ** power)


def block(n):
    # Verify the modulation identity on every allowed difference.
    words = np.array(list(product(range(7), repeat=n)))
    N = len(words)
    allowed = np.all(np.isin((words[:, None] - words) % 7, [0, 1, 6]), axis=2)
    phases = np.exp((2j * np.pi / 7) * (words @ words.T))
    weights = tensor(kappa, n)
    assert max(abs(weights)) <= a**n + 1e-12
    multiplier = (phases * weights) @ phases.conj().T / N
    close(multiplier[allowed], 1)
    close(phases @ phases.conj().T / N, np.eye(N))
    # Each vertex has two internal coordinates. Include indefinite blocks.
    support = np.kron(allowed, np.ones((2, 2)))
    diagonal = np.kron(np.eye(N), np.ones((2, 2)))
    powers = (1., 1.5, 2., 5.)
    cases = 0
    for _ in range(3):
        A = hermitian(2 * N) * support
        for p in powers:
            r = p / (p + 1)
            assert spectral(A * diagonal, r) <= a ** (n * (1 - r)) * spectral(A, r) + 1e-9
            cases += 1
    print(f"Power {n} passed all modulation identities and {cases} block tests.")


def projections():
    # Opposite signs on edge coordinates give a Hermitian indefinite S.
    # Two coordinate subspaces at nonadjacent vertices have zero S-products.
    # An invertible change of basis preserves the vanishing cross products.
    sums = 0
    for U in (np.eye(7), np.eye(7) + 0.12 * hermitian(7)):
        V = np.linalg.inv(U)
        S = V.conj().T @ np.diag([1, -1, 1, -1, 1, -1, 1]) @ V
        Q = [np.linalg.qr(U[:, [(i - 1) % 7, i]])[0] for i in range(7)]
        for i, j in product(range(7), repeat=2):
            if (i - j) % 7 not in (0, 1, 6):
                close(Q[i].conj().T @ S @ Q[j], 0)
        for p in (1., 1.5, 2., 5.):
            m = sum(spectral(B.conj().T @ S @ B, p) for B in Q)
            assert m <= a * spectral(S, p) + 1e-9
            sums += 1
    print(f"All {sums} projection tests passed.")


if __name__ == "__main__":
    print("Lovasz theta", t)
    pairs()
    block(1)
    block(2)
    projections()
