"""Refit a bank of private trees from a saved shape library. Heuristic only.
Run under Python 3.10+ as python3 search.py candidate.json.
The two checkers do not use this code or the library.
"""
from collections import defaultdict
from functools import cache
import json
from math import prod
from pathlib import Path
import sys

from verify import old, BASE, HERE, freeze

doc = json.loads(BASE.read_bytes())
library = json.loads((HERE / "library.json").read_bytes())
cols = {int(k): freeze(v) for k, v in library["shapes"].items()}
words = doc["inner"][0]
z0 = 3.258857636778356**-5
mass = old.physical(doc)
pol = {
    u: tuple(
        sum(n * z0**d for (d, e, o), n in m.items() if int(not e) == bit)
        for bit in (0, 1)
    )
    for u, m in mass.items()
}


@cache
def size(t):
    return 1 if isinstance(t, str) else size(t[0]) + size(t[1])


@cache
def parity(k):
    return ((367 * z0) ** k + (277 * z0) ** k) / 2, (
        (367 * z0) ** k - (277 * z0) ** k
    ) / 2


# B,H,T,I,G,L,R,J,Y,Z
def dot(x, y):
    return sum(u * v for u, v in zip(x, y))


def labels(v):
    b, h, t, i, g, l, r, j, y, z = v
    return dict(
        B=b,
        H=h,
        V=h,
        T=t,
        I=i,
        G=g,
        L=l,
        R=r,
        K=r,
        X=l + r,
        J=j,
        Y=y,
        Z=z,
        W=z + r,
        **{"*": 1}
    )


def vec(c):
    return (
        c["B"],
        c["H"] + c["V"],
        c["T"],
        c["I"],
        c["G"],
        c["L"] + c["X"],
        c["R"] + c["K"] + c["X"] + c["W"],
        c["J"],
        c["Y"],
        c["Z"] + c["W"],
    )


def join(l, r, u, w, p, f, o, e, y, z):
    b, h, t, i, g, d, a, j, Y, Z = l
    B, H, V, I, G = r[:5]
    return (
        b * B + h * (I + G) + w * H,
        h * V + u * H,
        t * V + f * G + e * I,
        i * V + p * G,
        g * V + o * I,
        d * V + f * G,
        a * V + I,
        j * V + G,
        Y * V + y * G,
        Z * V + z * G,
    )


def leaf(t):
    s = z0
    n = 322 * s
    i, g = (19 * s, 26 * s) if t == "a" else (26 * s, 19 * s)
    return 359 * s, 8 * s, n, i, g, n, g, n + i, i, n


def evaluator2(bank):
    """Fit the calls to a linear objective on the ten label weights.
    Mode 0 is main, 1 is spine, and 2 is plain. The three coefficients
    of a call are obtained separately for G, I and the alternate Y,Z rules.
    For a main-only join use a trial right subtree to price the left one.
    """

    @cache
    def best(k, a, b):
        if k not in bank:
            return -1
        return max(bank[k], key=lambda i: a * bank[k][i][0] + b * bank[k][i][1])

    @cache
    def fit(t, c, mode=0):
        if isinstance(t, str):
            return leaf(t), t
        l, r = t[:2]
        k = size(l)
        B, H, V, I, G, D, A, J, Y, Z = c
        if len(t) == 2:
            # No ordinary roles
            rv, _ = fit(r, (1, 1, 1, 1, 1, 0, 0, 0, 0, 0))
            hr, vr = rv[1:3]
            x, lt = fit(
                l,
                (
                    B,
                    H,
                    V + (H * hr + Y * rv[4]) / vr,
                    I + (B * hr + Z * rv[4]) / vr,
                    G + (B * hr + Z * rv[4]) / vr,
                    D,
                    A,
                    J,
                    Y,
                    Z,
                ),
            )
            u, w = x[2], x[3] + x[4]
            p, f, o, e, y, z = u, w, u, w, u, w
            bits = ()
        else:
            x, lt = fit(l, c, max(1, mode))
            u, w = parity(k)
            bits = (
                (-1, -1, -1)
                if mode == 2
                else (best(k, I, V + D), best(k, G, V), best(k, Y, Z))
            )
            (p, f), (o, e), (y, z) = [bank[k][j] if j != -1 else (u, w) for j in bits]
        b, h, v, i, g, d, a, j, yl, zl = x
        rc = (
            B * b,
            B * w + H * u,
            H * h + V * v + I * i + G * g + D * d + A * a + J * j + Y * yl + Z * zl,
            B * h + V * e + G * o + A,
            B * h + (V + D) * f + I * p + J + Y * y + Z * z,
            0,
            0,
            0,
            0,
            0,
        )
        rv, rt = fit(r, rc, 2 if mode else 0)
        return join(x, rv, u, w, p, f, o, e, y, z), (lt, rt) + bits

    return fit


def groups(k, ratio):
    if not k:
        return [(w, 1) for w in words]
    return [(w, pol[u][0] + ratio * pol[u][1]) for u, w in doc["rows"][k - 1]]


def coef(tbl, keys, h):
    co = defaultdict(float)
    for w, a in tbl:
        for i, v in enumerate(keys):
            if i != h:
                a *= v[w[i]]
        co[w[h]] += a
    return vec(co)


def choose(k, ratio, fit):
    """One column at a time, maximize P + ratio*Q, or the terminal sum at k=0."""
    keys = library["initial"][k].copy()
    h = len(keys)
    tbl = groups(k, ratio)
    out = [None] * h
    for it in range(4):
        stable = True
        for i, t in enumerate(out):
            co = coef(tbl, keys, i)
            opts = cols[h][i]
            val, nt = max((fit(t, co) for t in opts), key=lambda v: dot(v[0], co))
            if nt != t:
                stable = False
            out[i] = nt
            keys[i] = labels(val)
        if stable:
            break

    def row(w):
        return prod(v[x] for v, x in zip(keys, w))

    if not k:
        return sum(row(w) for w in words), tuple(out)
    a = b = 0
    for u, w in doc["rows"][k - 1]:
        v = row(w)
        a += pol[u][0] * v
        b += pol[u][1] * v
    return (a, b), tuple(out)


grid = (
    1.020,
    1.025,
    1.0285,
    1.032,
    1.035,
    1.038,
    1.041,
    1.044,
    1.048,
    1.052,
    1.056,
    1.060,
    1.064,
    1.068,
    1.072,
    1.080,
    1.09,
    1.11,
)


def step(bank):
    fit = evaluator2(bank)
    nxt = {}
    trees = {}
    for k in range(1, 12):
        nxt[k] = {-1: parity(k)}
        trees[k] = {}
        for j, ratio in enumerate(grid):
            pair, tree = choose(k, ratio, fit)
            nxt[k][j] = pair
            trees[k][j] = tree
    return nxt, trees


def prune(data):
    """Keep only options transitively reachable from the terminal labels."""
    tables = data["tables"]
    needed = [set() for _ in tables]

    def scan(t):
        if isinstance(t, str):
            return
        scan(t[0])
        scan(t[1])
        k = size(t[0]) - 1
        for i in t[2:]:
            if i >= 0 and i not in needed[k]:
                needed[k].add(i)
                for branch in tables[k][i]:
                    scan(branch)

    for t in data["terminal"]:
        scan(t)
    mapping = []
    out = []
    for v, row in zip(needed, tables):
        keep = []
        m = {-1: -1}
        for i in sorted(v):
            if row[i] not in keep:
                keep.append(row[i])
            m[i] = keep.index(row[i])
        out.append(keep)
        mapping.append(m)

    @cache
    def fix(t):
        if isinstance(t, str):
            return t
        return (fix(t[0]), fix(t[1])) + tuple(mapping[size(t[0]) - 1][i] for i in t[2:])

    data["tables"] = [[[fix(t) for t in ts] for ts in row] for row in out]
    data["terminal"] = [fix(t) for t in data["terminal"]]
    return data


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 search.py candidate.json")
    bank = {k: {-1: parity(k), 0: v} for k, v in enumerate(library["pairs"], 1)}
    for i in range(12):
        bank, trees = step(bank)
        score, t = choose(0, 1.0, evaluator2(bank))
        print(i + 1, "surplus estimate", score - 1, flush=True)
    data = dict(tables=[list(m.values()) for m in trees.values()], terminal=t, depth=65)
    for _ in range(3):
        prune(data)
    with Path(sys.argv[1]).open("x") as out:
        json.dump(data, out, separators=(",", ":"))
        out.write("\n")
