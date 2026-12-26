"""Reproduce the last three private-tree refits and remove duplicate entries."""
from pathlib import Path
from collections import defaultdict
from functools import cache
import json, sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "surge"))
import search_surge as search
from search_surge import (
    Graph,
    reduce_doc,
    decode,
    size,
    leaf,
    layer2,
    parity,
    s,
    values,
    labels,
    words,
    coef,
    near,
    shape,
    dot,
    freeze,
)


def customfit(bank):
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
            return (leaf(t) if mode else layer2(bank)[0](t)), t
        l, r = t[:2]
        k = size(l)
        B, H, V, I, G, D, A, J, Y, Z = c
        if len(t) == 2:
            # Evaluate all terms involving the left labels at a trial right tree.
            # Divide by the positive right T weight to keep the scale stable.
            rv, _ = fit(r, (1, 1, 1, 1, 1, 0, 0, 0, 0, 0))
            hr, vr = rv[1:3]
            x, lt = fit(
                l,
                (
                    B * rv[0] / vr,
                    H + B * (rv[3] + rv[4]) / vr,
                    V + (I * rv[4] + G * rv[3] + H * hr + Y * rv[4]) / vr,
                    I + (B * hr + (Z + D) * rv[4] + V * (rv[4] + rv[3])) / vr,
                    G + (B * hr + (Z + D) * rv[4] + V * (rv[4] + rv[3])) / vr,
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
        return s.join(x, rv, u, w, p, f, o, e, y, z), (lt, rt) + bits

    return fit


def refine(U, G, b, M, wide):
    get = values(M)
    ev = layer2(b)[0]

    def opt(k, h, ts, r):
        fit = customfit(b)
        kind = h.split(".")[0]
        if kind in ("base", "small", "end"):
            out = list(ts)
        elif kind == "p":
            out = [ts[0][1], *ts[1:]]
        else:
            out = [None, *ts[1:]]
        if kind == "d":
            out[1] = None
        if kind == "end":
            tbl = [(w, 1.0) for w in words]
        else:
            tbl = []
            for w, i in C.filled(
                k, h, ts[0] if kind not in ("base", "small") else None
            ):
                a = get(i)
                tbl.append((w, float(a[0] + (r - 1) * (a[2] - a[1]) / 2)))
        for it in range(3):
            last = tuple(out)
            keys = [labels(ev(t)) if t else {"*": 1} for t in out]
            for j, t in enumerate(out):
                if not t:
                    continue
                c = coef(tbl, keys, j)
                opts = near(shape(t)) if wide and not it else [shape(t)]
                val, t = max(
                    [(ev(t), t)] + [fit(z, c) for z in opts], key=lambda l: dot(l[0], c)
                )
                keys[j] = labels(val)
                out[j] = t
            if tuple(out) == last:
                break
        if kind == "p":
            out[0] = (ts[0][0], out[0], *ts[0][2:])
        return tuple(t or old for t, old in zip(out, ts))

    ret = []
    for k, row in enumerate(U, 1):
        use = defaultdict(list)
        for ix in range(90, 425):
            r = 1 + ix / 5000
            j = max(b[k], key=lambda x: dot(b[k][x], (1, r)))
            use[j].append(r)
        options = []
        for j, (h, ts) in enumerate(row):
            if j in use:
                r = sum(use[j]) / len(use[j])
                ts = opt(k, h, ts, r)
                if "." in h and k > 1:
                    p = max(b[k - 1], key=lambda x: dot(b[k - 1][x], (1, r)))
                    if p >= 0:
                        h = h.split(".")[0] + "." + str(p)
            options.append((h, ts))
        ret.append(tuple(options))
    return tuple(ret), opt(0, "end", G, 1.0)


def prune(U, G, chosen):
    needed = [set() for row in U]

    def include(k, j):
        if j == -1 or j in needed[k - 1]:
            return
        needed[k - 1].add(j)
        tag, ts = U[k - 1][j]
        h, q = decode(tag)
        if q != None and k > 1:
            include(k - 1, q)
        for u in ts:
            scan(u)

    def scan(t):
        if type(t) == str:
            return
        scan(t[0])
        scan(t[1])
        for j in t[2:]:
            for x in j if isinstance(j, tuple) else (j,):
                include(size(t[0]), x)

    for t in G:
        scan(t)
    for k, j in enumerate(chosen, 1):
        include(k, j)
    mapping = [{-1: -1} for row in U]
    out = []
    for k, row in enumerate(U):
        opts = []
        for j in sorted(needed[k]):
            if row[j] not in opts:
                opts.append(row[j])
            mapping[k][j] = opts.index(row[j])
        out.append(opts)

    def fix(t):
        if type(t) == str:
            return t

        def key(j):
            if isinstance(j, tuple):
                return tuple(map(key, j))
            return mapping[size(t[0]) - 1][j]

        return (fix(t[0]), fix(t[1]), *map(key, t[2:]))

    def rename(k, h):
        a, q = decode(h)
        if q == None or k == 1:
            return h
        return a + "." + str(mapping[k - 2][q])

    return (
        tuple(
            tuple((rename(k, h), tuple(map(fix, ts))) for h, ts in row)
            for k, row in enumerate(out, 1)
        ),
        tuple(map(fix, G)),
        [m[j] for m, j in zip(mapping, chosen)],
    )


def compact(U, G, f):
    for _ in range(6):
        U, G, f = prune(U, G, f)
    return U, G, f


if __name__ == "__main__":
    if len(sys.argv) != 2 or Path(sys.argv[1]).exists():
        sys.exit("Supply a fresh output path")
    data = json.loads((HERE / "prefit.json").read_bytes())
    U, G, chosen = freeze(data["tables"]), freeze(data["terminal"]), data["fill"]
    for rounds, rate in [(74, 3.258858605), (90, 3.258858708), (140, 3.2588587265)]:
        search.C = C = Graph(reduce_doc(search.doc), search.SHORT, search.sign)
        C.chosen = dict(enumerate(chosen, 1))
        value, b, M = search.evaluate2(U, G, rounds, rate)
        print(rounds, rate, value, flush=True)
        U, G = refine(U, G, b, M, True)
        chosen = [max(row, key=lambda j: dot(row[j], (1, 1.02))) for row in b.values()]
    U, G, chosen = compact(U, G, chosen)
    with open(sys.argv[1], "x") as dest:
        json.dump(
            dict(tables=U, terminal=G, depth=256, fill=chosen),
            dest,
            separators=(",", ":"),
        )
