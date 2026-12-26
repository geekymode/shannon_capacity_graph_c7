"""Rebuild the candidate menus and moment sensitivities from Peak with NumPy."""
from functools import cache
from math import prod
from pathlib import Path
import json, sys
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "crest"))
from search_crest import customfit, coef, near, shape, dot, words, values
from search_summit import (
    compute,
    search,
    Graph,
    reduce_doc,
    freeze,
    layer2,
    labels,
    decode,
    s,
    profile,
    align,
)


def setup(fill):
    search.C = C = Graph(reduce_doc(search.doc), search.SHORT, search.sign)
    C.chosen = dict(enumerate(fill, 1))
    return C


tape = []


class AD:
    """Scalar and vector additions and products, with their local derivatives."""

    __array_priority__ = 10000

    def __init__(self, v, args=()):
        self.v = v
        self.args = args
        self.a = 0.0
        if args:
            tape.append(self)

    def __add__(x, y):
        if isinstance(y, AD):
            return AD(x.v + y.v, ((x, 1.0), (y, 1.0)))
        if y == 0:
            return x
        return AD(x.v + y, ((x, 1.0),))

    __radd__ = __add__

    def __mul__(x, y):
        if isinstance(y, AD):
            return AD(x.v * y.v, ((x, y.v), (y, x.v)))
        return AD(x.v * y, ((x, y),))

    __rmul__ = __mul__


def rev(x):
    if type(x.a) == float and x.a == 0:
        return
    for y, v in x.args:
        da = v * x.a
        if type(v) == np.ndarray and type(y.v) != np.ndarray:
            da = da.sum()
        y.a += da


def linear(func):
    return np.column_stack([func(v) for v in np.eye(81)])


def select(v, u):
    v = v.reshape(3, -1)
    if u == 0:
        return np.concatenate((v[0] - v[2], np.zeros(54)))
    z = (v[2] + u * v[1]) / 2
    return np.concatenate((z, u * z, z))


def filt(v, flag):
    a = v.reshape(3, -1)
    yes = np.tile((a[1] + a[2]) / 2, 3)
    return yes if flag else v - yes


def mat(op, u):
    if op == "select":
        return linear(lambda v: select(v, u))
    if op == "filter":
        return linear(lambda v: filt(v, u))
    if op == "call":
        return linear(lambda v: align(v)[u])
    if op == "unturned":
        return linear(
            lambda v: align(np.moveaxis(v.reshape((3,) * 4), -1, 0).flatten())[u]
        )


class Op(AD):
    """A linear map on a vector of moments."""

    def __init__(self, x, A):
        self.x = x
        self.A = A
        self.a = 0.0
        self.v = A @ x.v
        tape.append(self)

    @property
    def args(self):
        return ()


def gradient(D, b, M, step, n=13):
    tape.clear()
    C = setup(D["fill"])
    T = freeze(D["tables"])
    X = {u: AD(v) for u, v in M.items()}
    q = np.zeros(81)
    q[54] = 0.5
    q[27] = -0.5
    p = -q
    p[0] = 1
    B = {
        k: {
            j: (Op(X[k, j], p), Op(X[k, j], q)) if j >= 0 else a for j, a in row.items()
        }
        for k, row in b.items()
    }
    ev = layer2(B)[0]

    @cache
    def node(i):
        op, args = C.nodes[i]
        if op == "constant":
            return AD(sum(c * s.z0**d * profile(x) for d, x, c in args))
        if op == "product":
            return node(args[0]) * node(args[1])
        if op == "sum":
            return sum(node(j) for j in args)
        if op in ("select", "filter"):
            return Op(node(args[0]), matrix(op, args[1]))
        return Op(X[args[:2]], matrix(op, args[2]))

    @cache
    def matrix(op, u):
        return mat(op, u)

    def update(k, h, ts):
        t = None
        if decode(h)[0] in ("base", "small"):
            cols = list(map(lambda t: labels(ev(t)), ts))
        else:
            t = ts[0]
            cols = [
                labels(ev(t[1])) if h == "p" else {"*": 1.0},
                labels(ev(ts[1])),
                labels(ev(ts[2])),
            ]
        return sum(
            node(i) * prod(c[a] for c, a in zip(cols, w)) for w, i in C.filled(k, h, t)
        )

    it = iter(step)
    curr = {u: next(it) for u in X}
    out = {u: update(u[0], *T[u[0] - 1][j]) for u, j in curr.items()}
    print("tape", len(tape), flush=True)
    g = {u: p + q for u in X}
    for r in range(n):
        # Apply the transpose of the same one-step derivative repeatedly.
        for x in tape:
            x.a = 0.0
        for x in X.values():
            x.a = np.zeros(81)
        for u, x in out.items():
            x.a = x.a + g[u]
        for x in reversed(tape):
            if isinstance(x, Op):
                if type(x.a) != float:
                    x.x.a += x.A.T @ x.a if x.A.ndim == 2 else x.A * x.a
            else:
                rev(x)
        mass = sum(x.a[0] for x in X.values())
        g = {u: x.a / mass for u, x in X.items()}
        if r % 4 == 0:
            print(r, mass, flush=True)
    return g


def optimizer(C, b, M, wide):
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

    return opt


def refit(d, snapshot, G, wide=False):
    C = setup(d["fill"])
    b, m, step = snapshot
    it = iter(step)
    S = tuple(
        tuple(d["tables"][k][next(it)] for _ in row) for k, row in enumerate(d["menus"])
    )
    opt = optimizer(C, b, m, wide)
    H = opt(0, "end", G, 1.0)
    tables = [list(row) for row in freeze(d["tables"])]
    for k, (row, menu) in enumerate(zip(S, d["menus"]), 1):
        for j, ((h, ts), (r, ix)) in enumerate(zip(row, menu)):
            if r == 1.0 and wide:
                continue
            out = opt(k, h, ts, r)
            if "." in h and k > 1:
                w = b[k - 1]
                q = max(w, key=lambda i: dot(w[i], (1, r)))
                if q >= 0:
                    h = h.split(".")[0] + "." + str(q)
            a = h, out
            if a not in tables[k - 1]:
                tables[k - 1].append(a)
            z = tables[k - 1].index(a)
            if z not in ix:
                ix.append(z)
    d.update(tables=tables, terminal=H)
    print("options", sum(map(len, tables)), flush=True)


def rebuild():
    peak = HERE.parent / "peak"
    d = json.loads((peak / "prefit.json").read_bytes())
    rate = float((peak / "rate.txt").read_text())
    snapshots = {}
    for x, depths in [
        (3.2588587865, [20, 50, 90]),
        (3.25885878625, [150, 200]),
        (rate, [225]),
    ]:
        print("Trial", x, "rounds", depths, flush=True)
        snapshots.update(
            compute(
                **dict(d, rate=x, depth=max(depths)),
                start=1000,
                sensitivity=[],
                hold=0,
                checkpoints=depths
            )
        )
    search.setrate(rate)
    g = gradient(d, *snapshots[150])
    G = freeze(d["terminal"])
    d["tables"] = freeze(d["tables"])
    for snapshot in snapshots.values():
        refit(d, snapshot, G)
    refit(d, snapshots[150], G, True)
    d.update(
        rate=3.2588587888,
        depth=290,
        start=20,
        sensitivity=[
            [g[i, j].tolist() for j in range(len(row))]
            for i, row in enumerate(d["menus"], 1)
        ],
        hold=70,
    )
    return d


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Supply a fresh output filename")
    d = rebuild()
    with open(sys.argv[1], "x") as out:
        json.dump(d, out, separators=(",", ":"))
