"""Reproduce the final reverse-mode selection from the saved trees and routes."""
import ctypes as ct
from functools import cache
from math import prod
from itertools import chain
from pathlib import Path
from tempfile import TemporaryDirectory
import json, sys, subprocess
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "summit"))
from search_summit import (
    pack,
    search,
    Graph,
    reduce_doc,
    labels,
    layer2,
    freeze,
    parity,
    decode,
    s,
    hist,
    profile,
)
import refit


def setup(fill):
    C = Graph(reduce_doc(search.doc), search.SHORT, search.sign)
    C.chosen = dict(enumerate(fill, 1))
    return C


def compile_kernel():
    with TemporaryDirectory() as temp:
        out = Path(temp) / "tape.so"
        mode = "-dynamiclib" if sys.platform == "darwin" else "-shared"
        subprocess.run(
            [
                "c++",
                "-O3",
                "-std=c++17",
                "-ffp-contract=off",
                "-fPIC",
                mode,
                str(HERE / "tape.cpp"),
                "-o",
                str(out),
            ],
            check=True,
        )
        lib = ct.CDLL(str(out))
        lib.exec_tape.argtypes = [ct.c_int] + [ct.c_void_p] * 4 + [ct.c_int]
        lib.pick.argtypes = [ct.c_int] + [ct.c_void_p] * 6
        lib.exec_tape.restype = lib.pick.restype = None
        return lib


def ptr(a):
    return ct.c_void_p(a.ctypes.data)


def flat(a):
    return list(chain.from_iterable(a))


@cache
def lin(op, u):
    x = refit.mat(op, u)
    return [(int(i), int(j), float(x[i, j])) for i, j in zip(*np.nonzero(x))]


class Trace:
    """Record scalar and 81-component arithmetic. Reuse common subexpressions."""

    __array_priority__ = 1000

    def __init__(self, i, n=1):
        self.i = i
        self.n = n

    def __add__(a, b):
        if not isinstance(b, Trace):
            if b == 0:
                return a
            b = const(b)
        assert a.n == b.n
        return emit(1 if a.n == 1 else 3, a.i, b.i, a.n)

    __radd__ = __add__

    def __mul__(a, b):
        if not isinstance(b, Trace):
            if b == 1:
                return a
            b = const(b)
        if a.n < b.n:
            a, b = b, a
        return emit(2 if a.n == 1 else 4 if b.n == 81 else 5, a.i, b.i, a.n)

    __rmul__ = __mul__


@cache
def const(x):
    i = len(pool)
    pool.append(x)
    return Trace(i)


def vector(x):
    i = len(pool)
    pool.extend(x)
    return Trace(i, 81)


@cache
def emit(op, a, b, n):
    i = len(pool)
    pool.extend([0.0] * n)
    rows.append((op, i, a, b))
    return Trace(i, n)


@cache
def transform(op, u, i):
    start = len(terms)
    terms.extend(lin(op, u))
    return emit(8 + len(terms), i, start, 81)


class Model:
    def __init__(self, D):
        self.d = D
        self.T = freeze(D["tables"])
        self.H = freeze(D["terminal"])
        self.C = C = setup(D["fill"])
        self.keys = [(k, j) for k, row in enumerate(D["sizes"], 1) for j in range(row)]
        self.n = len(self.keys)
        self.off = np.cumsum([0] + list(map(len, self.T)), dtype=np.int32)
        self.spec = np.array(
            [[self.off[k - 1], self.off[k]] for k, j in self.keys], np.int32
        )
        self.plans = []
        for k, row in enumerate(self.T, 1):
            for h, ts in row:
                self.plans.append(
                    C.filled(k, h, None if decode(h)[0] in ("base", "small") else ts[0])
                )
        self.g = np.zeros((self.n, 81))

    def build(self, x):
        self.x = x
        search.setrate(x)
        global pool, terms, rows
        pool = []
        terms = []
        rows = []
        const.cache_clear()
        emit.cache_clear()
        transform.cache_clear()
        C = self.C
        self.initial = np.array([hist(C.initial(k)) for k, j in self.keys])
        X = {u: vector(v) for u, v in zip(self.keys, self.initial)}
        b = {k: {-1: parity(k)} for k in range(1, 12)}
        for (k, j), v in X.items():
            b[k][j] = emit(6, v.i, 0, 1), emit(7, v.i, 0, 1)
        ev, _, end = layer2(b)
        self.end = end(0, "end", self.H)[0].i
        self.nend = len(rows)

        @cache
        def node(i):
            op, args = C.nodes[i]
            if op == "constant":
                return vector(sum(n * s.z0**z * profile(a) for z, a, n in args))
            if op == "sum":
                return sum(node(j) for j in args)
            if op == "product":
                return node(args[0]) * node(args[1])
            if op in ("filter", "select"):
                return transform(op, args[1], node(args[0]).i)
            return transform(op, args[2], X[args[:2]].i)

        def update(h, ts, plan):
            if decode(h)[0] in ("base", "small"):
                cols = [labels(ev(t)) for t in ts]
            else:
                cols = [
                    labels(ev(ts[0][1])) if h == "p" else {"*": 1.0},
                    labels(ev(ts[1])),
                    labels(ev(ts[2])),
                ]
            return sum(node(i) * prod(c[a] for c, a in zip(cols, w)) for w, i in plan)

        out = [update(h, ts, plan) for (h, ts), plan in zip(flat(self.T), self.plans)]
        self.idx = np.array([a.i for a in out], np.int32)
        self.raw = np.array(rows, np.int32)
        self.coef = np.array(terms, dtype="i4,i4,f8")
        self.w = np.array(pool, dtype=float)
        self.dw = np.empty_like(self.w)
        self.arr = self.w[: 81 * self.n].reshape(self.n, 81)
        self.rev = self.dw[: 81 * self.n].reshape(self.n, 81)
        self.args = [ptr(a) for a in (self.raw, self.coef, self.w, self.dw)]
        self.entries = self.idx[:, None] + np.arange(81)

        return self

    def forward(self, X):
        self.arr[:] = X
        lib.exec_tape(len(self.raw), *self.args, 0)

    def value(self, X):
        self.arr[:] = X
        lib.exec_tape(self.nend, *self.args, 0)
        return self.w[self.end] - 1

    def route(self, g, choice=None):
        r = np.array(choice, dtype=np.int32, order="C", copy=True)
        g = np.ascontiguousarray(g, dtype=np.float64)
        if (
            r.shape != (self.n,)
            or g.shape != (self.n, 81)
            or not np.all((r == -1) | ((r >= self.spec[:, 0]) & (r < self.spec[:, 1])))
        ):
            raise ValueError("Invalid choice or score vector")

        Y = np.empty_like(self.initial)
        lib.pick(
            self.n, ptr(self.spec), ptr(self.w), ptr(self.idx), ptr(g), ptr(r), ptr(Y)
        )
        return r, Y

    def backward(self, h, R=None):
        self.dw.fill(0)
        if R is None:
            self.dw[self.end] = 1.0
        else:
            np.add.at(self.dw, self.entries[R], h)
        lib.exec_tape(len(self.raw) if R is not None else self.nend, *self.args, 1)
        res = self.rev.copy()
        return res / res[:, 0].sum()

    def simulate(self, n, route):
        arr = [self.initial]
        paths = []
        for i in range(n):
            self.forward(arr[-1])
            g, choice = route(i)
            r, y = self.route(g, choice)
            paths.append(r)
            arr.append(y)
        return np.array(arr), np.array(paths)

    def packed(self, p):
        return pack(
            self.H,
            self.T,
            (p - self.spec[:, 0]).tolist(),
            [range(n) for n in self.d["sizes"]],
            self.d["fill"],
        )


def resample(a):
    # Duplicate five middle stages, preserving the initial and final transients.
    assert len(a) == 580
    return np.concatenate(
        [a[:100], a[np.linspace(100, 434, 340).round().astype(int)], a[-145:]]
    )


def check_gradient(m, arr, p):
    rng = np.random.default_rng(1)
    i = 280
    m.forward(arr[i])
    h = rng.normal(size=m.initial.shape) * 1e-4
    h[:, 0] += 1.0
    g = m.backward(h, p[i])

    def slope(v):
        vals = []
        for u in (1, -1):
            m.forward(arr[i] + u * v * 1e-6)
            vals.append((m.route(m.g, p[i])[1] * h).sum())
        return (vals[0] - vals[1]) / 2e-6

    v = rng.normal(size=m.initial.shape)
    w = np.zeros_like(v)
    w[:, 0] = 1
    estimate = slope(v) / slope(w)
    exact = (v * g).sum()
    print(
        "Normalized directional derivative, finite difference and reverse",
        estimate,
        exact,
    )
    assert abs(estimate - exact) < 1e-6


def select(m, p):
    m.build(3.2588587924098986)
    arr, p = m.simulate(len(p), lambda i: (m.g, p[i]))
    check_gradient(m, arr, p)
    # value loads the terminal state before the first backward pass.
    print("Initial excess at", m.x, m.value(arr[-1]))
    g = m.backward(None)
    scores = np.empty_like(arr[:-1])
    for i in reversed(range(len(p))):
        m.forward(arr[i])
        scores[i] = g
        g = m.backward(g, p[i])
    scores = resample(scores)
    prior = resample(p)
    m.build(3.258858792478649)

    def choose(i):
        return scores[i], np.where(scores[i, :, 0] < 1e-11, prior[i], -1)

    states, r = m.simulate(len(prior), choose)
    print("Trial excess at", m.x, m.value(states[-1]))
    print("Slot selections changed", np.count_nonzero(r != prior), "of", r.size)
    return r


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3) or sys.argv[2:] not in ([], ["--control"]):
        sys.exit("Usage: search_zenith.py OUTPUT.json [--control]")
    d = json.loads((HERE / "prefit.json").read_bytes())
    m = Model(d)
    p = np.array(d["prior"], dtype=np.int32)
    if sys.argv[2:]:
        r = resample(p)
    else:
        lib = compile_kernel()
        r = select(m, p)
    result = m.packed(r)
    print(
        "Rounds",
        len(r),
        "candidates",
        sum(map(len, m.T)),
        "used",
        sum(map(len, result["tables"])),
    )
    with Path(sys.argv[1]).open("x") as out:
        json.dump(result, out, separators=(",", ":"))
