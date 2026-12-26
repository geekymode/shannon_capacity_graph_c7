"""Floating-point evaluation via joint moments. Used only for search."""
import sys, json
from pathlib import Path
from functools import cache
from itertools import product
from math import prod
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import graph
from search_orbit import (
    doc,
    SHORT,
    sign,
    layer,
    s,
    freeze,
    labels,
    parity,
    words,
    shape,
    evaluator2,
    dot,
    coef,
    compact,
    size,
)
from search_spine import plain
from polish import near

C = graph.Graph(doc, SHORT, sign)
trial = 3.2588582


def setrate(rate):
    s.z0 = rate**-5
    parity.cache_clear()


setrate(trial)
base = json.loads((HERE.parent / "orbit/schedule.json").read_bytes())
T, F = freeze(base["tables"]), freeze(base["terminal"])
exps = list(product(range(3), repeat=4))


@cache
def profile(x):
    return np.array([prod(a**e for a, e in zip(x, c)) for c in exps], dtype=float)


def split(v):
    q = (v[54] - v[27]) * 0.5
    return (v[0] - q, q)


# align signs to the left, hence exponents rotate right.
def align(v):
    a = v.reshape((3,) * 4)
    u = np.stack(((a[2] - a[1]) / 2, (a[1] - a[2]) / 2, (a[2] - a[1]) / 2), axis=0)
    return np.moveaxis(a - u, 0, -1).flatten(), np.moveaxis(u, 0, -1).flatten()


def hist(poly):
    return sum(n * s.z0**d * profile(x) for (_, d, x), n in poly.items())


def evaluate(tables, term, depth=60, rate=trial, start=None):
    setrate(rate)
    plans = {}
    for k, row in enumerate(tables, 1):
        for j, (h, ts) in enumerate(row):
            t = None if h in ("base", "small") else ts[0]
            plans[k, j] = C.plan(k, h, t)
    constants = {}
    selected = set()

    def select(i):
        if i in selected:
            return
        selected.add(i)
        op, args = C.nodes[i]
        if op == "constant":
            constants[i] = sum(n * s.z0**d * profile(x) for d, x, n in args)
        elif op != "call":
            for v in args:
                select(v)

    for rows in plans.values():
        for w, i in rows:
            select(i)
    dynamic = [(i, *C.nodes[i]) for i in sorted(selected) if i not in constants]
    M = start or {(k, j): hist(C.initial(k)) for k, j in plans}

    def bank():
        return {
            k: {-1: parity(k), **{j: split(M[k, j]) for j in range(len(row))}}
            for k, row in enumerate(tables, 1)
        }

    def update(k, j, h, ts):
        if h in ("base", "small"):
            cols = [labels(ev(t)) for t in ts]
        else:
            cols = [
                labels(ev(ts[0][1])) if h == "p" else {"*": 1.0},
                labels(ev(ts[1])),
                labels(ev(ts[2])),
            ]
        return sum(
            prod(c[a] for c, a in zip(cols, w)) * vals[i] for w, i in plans[k, j]
        )

    for _ in range(depth):
        ev, _, pair = layer(bank())
        calls = {u: align(v) for u, v in M.items()}
        vals = constants.copy()
        for i, op, args in dynamic:
            if op == "sum":
                vals[i] = sum(vals[j] for j in args)
            elif op == "product":
                vals[i] = vals[args[0]] * vals[args[1]]
            else:
                vals[i] = calls[args[:2]][args[2]]
        M = {
            (k, j): update(k, j, *opt)
            for k, row in enumerate(tables, 1)
            for j, opt in enumerate(row)
        }
    b = bank()
    return layer(b)[2](0, "end", term)[0] - 1, b, M


def change(T, b):
    ev = layer(b)[0]
    fit = evaluator2(b)
    out = []
    for k, row in enumerate(T, 1):
        opts = []
        for h, ts in row:
            if k >= 4 and h in "01":
                v, u = [labels(ev(t)) for t in ts[1:]]
                if h == "1":
                    v, u = u, v
                co = coef([(w, 1.0) for w in words], [None, v, u], 0)
                nt = fit((plain((k + 1) // 2, "a"), plain(k // 2, "b"), 0, 0), co)[1]
                opts.append((h, (nt, *ts[1:])))
            else:
                opts.append((h, ts))
        out.append(tuple(opts))
    return tuple(out)


def save(name, T, F):
    with Path(name).open("x") as dest:
        json.dump(dict(tables=T, terminal=F, depth=85), dest, separators=(",", ":"))


from collections import defaultdict


def optimizer(b, M, wide):
    ev = layer(b)[0]
    calls = {u: tuple(x[::27] for x in align(v)) for u, v in M.items()}

    @cache
    def get(i):
        op, args = C.nodes[i]
        if op == "constant":
            return sum(n * s.z0**d * profile(x)[::27] for d, x, n in args)
        if op == "sum":
            return sum(get(j) for j in args)
        if op == "product":
            return get(args[0]) * get(args[1])
        return calls[args[:2]][args[2]]

    def evalprice(k, h, t, r):
        if h == "end":
            return [(w, 1.0) for w in words]
        return [
            (w, float(get(i)[0] + (r - 1) * (get(i)[2] - get(i)[1]) * 0.5))
            for w, i in C.plan(k, h, t)
        ]

    def optimize(k, h, ts, r):
        fit = evaluator2(b)
        projected = h in ("0", "1", "p")
        start = int(projected)
        out = list(ts)

        def pubprice(t):
            tbl = evalprice(k, h, t, r)
            right = labels(ev(t[1])) if h == "p" else {"*": 1}
            return [(w[1:], v * right[w[0]]) for w, v in tbl]

        def value(t):
            return sum(v * keys[0][w[0]] * keys[1][w[1]] for w, v in pubprice(t))

        def newslots(t):
            # Linearize the objective in each table choice.
            cost = defaultdict(lambda: np.zeros(3))
            right = labels(ev(t[1])) if h == "p" else {"*": 1}
            seen = set()

            def scan(i):
                if i in seen:
                    return
                seen.add(i)
                op, args = C.nodes[i]
                if op in ("sum", "product"):
                    for j in args:
                        scan(j)

            v = np.array([1.0, (1 - r) / 2, (r - 1) / 2])
            for w, i in C.plan(k, h, t):
                cost[i] += v * right[w[0]] * keys[0][w[1]] * keys[1][w[2]]
                scan(i)
            g = defaultdict(lambda: np.zeros((2, 3)))
            for i in sorted(seen, reverse=True):
                op, args = C.nodes[i]
                if op == "sum":
                    for j in args:
                        cost[j] += cost[i]
                elif op == "product":
                    x, y = args
                    cost[x] += cost[i] * get(y)
                    cost[y] += cost[i] * get(x)
                elif op == "call":
                    g[args[:2]][args[2]] += cost[i]
            switch = {}
            for (i, j), c in g.items():
                switch[i, j] = max(
                    range(len(b[i]) - 1),
                    key=lambda ix: float(
                        c[0] @ calls[i, ix][0] + c[1] @ calls[i, ix][1]
                    ),
                )

            def update(u):
                if type(u) == str:
                    return u
                i = size(u[0])
                return (
                    update(u[0]),
                    u[1] if u is t and h == "p" else update(u[1]),
                    *(switch.get((i, j), j) for j in u[2:]),
                )

            return update(t)

        for step in range(3):
            last = tuple(out)
            keys = [labels(ev(t)) for t in out[start:]]
            if projected:
                t = out[0]
                co = coef(
                    [(x + (z + y if h == "1" else y + z), 1.0) for x, y, z in words],
                    [None, *keys],
                    0,
                )
                cand = [t, fit(shape(t), co)[1]]
                if wide and h != "p" and step == 0:
                    for i in range(1, k):
                        for o in "ab":
                            for u in "ab":
                                lt = plain(i, o)
                                rt = plain(k - i, u)
                                cand.append(fit((lt, rt, 0, 0), co)[1])
                                if k - i >= 4 and u == "b":
                                    j = (k - i + 1) // 2
                                    cand.append(
                                        fit(
                                            (
                                                lt,
                                                (
                                                    plain(j, "b"),
                                                    plain(k - i - j, "a"),
                                                    0,
                                                    0,
                                                ),
                                                0,
                                                0,
                                            ),
                                            co,
                                        )[1]
                                    )
                                if k > 6 and o == "a" and u == "b":
                                    cand.append(fit((lt, rt), co)[1])
                best = max(cand, key=value)
                out[0] = max([best, newslots(best)], key=value)
                if h == "p":
                    t = out[0]
                    obj = coef(evalprice(k, h, t, r), [None, *keys], 0)
                    v, u = max(
                        [(ev(t[1]), t[1])]
                        + [
                            fit(a, obj)
                            for a in (near(shape(t[1])) if wide else [shape(t[1])])
                        ],
                        key=lambda a: dot(obj, a[0]),
                    )
                    out[0] = (t[0], u, *t[2:])
                tbl = pubprice(out[0])
            else:
                tbl = evalprice(k, h, None, r)
            for j in range(start, len(ts)):
                co = coef(tbl, keys, j - start)
                t = out[j]
                opts = near(shape(t)) if wide and step == 0 else [shape(t)]
                v, u = max(
                    [(ev(t), t)] + [fit(z, co) for z in opts],
                    key=lambda a: dot(co, a[0]),
                )
                keys[j - start] = labels(v)
                out[j] = u
            if tuple(out) == last:
                break
        return h, tuple(out)

    return optimize


def step(T, F, b, M, wide):
    opt = optimizer(b, M, wide)
    ret = []
    for k, row in enumerate(T, 1):
        use = defaultdict(list)
        for ix in range(90, 351):
            r = 1 + ix / 5000
            j = max(b[k], key=lambda x: dot(b[k][x], (1, r)))
            use[j].append(r)
        ret.append(
            tuple(
                opt(k, h, ts, sum(use[j]) / len(use[j])) if j in use else (h, ts)
                for j, (h, ts) in enumerate(row)
            )
        )
    return tuple(ret), opt(0, "end", F, 1.0)[1]


if __name__ == "__main__":
    if len(sys.argv) != 2 or Path(sys.argv[1]).exists():
        sys.exit("Pass a new output filename")
    rate = 3.258858121
    _, b, M = evaluate(T, F, 60, 3.25885804167644)
    T = change(T, b)
    best = -1
    for i in range(7):
        v, b, M = evaluate(T, F, 70, rate)
        print(i, v, len(C.nodes), flush=True)
        if v > best:
            best = v
            U, G = T, F
        if i != 6:
            T, F = step(T, F, b, M, i == 1)
    for _ in range(5):
        U, G = compact(U, G)
    save(sys.argv[1], U, G)
