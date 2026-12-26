"""Floating-point evaluation via joint moments. Used only for search."""
import sys, json
from pathlib import Path
from collections import defaultdict
from functools import cache
from itertools import product
from math import prod
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import custom_graph as graph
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
    size,
)
from search_spine import plain
from polish import near

C = graph.Graph(doc, SHORT, sign)
trial = 3.25885813


def setrate(rate):
    s.z0 = rate**-5
    parity.cache_clear()


setrate(trial)
base = json.loads((HERE.parent / "cascade/schedule.json").read_bytes())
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
        elif op == "filter":
            select(args[0])
        elif op not in ("call", "unturned"):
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
        alt = {}
        vals = constants.copy()
        for i, op, args in dynamic:
            if op == "sum":
                vals[i] = sum(vals[j] for j in args)
            elif op == "product":
                vals[i] = vals[args[0]] * vals[args[1]]
            elif op == "filter":
                v = vals[args[0]]
                a = v.reshape(3, -1)
                yes = np.tile((a[1] + a[2]) / 2, 3)
                vals[i] = yes if args[1] else v - yes
            elif op == "unturned":
                u = args[:2]
                if u not in alt:
                    alt[u] = align(np.moveaxis(M[u].reshape((3,) * 4), -1, 0).flatten())
                vals[i] = alt[u][args[2]]
            else:
                vals[i] = calls[args[:2]][args[2]]
        M = {
            (k, j): update(k, j, *opt)
            for k, row in enumerate(tables, 1)
            for j, opt in enumerate(row)
        }
    b = bank()
    return layer(b)[2](0, "end", term)[0] - 1, b, M


def optimizer(b, M, wide):
    ev = layer(b)[0]
    calls = {u: tuple(x[::27] for x in align(v)) for u, v in M.items()}
    alt = {
        u: tuple(
            x[::27] for x in align(np.moveaxis(v.reshape((3,) * 4), -1, 0).flatten())
        )
        for u, v in M.items()
    }

    @cache
    def get(i):
        op, args = C.nodes[i]
        if op == "constant":
            return sum(n * s.z0**d * profile(x)[::27] for d, x, n in args)
        if op == "sum":
            return sum(get(j) for j in args)
        if op == "product":
            return get(args[0]) * get(args[1])
        if op == "filter":
            a = get(args[0])
            y = (a[1] + a[2]) / 2 * np.ones(3)
            return y if args[1] else a - y
        return (calls if op == "call" else alt)[args[:2]][args[2]]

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

        for step in range(3):
            last = tuple(out)
            keys = [labels(ev(t)) for t in out[start:]]
            if projected:
                t = out[0]
                if step == 0 and len(t) == 5:
                    if wide == 2 and h != "p":
                        co = coef(
                            [
                                (x + (z + y if h == "1" else y + z), 1.0)
                                for x, y, z in words
                            ],
                            [None, *keys],
                            0,
                        )
                        cand = [t]
                        for a in range(1, k):
                            for o in "ab":
                                for e in "ab":
                                    lt = plain(a, o)
                                    rt = plain(k - a, e)
                                    choices = [rt]
                                    if k - a >= 3:
                                        i = (k - a + 1) // 2
                                        choices.extend(
                                            [
                                                (plain(i, e), plain(k - a - i, z), 0, 0)
                                                for z in "ab"
                                            ]
                                        )
                                    for right in choices:
                                        u = fit((lt, right, 0, 0), co)[1]
                                        cand.append(u)
                                        if u[3] >= 0:
                                            for j in sorted(
                                                {
                                                    max(
                                                        b[a],
                                                        key=lambda l: dot(
                                                            b[a][l], (1, x)
                                                        ),
                                                    )
                                                    for x in (
                                                        1.019,
                                                        1.031,
                                                        1.047,
                                                        1.065,
                                                    )
                                                }
                                                - {-1}
                                            ):
                                                cand.append((*u[:3], (u[3], j), u[4]))
                        t = max(cand, key=value)
                    a = size(t[0])
                    if h == "p":
                        for i in (2, 3):
                            t = max(
                                [t]
                                + [
                                    (*t[:i], u, *t[i + 1 :])
                                    for j in range(len(b[a]) - 1)
                                    for u in (j, (j,))
                                ],
                                key=value,
                            )
                    elif t[3] != -1:
                        l = t[3] if type(t[3]) == int else t[3][0]
                        t = max(
                            [t, (*t[:3], l, t[4])]
                            + [(*t[:3], (l, j), t[4]) for j in range(len(b[a]) - 1)],
                            key=value,
                        )
                    out[0] = t
                if h == "p":
                    obj = coef(evalprice(k, h, t, r), [None, *keys], 0)
                    v, u = max(
                        [(ev(t[1]), t[1])]
                        + [
                            fit(a, obj)
                            for a in (
                                near(shape(t[1]))
                                if wide and step == 0
                                else [shape(t[1])]
                            )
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


def step(U, G, b, M, wide):
    opt = optimizer(b, M, wide)
    ret = []
    for k, row in enumerate(U, 1):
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
    return tuple(ret), opt(0, "end", G, 1.0)[1]


if __name__ == "__main__":
    if len(sys.argv) != 2 or Path(sys.argv[1]).exists():
        sys.exit("Pass a new output filename")
    for i, mode in enumerate((0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, None)):
        v, b, M = evaluate(T, F, 70, trial)
        print(i, v, flush=True)
        if mode is not None:
            T, F = step(T, F, b, M, mode)
    with open(sys.argv[1], "x") as dest:
        json.dump(dict(tables=T, terminal=F, depth=85), dest, separators=(",", ":"))
