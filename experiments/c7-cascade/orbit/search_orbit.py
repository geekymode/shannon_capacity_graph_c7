"""Reproduce the heuristic search from the public prefix witness."""
import sys, json
from pathlib import Path
from collections import defaultdict
from functools import cache
from math import prod

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "horizon"))
from polish import (
    s,
    layer,
    labels,
    words,
    parity,
    compact,
    allowed,
    shapes,
    shape,
    near,
    size,
)
from check import old, SHORT
from search import dot, coef, freeze, evaluator2
import profiles as p

doc = s.doc

e = set(doc["seed"]["N"])
o = set(doc["seed"]["A"] + doc["seed"]["D"])


def sign(x):
    a, b = bool(old.hood(x) & e), bool(old.hood(x) & o)
    assert a or b
    return int(a) - int(b)


initial, plan = p.build(doc, SHORT, sign)


@cache
def apply(y, x):
    return p.multiply(y[1:] + y[:1], x)


def sumup(d):
    a = b = 0.0
    for x, v in d.items():
        if x[0] == -1:
            b += v
        else:
            a += v
    return a, b


def run(T, F, rate, depth=85):
    s.z0 = rate**-5
    parity.cache_clear()
    z = s.z0
    prev = {}
    for k, row in enumerate(T, 1):
        start = {x: n * z**k for (_, _, x), n in initial(k).items()}
        for j in range(len(row)):
            prev[k, j] = start

    def bank():
        return {
            k: {-1: parity(k), **{j: sumup(prev[k, j]) for j in range(len(row))}}
            for k, row in enumerate(T, 1)
        }

    def option(k, h, ts):
        out = {}
        cols = list(map(lambda t: labels(ev(t)), ts))
        t = None
        if h not in ("small", "base"):
            t = ts[0]
            cols[0] = labels(ev(t[1])) if h == "p" else {"*": 1.0}
        for w, poly in plan(k, h, t):
            v = prod(c[a] for c, a in zip(cols, w))
            for (src, d, x), n in poly.items():
                a = v * n * z**d
                if src is None:
                    out[x] = out.get(x, 0.0) + a
                else:
                    for y, b in prev[src[:2]].items():
                        if (y[0] == -1) == src[2]:
                            u = apply(y, x)
                            out[u] = out.get(u, 0.0) + b * a
        return out

    for i in range(depth):
        ev, _, pair = layer(bank())
        prev = {
            (k, j): option(k, h, ts)
            for k, row in enumerate(T, 1)
            for j, (h, ts) in enumerate(row)
        }
        if i in [0, 2, 10, 25, 50, depth - 1]:
            b = bank()
            print(i, layer(b)[2](0, "end", F)[0] - 1, b[1][4], flush=True)
    return b, prev


def fitter(b, M):
    ev, _, _ = layer(b)
    z = s.z0
    fit = evaluator2(b)

    @cache
    def moments(k, j, q):
        return tuple(
            sum(v for x, v in M[k, j].items() if (x[0] == -1) == q and x[1] == sign)
            for sign in (-1, 1)
        )

    def rows(k, h, t, r):
        if h in ("base", "small"):
            return (
                s.groups(k, r)
                if h == "base"
                else [(w, dot(s.pol[i], (1, r))) for i, w in SHORT]
            )
        if h == "end":
            return [(w, 1.0) for w in words]
        right = labels(ev(t[1])) if h == "p" else {"*": 1.0}
        tbl = []
        for w, poly in plan(k, h, t):
            a = 0
            for (src, d, x), n in poly.items():
                if src is None:
                    v = r if x[0] == -1 else 1.0
                else:
                    i, j, q = src
                    v = b[i][j][q] + (
                        (r - 1) * moments(*src)[x[0] == -1] if x[0] else 0.0
                    )
                a += v * n * z**d
            tbl.append((w[1:], a * right[w[0]]))
        return tbl

    def opt(k, r, h, ts, wide):
        start = int(h in ("0", "1", "p"))
        out = list(ts)

        def value(t):
            return sum(v * keys[0][w[0]] * keys[1][w[1]] for w, v in rows(k, h, t, r))

        for _ in range(3):
            last = tuple(out)
            keys = [labels(ev(t)) for t in out[start:]]
            if start:
                t = out[0]
                co = coef(
                    [(x + (z + y if h == "1" else y + z), 1.0) for x, y, z in words],
                    [labels(ev(t)) for t in out],
                    0,
                )
                cand = [t, fit(shape(t), co, int(h != "p"))[1]]
                if wide and h != "p":
                    cand.extend(
                        fit(u, co, 1)[1]
                        for o in "ab"
                        for u in shapes(k, o)
                        if k < 5 or allowed(u)
                    )
                best = max(cand, key=value)
                gain = defaultdict(lambda: defaultdict(float))
                right = labels(ev(best[1])) if h == "p" else {"*": 1.0}
                for w, poly in plan(k, h, best):
                    m = keys[0][w[1]] * keys[1][w[2]] * right[w[0]]
                    for (src, d, x), n in poly.items():
                        if src is None:
                            continue
                        i, j, q = src
                        # If two slots take the same table entry, keep them tied.
                        for a in range(len(b[i]) - 1):
                            v = b[i][a][q] + (
                                (r - 1) * moments(i, a, q)[x[0] == -1] if x[0] else 0.0
                            )
                            gain[i, j][a] += m * n * z**d * v

                def replace(t):
                    if type(t) == str:
                        return t
                    i = size(t[0])
                    return (
                        replace(t[0]),
                        t[1],
                        *(
                            max(gain[i, j], key=gain[i, j].get) if gain[i, j] else j
                            for j in t[2:]
                        ),
                    )

                out[0] = max([best, replace(best)], key=value)
            tbl = rows(k, h, out[0], r)
            for j in range(start, len(ts)):
                co = coef(tbl, keys, j - start)
                t = out[j]
                opts = near(shape(t)) if wide else [shape(t)]
                out[j] = max(
                    [t] + [fit(u, co)[1] for u in opts], key=lambda u: dot(ev(u), co)
                )
                keys[j - start] = labels(ev(out[j]))
            if tuple(out) == last:
                break
        return h, tuple(out)

    return opt


def step_new(T, F, b, M, wide=False):
    opt = fitter(b, M)
    res = []
    for k, row in enumerate(T, 1):
        use = defaultdict(list)
        for i in range(90, 340):
            r = 1 + i / 5000
            j = max(b[k], key=lambda x: dot((1, r), b[k][x]))
            use[j].append(r)
        res.append(
            tuple(
                opt(k, sum(use[j]) / len(use[j]), h, ts, wide) if use[j] else (h, ts)
                for j, (h, ts) in enumerate(row)
            )
        )
    return tuple(res), opt(0, 1, "end", F, wide)[1]


def refine(T, F, b, M):
    opt = fitter(b, M)
    ev, _, _ = layer(b)
    z = s.z0

    def estimate(k, h, ts):
        if h in ("small", "base"):
            a = [labels(ev(t)) for t in ts]
            return tuple(
                sum(
                    prod(c[y] for c, y in zip(a, w)) * s.pol[u][i]
                    for u, w in (SHORT if h == "small" else doc["rows"][k - 1])
                )
                for i in (0, 1)
            )
        a, c = 0, 0
        cols = [labels(ev(t)) for t in ts]
        cols[0] = labels(ev(ts[0][1])) if h == "p" else {"*": 1.0}
        for w, poly in plan(k, h, ts[0]):
            v = prod(d[x] for d, x in zip(cols, w))
            for (src, d, x), n in poly.items():
                m = v * n * z**d
                if src is None:
                    a += m
                    if x[0] == -1:
                        c += m
                else:
                    i, j, q = src
                    a += m * b[i][j][q]
                    if x[0]:
                        c += m * sum(
                            val
                            for y, val in M[i, j].items()
                            if (y[0] == -1) == q and x[0] * y[1] == -1
                        )
        return a - c, c

    out = []
    for k, row in enumerate(T, 1):
        new = list(row)
        seen = set()
        grid = [1 + i * 0.001 for i in range(18, 74)]
        vals = [b[k][j] for j in range(len(row))]
        for r in grid:
            if not row:
                break
            j = max(range(len(row)), key=lambda a: dot(b[k][a], (1, r)))
            h, t = opt(k, r, *row[j], False)
            if (h, t) in new or (h, t) in seen:
                continue
            seen.add((h, t))
            x = estimate(k, h, t)
            g = dot(x, (1, r)) - max(dot(a, (1, r)) for a in vals)
            if g > 2e-10:
                new.append((h, t))
                vals.append(x)
                if g > 1e-7:
                    print("gain", k, r, g * 1e6, flush=True)
        out.append(tuple(new))
    print([len(x) for x in out], flush=True)
    return tuple(out)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Pass a new output filename")
    dest = Path(sys.argv[1])
    if dest.exists():
        sys.exit("Output already exists")
    data = json.loads((HERE.parent / "horizon/schedule.json").read_bytes())
    T = freeze(data["tables"])
    F = freeze(data["terminal"])
    rate = 3.25885804
    # The private tree heuristic retains polish.py's direct-row prices.
    # Full schedule evaluations use the trial rate for every row.
    for i in range(3):
        b, M = run(T, F, rate)
        T, F = step_new(T, F, b, M, i == 1)
    b, M = run(T, F, rate)
    T = refine(T, F, b, M)
    for i in range(3):
        b, M = run(T, F, rate, 60)
        T, F = step_new(T, F, b, M)
    for i in range(6):
        T, F = compact(T, F)
    print("Final option counts", [len(x) for x in T])
    with dest.open("x") as fp:
        json.dump(dict(tables=T, terminal=F, depth=85), fp, separators=(",", ":"))
