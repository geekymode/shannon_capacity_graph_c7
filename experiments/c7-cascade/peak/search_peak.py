"""Select one whole option per active slot and round from the fitted trees."""
from pathlib import Path
import sys, json
from math import prod
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "surge"))
import search_surge as search
from search_surge import (
    Graph,
    reduce_doc,
    freeze,
    layer2,
    parity,
    labels,
    align,
    profile,
    hist,
    split,
    decode,
    s,
)


def pack(H, tables, paths, menus, f):
    counts = list(map(len, menus))
    routes = []
    for step in paths:
        a = iter(step)
        routes.append([[next(a) for _ in range(k)] for k in counts])
        assert next(a, None) == None
    minimal = []
    for k, row in enumerate(tables):
        needed = sorted({j for step in routes for j in step[k]})
        for step in routes:
            step[k] = [needed.index(j) for j in step[k]]
        minimal.append([row[j] for j in needed])
    return dict(tables=minimal, terminal=H, fill=f, depth=len(paths), routes=routes)


def compute(tables, menus, terminal, fill, depth, rate):
    term = freeze(terminal)
    tables = freeze(tables)
    C = Graph(reduce_doc(search.doc), search.SHORT, search.sign)
    C.chosen = dict(enumerate(fill, 1))
    paths = []
    search.setrate(rate)
    plans = {}
    for k, row in enumerate(tables, 1):
        for j, (h, ts) in enumerate(row):
            t = None if decode(h)[0] in ("base", "small") else ts[0]
            plans[k, j] = C.filled(k, h, t)
    constants = {}
    selected = set()

    def select(i):
        if i in selected:
            return
        selected.add(i)
        op, args = C.nodes[i]
        if op == "constant":
            constants[i] = sum(n * s.z0**d * profile(x) for d, x, n in args)
        elif op in ("filter", "select"):
            select(args[0])
        elif op not in ("call", "unturned"):
            for v in args:
                select(v)

    for rows in plans.values():
        for w, i in rows:
            select(i)
    dynamic = [(i, *C.nodes[i]) for i in sorted(selected) if i not in constants]
    M = {(k, j): hist(C.initial(k)) for k, j in plans}

    def bank():
        return {
            k: {-1: parity(k), **{j: split(M[k, j]) for j in range(len(row))}}
            for k, row in enumerate(tables, 1)
        }

    def update(k, j, h, ts):
        if decode(h)[0] in ("base", "small"):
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

    for it in range(depth):
        ev, _, _ = layer2(bank())
        calls = {u: align(v) for u, v in M.items()}
        alt = {}
        vals = constants.copy()
        for i, op, args in dynamic:
            if op == "sum":
                vals[i] = sum(vals[j] for j in args)
            elif op == "product":
                vals[i] = vals[args[0]] * vals[args[1]]
            elif op == "select":
                v = vals[args[0]].reshape(3, -1)
                u = args[1]
                if u == 0:
                    vals[i] = np.concatenate((v[0] - v[2], np.zeros(54)))
                else:
                    mass = (v[2] + u * v[1]) / 2
                    vals[i] = np.concatenate((mass, u * mass, mass))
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
        nxt = {}
        route = []

        # A route is fixed for the entire option, including both output lists.
        for k, row in enumerate(menus, 1):
            for j, (price, ix) in enumerate(row):
                r = price - 1
                v = [update(k, z, *tables[k - 1][z]) for z in ix]
                a = max(
                    range(len(ix)),
                    key=lambda i: v[i][0] + r * (v[i][54] - v[i][27]) / 2,
                )
                nxt[k, j] = v[a]
                route.append(ix[a])
        paths.append(route)
        M.update(nxt)
    print(
        "Trial argument",
        rate,
        "estimated excess",
        layer2(bank())[2](0, "end", term)[0] - 1,
    )
    print(
        "Rounds",
        depth,
        "active slots",
        sum(map(len, menus)),
        "candidate options",
        sum(map(len, tables)),
    )
    return pack(term, tables, paths, menus, fill)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Supply a fresh output filename")
    out = compute(**json.loads((HERE / "prefit.json").read_bytes()))
    print("Retained options", sum(map(len, out["tables"])))
    with open(sys.argv[1], "x") as fp:
        json.dump(out, fp, separators=(",", ":"))
