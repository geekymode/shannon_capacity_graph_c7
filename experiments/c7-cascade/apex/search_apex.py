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
        assert next(a, None) is None
    minimal = []
    for k, row in enumerate(tables):
        needed = sorted({j for step in routes for j in step[k]})
        for step in routes:
            step[k] = [needed.index(j) for j in step[k]]
        minimal.append([row[j] for j in needed])
    return dict(tables=minimal, terminal=H, fill=f, depth=len(paths), routes=routes)


def compute(
    tables,
    menus,
    terminal,
    fill,
    depth,
    rate,
    start,
    sensitivity,
    hold,
    checkpoints=(),
    change=None,
):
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
    M = {
        (k, j): hist(C.initial(k))
        for k, row in enumerate(menus, 1)
        for j in range(len(row))
    }

    def bank():
        return {
            k: {-1: parity(k), **{j: split(M[k, j]) for j in range(len(row))}}
            for k, row in enumerate(menus, 1)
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

    g = {
        (k, j): np.array(a)
        for k, row in enumerate(sensitivity, 1)
        for j, a in enumerate(row)
    }
    snapshots = {}
    assert hold == 0
    for it in range(depth):
        if it == change:
            late = json.loads((HERE.parent / "summit" / "prefit.json").read_bytes())[
                "sensitivity"
            ]
            g = {
                (k, j): np.array(v)
                for k, row in enumerate(late, 1)
                for j, v in enumerate(row)
            }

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

        # Rank whole options at this width. Only previous-round moments enter.
        for k, row in enumerate(menus, 1):
            block = [update(k, z, *t) for z, t in enumerate(tables[k - 1])]
            for j, (price, ix) in enumerate(row):
                r = price - 1
                if it >= start and (v := g.get((k, j))) is not None and v[0] > 1e-10:
                    z = max(range(len(block)), key=lambda i: v @ block[i])
                else:
                    z = max(
                        ix,
                        key=lambda i: block[i][0]
                        + r * (block[i][54] - block[i][27]) / 2,
                    )
                nxt[k, j] = block[z]
                route.append(z)
        paths.append(route)
        M.update(nxt)
        if change is not None and it + 1 in (change, depth):
            print(
                "Round",
                it + 1,
                "trial excess",
                layer2(bank())[2](0, "end", term)[0] - 1,
                flush=True,
            )
        if it + 1 in checkpoints:
            active = {
                k: {j: v for j, v in row.items() if j < len(menus[k - 1])}
                for k, row in bank().items()
            }
            snapshots[it + 1] = active, dict(nxt), route

    return snapshots, paths


def select(d):
    _, paths = compute(**d)
    return pack(d["terminal"], d["tables"], paths, d["menus"], d["fill"])


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3) or (
        len(sys.argv) == 3 and sys.argv[2] != "--control"
    ):
        sys.exit("Supply a fresh output filename")
    d = json.loads((HERE / "prefit.json").read_bytes())
    if len(sys.argv) == 3:
        d["change"] = None
    print("Trial rate", d["rate"], "options", sum(map(len, d["tables"])))
    out = select(d)
    print("Retained options", sum(map(len, out["tables"])))
    with open(sys.argv[1], "x") as fp:
        json.dump(out, fp, separators=(",", ":"))
