"""NumPy search from the expanded bank. Verification does not depend on this module."""
import json, sys
from pathlib import Path
from math import prod
from functools import cache
from collections import defaultdict
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import isolated
from isolated import decode
from custom_graph import size
from search_prism import (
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
    dot,
    coef,
    near,
    profile,
    hist,
    align,
    split,
    setrate,
)

C = isolated.Graph(doc, SHORT, sign)


def layer2(b):
    ev = layer(b)[0]

    @cache
    def mod(t):
        if type(t) == str:
            z = s.z0
            B, H, N, I, D, *_ = s.leaf(t)
            B -= 32 * z
            N -= 32 * z
            return tuple(x / (1 - 32 * z) for x in [B, H, N, I, D, N, D, N + I, I, N])
        x, y = ev(t[0]), mod(t[1])
        k = size(t[0])
        if len(t) == 2:
            x = mod(t[0])
            p, q = x[2], x[3] + x[4]
            return s.join(x, y, p, q, p, q, p, q, p, q)
        return s.join(
            x,
            y,
            *parity(k),
            *(z for i in t[2:] for z in (b[k][i] if i >= 0 else parity(k)))
        )

    def terminal(k, h, ts):
        cols = [labels(mod(t)) for t in ts]
        return sum(prod(c[a] for c, a in zip(cols, w)) for w in words), 0

    return mod, None, terminal


def evaluate2(tables, term, depth=70, rate=3.2588582, start=None):
    setrate(rate)
    plans = {}
    for k, row in enumerate(tables, 1):
        for j, (h, ts) in enumerate(row):
            t = None if decode(h)[0] in ("base", "small") else ts[0]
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

    for _ in range(depth):
        ev, _, pair = layer2(bank())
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
    return layer2(b)[2](0, "end", term)[0] - 1, b, M


def values(M):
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

    return get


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
            return (s.leaf(t) if mode else layer2(bank)[0](t)), t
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
            for w, i in C.plan(k, h, ts[0] if kind not in ("base", "small") else None):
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


def compact(U, G):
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

    return tuple(
        tuple((rename(k, h), tuple(map(fix, ts))) for h, ts in row)
        for k, row in enumerate(out, 1)
    ), tuple(map(fix, G))


if __name__ == "__main__":
    if len(sys.argv) != 2 or Path(sys.argv[1]).exists():
        sys.exit("Pass a new output path")
    data = json.loads((HERE / "prefit.json").read_bytes())
    U, G = freeze(data["tables"]), freeze(data["terminal"])
    for step in range(5):
        v, b, M = evaluate2(U, G)
        print(step, v, flush=True)
        if step < 4:
            U, G = refine(U, G, b, M, step == 1)
    for _ in range(5):
        U, G = compact(U, G)
    with open(sys.argv[1], "x") as dest:
        json.dump(dict(tables=U, terminal=G, depth=85), dest, separators=(",", ":"))
