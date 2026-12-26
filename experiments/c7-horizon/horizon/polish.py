"""Heuristic policy improvement starting from the prefix extension."""
from pathlib import Path
import json, sys
from functools import cache
from math import prod

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check import SHORT

sys.path.insert(0, str(HERE.parent / "spine"))
from search_spine import s, parity, size, labels, cols, words, compact, shapes, allowed
from search import freeze, evaluator2, dot, coef
from geometry import prepare, compact_tree

project = prepare(s.doc, s.mass)
s.z0 = 3.25885805**-5
for u, m in s.mass.items():
    s.pol[u] = tuple(
        sum(n * s.z0**d for (d, e, o), n in m.items() if int(not e) == bit)
        for bit in (0, 1)
    )


@cache
def shape(t):
    if type(t) == str:
        return t
    return (shape(t[0]), shape(t[1])) + (() if len(t) == 2 else (0, 0))


def sub(t):
    yield t
    if type(t) != str:
        yield from sub(t[0])
        yield from sub(t[1])


pool = sorted(
    {
        u
        for ts in cols.values()
        for col in ts
        for t in col
        for u in sub(t)
        if size(u) >= 5
    },
    key=str,
)


@cache
def valid(t, sp=False):
    if type(t) == str:
        return True
    if len(t) == 2:
        return not sp and valid(t[0]) and valid(t[1])
    return valid(t[0], True) and valid(t[1], sp)


@cache
def variants(t):
    if type(t) == str:
        return ("a", "b", ("a", "b", 0, 0), ("b", "a", 0, 0))
    l, r = t[:2]
    out = {t, l, r, (l, r), (l, r, 0, 0)}
    for u in variants(l):
        out.add((u, r) + t[2:])
    for u in variants(r):
        out.add((l, u) + t[2:])
    for x in "ab":
        out.update([(t, x, 0, 0), (x, t, 0, 0)])
    if type(l) != str:
        out.add((l[0], (l[1], r) + t[2:]) + l[2:])
    if type(r) != str:
        out.add(((l, r[0]) + t[2:], r[1]) + r[2:])
    return sorted((u for u in out if valid(u)), key=str)


@cache
def near(t):
    opts = set(variants(t)) | set(pool)
    if type(t) != str:
        l, r = t[:2]
        opts.update((l, u) + t[2:] for u in pool)
        if len(t) == 2:
            opts.update((u, r) for u in pool)
        else:
            opts.update(
                (u, r, 0, 0)
                for k in range(max(1, size(l) - 3), min(11, size(l) + 4))
                for o in "ab"
                for u in shapes(k, o)
                if k < 4 or allowed(u)
            )
    return sorted(opts, key=str)


@cache
def marked(t, prefix):
    return project(compact_tree(t), prefix)


def layer(bank):
    @cache
    def ev(t):
        if type(t) == str:
            return s.leaf(t)
        x, y = ev(t[0]), ev(t[1])
        k = size(t[0])
        if len(t) == 2:
            p, q = x[2], x[3] + x[4]
            return s.join(x, y, p, q, p, q, p, q, p, q)
        return s.join(
            x,
            y,
            *parity(k),
            *(z for i in t[2:] for z in (bank[k][i] if i >= 0 else parity(k)))
        )

    @cache
    def rows(k, h, t):
        if h in ("small", "base"):
            return [
                (w, *s.pol[u])
                for u, w in (SHORT if h == "small" else s.doc["rows"][k - 1])
            ]
        if h == "end":
            return [(w, 1.0, 0.0) for w in words]
        right = labels(ev(t[1])) if h == "p" else {"*": 1.0}
        left = labels(ev(t))
        result = []
        for (x, y, z), parts in zip(words, marked(t, h == "p")):
            q = sum(n * right[a] for _, a, n in parts) * s.z0**k
            if h == "1":
                y, z = z, y
            result.append((y + z, left[x] - q, q))
        return result

    @cache
    def pair(k, h, ts):
        start = int(h in ("p", "0", "1"))
        keys = [labels(ev(t)) for t in ts[start:]]
        a = b = 0
        for w, p, q in rows(k, h, ts[0] if start else None):
            v = prod(c[x] for c, x in zip(keys, w))
            a += p * v
            b += q * v
        return a, b

    return ev, rows, pair


def evaluate(tables, terminal):
    b = {
        k: {j: parity(k) for j in range(-1, len(row))}
        for k, row in enumerate(tables, 1)
    }
    for _ in range(85):
        ev, rows, pair = layer(b)
        b = {
            k: {-1: parity(k), **{i: pair(k, *opt) for i, opt in enumerate(row)}}
            for k, row in enumerate(tables, 1)
        }
    ev, rows, pair = layer(b)
    return b, pair(0, "end", terminal)[0] - 1


def improve(bank, k, r, h, ts, wide):
    fit = evaluator2(bank)
    ev, rows, pair = layer(bank)
    out = list(ts)
    start = int(h in ("p", "0", "1"))

    def score(t):
        return dot(pair(k, h, (t, *out[1:])), (1, r))

    for _ in range(3):
        last = tuple(out)
        if start:
            t = out[0]
            co = coef(
                [(x + (z + y if h == "1" else y + z), 1.0) for x, y, z in words],
                [labels(ev(t)) for t in out],
                0,
            )
            if h == "p":
                opts = [
                    (shape(t[0]), u, 0, 0)
                    for u in (near(shape(t[1])) if wide else [shape(t[1])])
                ]
                candidates = [fit(u, co)[1] for u in opts]
            else:
                opts = (
                    [u for o in "ab" for u in shapes(k, o) if k < 5 or allowed(u)]
                    if wide
                    else [shape(t)]
                )
                candidates = [fit(u, co, 1)[1] for u in opts]
            out[0] = max([t] + candidates, key=score)
        tbl = [(w, p + r * q) for w, p, q in rows(k, h, out[0] if start else None)]
        for j in range(start, len(ts)):
            co = coef(tbl, [labels(ev(t)) for t in out[start:]], j - start)
            t = out[j]
            opts = near(shape(t)) if wide else [shape(t)]
            out[j] = max(
                [t] + [fit(u, co)[1] for u in opts], key=lambda u: dot(ev(u), co)
            )
        if tuple(out) == last:
            break
    return h, tuple(out)


def step(T, term, b, wide):
    result = []
    for k, row in enumerate(T, 1):
        nxt = []
        use = [[] for _ in row]
        for i in range(90, 340):
            r = 1 + i / 5000
            j = max(b[k], key=lambda x: dot((1, r), b[k][x]))
            if j >= 0:
                use[j].append(r)
        for j, (h, ts) in enumerate(row):
            if not use[j]:
                nxt.append((h, ts))
                continue
            r = sum(use[j]) / len(use[j])
            nxt.append(improve(b, k, r, h, ts, wide))
        result.append(nxt)
    term = improve(b, 0, 1, "end", term, True)[1]
    return result, term


if __name__ == "__main__":
    data = json.loads((HERE / "incumbent.json").read_bytes())
    tables = freeze(data["tables"])
    term = freeze(data["terminal"])
    best = -1
    for i in range(7):
        b, v = evaluate(tables, term)
        print(i, v, flush=True)
        if v > best:
            best = v
            t, f = tables, term
            for _ in range(4):
                t, f = compact(t, f)
            output = dict(tables=t, terminal=f, depth=85)
        tables, term = step(tables, term, b, i in [0, 3])
    with Path(sys.argv[1]).open("x") as dst:
        json.dump(output, dst, separators=(",", ":"))
