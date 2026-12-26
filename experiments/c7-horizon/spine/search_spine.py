"""Optimize list pairs using direct public rows or a projected public tree."""
from pathlib import Path
import sys
import json
from functools import cache

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "multilist"))
import search as s
from search import (
    mass,
    pol,
    words,
    coef,
    labels,
    cols,
    dot,
    library,
    choose,
    evaluator2,
    parity,
    size,
)

short_rows = [
    (2, "HB"),
    (2, "XH"),
    (1, "IH"),
    (1, "BB"),
    (0, "VB"),
    (5, "HK"),
    (4, "VV"),
    (6, "XR"),
    (6, "KZ"),
    (3, "VJ"),
    (4, "BY"),
    (4, "IR"),
    (4, "JZ"),
    (7, "XV"),
]
motifs = [words, [a + c + b for a, b, c in words]]
cols.update(
    {
        int(k): s.freeze(v)
        for k, v in json.loads((HERE / "more.json").read_bytes()).items()
    }
)
s.z0 = 3.258857945**-5
pol.update(
    {
        u: tuple(
            sum(n * s.z0**d for (d, e, o), n in m.items() if int(not e) == bit)
            for bit in (0, 1)
        )
        for u, m in mass.items()
    }
)


@cache
def plain(n, o):
    if n == 1:
        return o
    return plain(n - 1, o), "b" if o == "a" else "a", 0, 0


@cache
def shapes(k, o):
    if k == 1:
        return (o,)
    return tuple(
        (l, plain(j, "a" if o == "b" else "b"), 0, 0)
        for j in range(1, min(k, 4))
        for l in shapes(k - j, o)
    )


@cache
def stat(t):
    # B,H,N,O on the sum and difference of the two unique parities
    if type(t) == str:

        def val(i):
            a = sum(n * s.z0**d for (d, e, o), n in mass[i].items() if e and not o)
            b = pol[i][1]
            return a + b, a - b

        return tuple(
            zip(val(1), val(4), val(5), [x + y for x, y in zip(val(0), val(2))])
        )
    return tuple(
        (b * B + h * W + w * H, h * V + v * H, v * V + w * W, v * W + w * V)
        for (b, h, v, w), (B, H, V, W) in zip(stat(t[0]), stat(t[1]))
    )


@cache
def bonus(t):
    p, m = stat(t)
    return {"B": (p[0] - m[0]) / 2, "H": (p[1] - m[1]) / 2, "V": (p[1] - m[1]) / 2}


def pubfit(k, co, r, fit):
    best = -1e10
    for o in "ab":
        for u in shapes(k, o):
            if k >= 6 and not allowed(u):
                continue
            v, t = fit(u, co, 1)
            ex = bonus(u)
            score = dot(v, co) + (r - 1) * (ex["B"] * co[0] + ex["H"] * co[1])
            if score > best:
                best = score
                win = (v, t, ex)
    return win


def prop(k, r, fit, which=0, start=None):
    mot = motifs[which]

    if not start:
        start = 3 if which == 0 else 5
    keys = [None, *library["initial"][start]]
    out = [None] * 3
    for _ in range(5):
        stable = True
        for i in range(3):
            co = coef([(w, 1.0) for w in mot], keys, i)
            if i == 0:
                v, t, ex = pubfit(k, co, r, fit)
                a = labels(v)
                assert abs(a["H"] - a["V"]) <= 1e-12
                keys[i] = {x: y + (r - 1) * ex.get(x, 0.0) for x, y in a.items()}
            else:
                v, t = max(
                    (fit(t, co) for t in cols[2][i - 1]), key=lambda z: dot(co, z[0])
                )
                keys[i] = labels(v)
            if t != out[i]:
                stable = False
            out[i] = t
        if stable:
            break
    a = b = 0
    for x, y, z in mot:
        w = keys[1][y] * keys[2][z]
        a += w * keys[0][x]
        b += w * ex.get(x, 0.0)
    return (a - r * b, b), tuple(out)


@cache
def allowed(t):
    # Keep the first three leaves and try blocks of one to three thereafter.
    r = []
    while type(t) != str:
        r.append(size(t[1]))
        t = t[0]
    return r[-2:] == [1, 1] and 3 not in r[2:] and (len(r) <= 7 or r.count(1) == len(r))


def fitnew(k, r, fit):
    opts = []
    if k in (1, 2, 3, 4):
        opts.append((*choose(k, r, fit), "base"))
    if k == 1:
        tmp = s.doc["rows"][0]
        initial = library["initial"][1]
        s.doc["rows"][0] = short_rows
        library["initial"][1] = library["initial"][3]
        try:
            opts.append((*choose(1, r, fit), "small"))
        finally:
            s.doc["rows"][0] = tmp
            library["initial"][1] = initial
    if k >= 3:
        for m in [0, 1] if k in [4, 5] else ([1] if k >= 5 else [0]):
            opts.append((*prop(k, r, fit, m, 3 if not m else 5), str(m)))
    return max(opts, key=lambda o: dot(o[0], (1, r)))


grid = (
    1.023,
    1.028,
    1.031,
    1.034,
    1.037,
    1.04,
    1.043,
    1.047,
    1.051,
    1.055,
    1.058,
    1.061,
    1.065,
    1.070,
    1.075,
)


def gen(b):
    nxt = {}
    trees = []
    for k in range(1, 11):
        fit = evaluator2(b)
        nxt[k] = {-1: parity(k)}
        opts = []
        for j, r in enumerate(grid):
            v, t, h = fitnew(k, r, fit)
            nxt[k][j] = v
            opts.append((h, t))
        trees.append(opts)
    nxt[11] = {-1: parity(11)}
    return nxt, trees + [[]]


def compact(rows, terminal):
    needed = [set() for _ in rows]

    def scan(t):
        if type(t) == str:
            return
        scan(t[0])
        scan(t[1])
        k = size(t[0]) - 1
        for j in t[2:]:
            if j >= 0 and j not in needed[k]:
                needed[k].add(j)
                for u in rows[k][j][1]:
                    scan(u)

    for t in terminal:
        scan(t)
    mapping = []
    tables = []
    for v, row in zip(needed, rows):
        keep = []
        m = {-1: -1}
        for i in sorted(v):
            if row[i] not in keep:
                keep.append(row[i])
            m[i] = keep.index(row[i])
        tables.append(keep)
        mapping.append(m)

    def fix(t):
        if type(t) == str:
            return t
        return (fix(t[0]), fix(t[1])) + tuple(mapping[size(t[0]) - 1][i] for i in t[2:])

    return [[(key, tuple(map(fix, ts))) for key, ts in row] for row in tables], tuple(
        map(fix, terminal)
    )


"""Measure each proposed finite schedule at the search point."""


def estimate(rows, terminal, depth):
    @cache
    def evaluate(t):
        if type(t) == str:
            return s.leaf(t)
        x, y = evaluate(t[0]), evaluate(t[1])
        k = size(t[0])
        if len(t) == 2:
            p, q = x[2], x[3] + x[4]
            return s.join(x, y, p, q, p, q, p, q, p, q)
        return s.join(x, y, *parity(k), *(z for i in t[2:] for z in previous[k][i]))

    def pair(k, h, ts):
        keys = [labels(evaluate(t)) for t in ts]
        a = b = 0
        if h in ("base", "small"):
            for i, w in short_rows if h == "small" else s.doc["rows"][k - 1]:
                v = s.prod(c[x] for c, x in zip(keys, w))
                a += v * pol[i][0]
                b += v * pol[i][1]
        else:
            ex = bonus(ts[0])
            for x, y, z in motifs[int(h)]:
                v = keys[1][y] * keys[2][z]
                a += v * (keys[0][x] - ex.get(x, 0.0))
                b += v * ex.get(x, 0.0)
        return (a, b)

    previous = {
        k: {j: parity(k) for j in range(-1, len(row))} for k, row in enumerate(rows, 1)
    }
    for _ in range(depth):
        previous = {
            k: {-1: parity(k), **{i: pair(k, *opt) for i, opt in enumerate(row)}}
            for k, row in enumerate(rows, 1)
        }
        evaluate.cache_clear()
    keys = [labels(evaluate(t)) for t in terminal]
    return sum(s.prod(c[x] for c, x in zip(keys, w)) for w in words) - 1


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Pass a new output file")
    dest = Path(sys.argv[1])
    if dest.exists():
        sys.exit("Output already exists")
    b = {k: {-1: parity(k), 0: v} for k, v in enumerate(library["pairs"], 1)}
    best = -1.0
    for i in range(10):
        b, rows = gen(b)
        value, terminal = choose(0, 1.0, evaluator2(b))

        for _ in range(3):
            rows, terminal = compact(rows, terminal)
        data = dict(tables=rows, terminal=terminal, depth=85)
        score = estimate(rows, terminal, 85)
        print(i + 1, score, flush=True)
        if score > best:
            best = score
            output = data
    with dest.open("x") as out:
        json.dump(output, out, separators=(",", ":"))
        out.write(chr(10))
