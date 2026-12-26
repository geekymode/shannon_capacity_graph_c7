"""Decimal evaluation with cell-box counts and the shared separation graph."""
from decimal import Decimal as D, localcontext, ROUND_FLOOR
from functools import cache
from hashlib import sha256
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reduced import Graph, decode, reduce_doc, EXITS
from verify import BASE, SOURCE

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
here = Path(__file__).resolve().parent
src = SOURCE
assert sha256((src / "iter_audit.py").read_bytes()).hexdigest() == (
    "034884441368702005b823c6764ab100952f7e59472badb6762caf62875abe26"
)
sys.path.insert(0, str(src))
import iter_audit as cells

SHORT = [
    [2, "HB"],
    [2, "XH"],
    [1, "IH"],
    [1, "BB"],
    [0, "VB"],
    [5, "HK"],
    [4, "VV"],
    [6, "XR"],
    [6, "KZ"],
    [3, "VJ"],
    [4, "BY"],
    [4, "IR"],
    [4, "JZ"],
    [7, "XV"],
]


def calculate(base, schedule, counts, t):
    from collections import Counter

    raw = set().union(
        *base["seed"].values(), *(u for u in base["public"] if type(u[0]) == int)
    )
    used = Counter(c for x in raw for c in cells.cells(x))
    assert len(EXITS) == 2 and all(used[c] == 1 for x in EXITS for c in cells.cells(x))
    base = reduce_doc(base)
    unit = D(1) / t**5
    z = sum(D(2) ** i * unit ** (i + 1) for i in range(13))
    S = {a: len(words) * z for a, words in base["seed"].items()}
    assert S["H"] == S["V"]
    even = cells.box(base["seed"]["N"])
    odd = cells.box(base["seed"]["A"] + base["seed"]["D"])

    def sign(x):
        box = cells.cells(x)
        assert not box.isdisjoint(even | odd)
        return int(box.isdisjoint(odd)) - int(box.isdisjoint(even))

    compiler = Graph(base, SHORT, sign)

    @cache
    def initial(k):
        a, b = D(1), D(0)
        for _ in range(k):
            a, b = a * S["N"] + b * (S["A"] + S["D"]), b * S["N"] + a * (
                S["A"] + S["D"]
            )
        return a, b

    # H,V have equal weights. R,K agree, X=L+R and W=Z+K.
    alphabet = set().union(*base["seed"].values())
    special = set()
    occupancy = Counter(c for x in alphabet for c in cells.cells(x))
    for x in alphabet:
        if all(occupancy[c] == 1 for c in cells.cells(x)):
            special.add(x)
    assert len(special) == 30
    coded = sum(D(30) ** i * z ** (i + 1) for i in range(21))
    reduced = {
        a: len(set(words) - special) * coded for a, words in base["seed"].items()
    }
    assert reduced["H"] == reduced["V"]

    @cache
    def evaluate(t, encode=True):
        if isinstance(t, str):
            leaf = reduced if encode else S
            i, g = (leaf[a] for a in ("AD" if t == "a" else "DA"))
            n = leaf["N"]
            return 1, leaf["B"], leaf["H"], n, i, g, n, g, n + i, i, n
        k, b, h, v, i, g, l, r, j, y, w = evaluate(t[0], encode and len(t) == 2)
        m, B, H, V, I, G, *_ = evaluate(t[1], encode)
        if len(t) == 2:
            a, d = v, i + g
            (p, q) = (s, f) = (u, e) = (a, d)
        else:
            a, d = initial(k)
            (p, q), (s, f), (u, e) = [
                (a, d) if ix == -1 else prev[k][ix] for ix in t[2:]
            ]
        return (
            k + m,
            b * B + h * (I + G) + d * H,
            h * V + a * H,
            v * V + q * G + f * I,
            i * V + p * G,
            g * V + s * I,
            l * V + q * G,
            r * V + I,
            j * V + G,
            y * V + u * G,
            w * V + e * G,
        )

    def column(t):
        _, b, h, v, i, g, l, r, j, y, w = evaluate(t)
        return dict(
            B=b,
            H=h,
            V=h,
            T=v,
            I=i,
            G=g,
            L=l,
            R=r,
            K=r,
            X=l + r,
            J=j,
            Y=y,
            Z=w,
            W=w + r,
            **{"*": D(1)}
        )

    def product(cols, word):
        value = D(1)
        for col, a in zip(cols, word, strict=True):
            value *= col[a]
        return value

    from collections import defaultdict

    from itertools import product as cartesian

    signs = list(cartesian((-1, 0, 1), repeat=4))
    lookup = {x: {y: tuple(a * b for a, b in zip(x, y)) for y in signs} for x in signs}

    @cache
    def constant(i):
        values = defaultdict(D)
        for degree, x, n in compiler.nodes[i][1]:
            if i == compiler.wild:
                assert degree == 0 and n == 1
                values[0, (1,) * 4] += D(1)
            else:
                assert degree == 1
                values[1, x] += n * z
        return values

    def update(k, key, ts):
        t = None
        if decode(key)[0] in ("base", "small"):
            cols = list(map(column, ts))
        else:
            t = ts[0]
            cols = [
                column(t[1]) if key == "p" else {"*": D(1)},
                column(ts[1]),
                column(ts[2]),
            ]
        out = defaultdict(D)
        for w, i in compiler.plan(k, key, t):
            price = product(cols, w)
            for (d, x), v in hist[i].items():
                n = k - d
                assert n >= 0
                if not n:
                    out[x] += price * v
                elif not x[0]:
                    out[(0,) * 4] += price * v
                else:
                    j = schedule["fill"][n - 1]
                    tail = current[n][j] if x[0] > 0 and j >= 0 else seeds[n]
                    for y, weight in tail.items():
                        out[lookup[x][y]] += price * v * weight
        return out

    def split(hist):
        pair = [D(0), D(0)]
        for u, m in hist.items():
            pair[u[0] < 0] += m
        return pair

    def freeze(x):
        return tuple(map(freeze, x)) if type(x) == list else x

    tables = dict(enumerate(freeze(schedule["tables"]), 1))
    seeds = {
        k: {x: n * z**d for (_, d, x), n in compiler.initial(k).items()}
        for k in tables
    }
    current = {k: [seeds[k]] * len(row) for k, row in tables.items()}
    for k, row in tables.items():
        for key, ts in row:
            compiler.plan(
                k, key, None if decode(key)[0] in ("base", "small") else ts[0]
            )
    for _ in range(schedule["depth"]):
        hist = []
        for i, (op, args) in enumerate(compiler.nodes):
            if op == "constant":
                values = constant(i)
            elif op == "filter":
                source, flag = args
                values = {
                    u: m for u, m in hist[source].items() if (u[1][0] > 0) == flag
                }
            elif op == "unturned":
                k, j, q = args
                values = {
                    (k, u): m for u, m in current[k][j].items() if (u[-1] < 0) == q
                }
            elif op == "call":
                k, j, q = args
                values = {
                    (k, u[1:] + u[:1]): m
                    for u, m in current[k][j].items()
                    if (u[0] < 0) == q
                }
            elif op == "sum":
                values = defaultdict(D)
                for j in args:
                    for u, m in hist[j].items():
                        values[u] += m
            else:
                assert op == "product"
                values = defaultdict(D)
                left, right = args
                for (d, u), m in hist[left].items():
                    row = lookup[u]
                    for (e, v), n in hist[right].items():
                        values[d + e, row[v]] += m * n
            hist.append(values)
        prev = {k: list(map(split, lst)) for k, lst in current.items()}
        current = {k: [update(k, *opt) for opt in opts] for k, opts in tables.items()}

        evaluate.cache_clear()
    prev = {k: list(map(split, lst)) for k, lst in current.items()}
    cols = list(map(column, freeze(schedule["terminal"])))
    return sum(product(cols, w) for w in base["inner"][0])


if __name__ == "__main__":
    base = json.loads(BASE.read_bytes())
    schedule = json.loads((here / "schedule.json").read_bytes())
    # The original trees here check the base geometry only. check_surge.py checks
    # the new trees and their expanded set of separation rules.
    counts = cells.check(base)
    with localcontext() as ctx:
        ctx.prec = 80
        ctx.rounding = ROUND_FLOOR
        t = D((here / "rate.txt").read_text().strip())
        assert len(t.as_tuple().digits) <= 16
        value = calculate(base, schedule, counts, t)
        print("Directed decimal weight at", t, "at least", value)
        assert value > 1
        print("PASS cell-box projections and decimal arithmetic")
