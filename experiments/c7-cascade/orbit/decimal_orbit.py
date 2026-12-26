"""Decimal evaluation with cell-box counts and the shared separation graph."""
from decimal import Decimal as D, localcontext, ROUND_FLOOR
from functools import cache
from hashlib import sha256
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import profiles

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
here = Path(__file__).resolve().parent
src = here.parent.parent / "c7-pair-trades" / "iterated"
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
    z = D(1) / t**5
    S = {a: len(words) * z for a, words in base["seed"].items()}
    assert S["H"] == S["V"]
    even = cells.box(base["seed"]["N"])
    odd = cells.box(base["seed"]["A"] + base["seed"]["D"])

    def sign(x):
        box = cells.cells(x)
        assert not box.isdisjoint(even | odd)
        return int(box.isdisjoint(odd)) - int(box.isdisjoint(even))

    seed, plan = profiles.build(base, SHORT, sign)

    @cache
    def initial(k):
        a, b = D(1), D(0)
        for _ in range(k):
            a, b = a * S["N"] + b * (S["A"] + S["D"]), b * S["N"] + a * (
                S["A"] + S["D"]
            )
        return a, b

    # H,V have equal weights. R,K agree, X=L+R and W=Z+K.
    @cache
    def evaluate(t):
        if isinstance(t, str):
            i, g = (S[a] for a in ("AD" if t == "a" else "DA"))
            n = S["N"]
            return 1, S["B"], S["H"], n, i, g, n, g, n + i, i, n
        k, b, h, v, i, g, l, r, j, y, w = evaluate(t[0])
        m, B, H, V, I, G, *_ = evaluate(t[1])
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

    @cache
    def rotate(x, suffix):
        return tuple(suffix[i] * x[(i + 1) % 4] for i in range(4))

    @cache
    def transformed(call, suffix):
        k, j, q = call
        values = defaultdict(D)
        for u, m in current[k][j].items():
            if (u[0] < 0) == q:
                values[rotate(u, suffix)] += m
        return values

    @cache
    def polynomial(k, key, t):
        return [
            (
                w,
                tuple(
                    (src, x, n * z**degree) for (src, degree, x), n in poly.items()
                ),
            )
            for w, poly in plan(k, key, t)
        ]

    def update(k, key, ts):
        if key in ("small", "base"):
            cols = list(map(column, ts))
            t = None
        else:
            t = ts[0]
            cols = [
                column(t[1]) if key == "p" else {"*": D(1)},
                column(ts[1]),
                column(ts[2]),
            ]
        result = defaultdict(D)
        for w, parts in polynomial(k, key, t):
            row = defaultdict(D)
            for call, x, factor in parts:
                if call is None:
                    row[x] += factor
                else:
                    for v, m in transformed(call, x).items():
                        row[v] += factor * m
            price = product(cols, w)
            for v, m in row.items():
                result[v] += price * m
        return result

    def split(hist):
        pair = [D(0), D(0)]
        for u, m in hist.items():
            pair[u[0] < 0] += m
        return pair

    def freeze(x):
        return tuple(map(freeze, x)) if type(x) == list else x

    tables = dict(enumerate(freeze(schedule["tables"]), 1))
    current = {
        k: [{x: n * z**d for (_, d, x), n in seed(k).items()}] * len(opts)
        for k, opts in tables.items()
    }
    for _ in range(schedule["depth"]):
        prev = {k: list(map(split, lst)) for k, lst in current.items()}
        current = {k: [update(k, *opt) for opt in opts] for k, opts in tables.items()}
        transformed.cache_clear()
        evaluate.cache_clear()
    prev = {k: list(map(split, lst)) for k, lst in current.items()}
    cols = list(map(column, freeze(schedule["terminal"])))
    return sum(product(cols, w) for w in base["inner"][0])


if __name__ == "__main__":
    base = json.loads((here.parent.parent / "c7-pair-trades" / "strongest.json").read_bytes())
    schedule = json.loads((here / "schedule.json").read_bytes())
    # The original trees here check the base geometry only. verify_orbit.py checks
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
