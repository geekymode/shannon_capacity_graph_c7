"""Decimal evaluation with cell-box counts and the shared separation graph."""
from decimal import Decimal as D, localcontext, ROUND_FLOOR
from functools import cache
from hashlib import sha256
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from geometry import prepare, compact_tree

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
    weights = {}
    for u, counts_u in counts.items():
        weights[u] = tuple(
            sum(
                (
                    n * z**width
                    for (width, sign), n in counts_u.items()
                    if (sign == -1) == odd
                ),
                D(0),
            )
            for odd in (False, True)
        )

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

    project = prepare(base, counts, signed=True)
    from decimal import ROUND_CEILING

    @cache
    def marked(k, n):
        with localcontext() as ctx:
            ctx.rounding = ROUND_CEILING
            ceiling = n * (D(1) / (t**5)) ** k
        return n * z**k, ceiling

    @cache
    def ordinary(u):
        if type(u) == str:
            return (S["N"], S["A"], S["D"]) if u == "a" else (S["N"], S["D"], S["A"])
        n, i, g = ordinary(u[0])
        v, h, w = ordinary(u[1])
        return n * v + (i + g) * (h + w), i * v + n * w, g * v + n * h

    @cache
    def projected(u, prefix):
        return project(compact_tree(u), prefix)

    def pair(k, key, ts):
        cols = list(map(column, ts))
        a = b = D(0)
        if key in ("0", "1", "p"):
            u = ts[0]
            if key == "p":
                left = column(u[0])
                left["N"], left["A"], left["D"] = ordinary(u[0])
                for j, names in zip(u[2:], ("pq", "rs", "uv")):
                    if j >= 0:
                        left[names[0]], left[names[1]] = prev[k][j]
                right = column(u[1])
            else:
                left = cols[0]
                right = {"*": D(1)}
            for (_, y, g), parts in zip(
                base["inner"][0], projected(u, key == "p"), strict=True
            ):
                if key == "1":
                    y, g = g, y
                pp = qq = D(0)
                for first, last, n in parts:
                    lo, hi = marked(k, n)
                    assert left[first] >= hi
                    pp += (left[first] - hi) * right[last]
                    qq += lo * right[last]
                a += pp * cols[1][y] * cols[2][g]
                b += qq * cols[1][y] * cols[2][g]
            return a, b
        rows = base["rows"][k - 1] if key == "base" else SHORT
        for index, word in rows:
            value = product(cols, word)
            x, y = weights[index]
            a += x * value
            b += y * value
        return a, b

    def freeze(x):
        return tuple(map(freeze, x)) if isinstance(x, list) else x

    tables = dict(enumerate(freeze(schedule["tables"]), 1))
    prev = {k: [initial(k)] * len(opts) for k, opts in tables.items()}
    for _ in range(schedule["depth"]):
        prev = {k: [pair(k, key, ts) for key, ts in opts] for k, opts in tables.items()}
        evaluate.cache_clear()
    cols = list(map(column, freeze(schedule["terminal"])))
    return sum(product(cols, w) for w in base["inner"][0])


if __name__ == "__main__":
    base = json.loads((here.parent.parent / "c7-pair-trades" / "strongest.json").read_bytes())
    schedule = json.loads((here / "schedule.json").read_bytes())
    # The original trees here check the base geometry only. check.py checks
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
