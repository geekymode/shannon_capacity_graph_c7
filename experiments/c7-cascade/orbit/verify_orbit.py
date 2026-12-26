"""Integer enclosures for the four parity projections."""
from pathlib import Path
from functools import cache
from fractions import Fraction
from collections import Counter
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "horizon"))
import check as baseline
from check import old, rules, PAIRS, SHORT
import profiles


def setup(path=HERE / "schedule.json"):
    doc, mass, tables, forest, depth, width, _ = baseline.setup(path)
    even = set(doc["seed"]["N"])
    odd = set(doc["seed"]["A"] + doc["seed"]["D"])

    def sign(x):
        a = bool(old.hood(x) & even)
        b = bool(old.hood(x) & odd)
        assert a or b
        return int(a) - int(b)

    assert all(profiles.align(i) == baseline.align(i) for i in range(7**5))
    initial, plan = profiles.build(doc, SHORT, sign)
    return doc, tables, forest, depth, width, initial, plan


SCALE = 10**50
DEN = 10**14
RATE = (HERE / "rate.txt").read_text().strip()
scaled = Fraction(RATE) * DEN
assert scaled.denominator == 1 and 3 * DEN < scaled < 4 * DEN
NUM = int(scaled)


def weight(data, num, upper=False):
    doc, tables, forest, depth, width, initial, plan = data
    # Every product uses nonnegative factors. Reverse the rounding for
    # the upper enclosure, including at the initial fifth power.
    def div(a, b):
        return (a + b - 1) // b if upper else a // b

    def mul(a, b):
        return div(a * b, SCALE)

    def times(values):
        out = SCALE
        for x in values:
            out = mul(out, x)
        return out

    z = div(SCALE * DEN**5, num**5)

    @cache
    def power(n):
        return times([z] * n)

    @cache
    def tree(t, mode="main"):
        if isinstance(t, str):
            v = {a: len(s) * z for a, s in doc["seed"].items()}
            if t == "b":
                v.update(A=v["D"], D=v["A"], H=v["V"], V=v["H"])
            v.update(
                T=v["N"],
                I=v["A"],
                G=v["D"],
                L=v["N"],
                R=v["D"],
                J=v["N"] + v["A"],
                K=v["D"],
                X=v["N"] + v["D"],
                Y=v["A"],
                Z=v["N"],
                W=v["N"] + v["D"],
            )
        else:
            if len(t) == 2:
                left, right = tree(t[0]), tree(t[1])
            else:
                side = "plain" if mode == "plain" else "spine"
                left = tree(t[0], side).copy()
                right = tree(t[1], "main" if mode == "main" else "plain")
                k = width(t[0], side)
                for (p, q), index in zip(PAIRS, t[2:], strict=True):
                    if index >= 0:
                        left[p], left[q] = previous[k - 1][index]
            spec = dict(rules(tuple(j >= 0 for j in t[2:])))
            if mode != "main":
                spec.update({a: old.std[a] for a in "NAD"})
            v = {
                a: sum(mul(left[x], right[y]) for x, y in terms)
                for a, terms in spec.items()
            }
        v["*"] = SCALE
        return v

    def split(hist):
        return tuple(
            sum(n for x, n in hist.items() if (x[0] == -1) == q) for q in (False, True)
        )

    @cache
    def compile_rows(k, h, t):
        return [
            (w, [(src, x, n * power(d)) for (src, d, x), n in poly.items()])
            for w, poly in plan(k, h, t)
        ]

    @cache
    def aligned(i, j, q, x):
        out = Counter()
        for y, v in hist[i - 1][j].items():
            if (y[0] == -1) == q:
                out[profiles.multiply(y[1:] + y[:1], x)] += v
        return out.items()

    def evaluate(k, h, ts):
        if h in ("small", "base"):
            t = None
            cols = list(map(tree, ts))
        else:
            t = ts[0]
            cols = [tree(t[1]) if h == "p" else {"*": SCALE}, tree(ts[1]), tree(ts[2])]
        result = Counter()
        for w, terms in compile_rows(k, h, t):
            v = times(c[a] for c, a in zip(cols, w, strict=True))
            for src, x, n in terms:
                f = mul(v, n)
                if src is None:
                    result[x] += f
                else:
                    for u, m in aligned(*src, x):
                        result[u] += mul(f, m)
        return result

    hist = [
        [{x: n * power(d) for (_, d, x), n in initial(k).items()}] * len(row)
        for k, row in enumerate(tables, 1)
    ]
    for _ in range(depth):
        previous = [list(map(split, row)) for row in hist]
        hist = [[evaluate(k, *opt) for opt in row] for k, row in enumerate(tables, 1)]
        tree.cache_clear()
        aligned.cache_clear()
    previous = [list(map(split, row)) for row in hist]
    cols = list(map(tree, forest))
    return sum(
        times(v[x] for v, x in zip(cols, w, strict=True)) for w in doc["inner"][0]
    )


if __name__ == "__main__":
    data = setup()
    lo = weight(data, NUM) - SCALE
    hi = weight(data, NUM + 1, upper=True) - SCALE
    print("Excess at", NUM, "/", DEN, "at least", lo, "/", SCALE)
    print("Excess at", NUM + 1, "/", DEN, "at most", hi, "/", SCALE)
    assert lo > 0 > hi
    # Same Lovasz expression, with a tighter outward rounding.
    x = Fraction("3.31766720739409540")
    c = x / (7 - x)
    assert c > Fraction(4, 5) and 8 * c**3 - 4 * c**2 - 4 * c + 1 > 0
    print("PASS lower endpoint", RATE, "and Lovasz rounding")
