"""Check the multi-list C7 partial code. Python 3.10+, standard library."""
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = ROOT.parent / "c7-pair-trades" / "iterated"
BASE = ROOT.parent / "c7-pair-trades" / "strongest.json"
assert sha256((SOURCE / "iter_check.py").read_bytes()).hexdigest() == (
    "14fb2e347f44e28784f96bca1e609a56ac5ae6c97e46ac608c4915b7a1e5661c"
)
assert sha256(BASE.read_bytes()).hexdigest() == (
    "da1de93507a0bbad82be6af8839d72512c7008cbc76dbaf4f8c98c9e83d5b70e"
)
sys.path.insert(0, str(SOURCE))
import iter_check as old

# Each pair of fresh names has just two guaranteed edges. In particular,
# no separation between calls to distinct entries in the table is assumed.
PAIRS = ("pq", "rs", "uv")
EXTRA = old.both("pq qN rs sN uv vN")


@cache
def rules(active):
    if not active:
        return old.rules(())
    g, i, alt = active
    d = old.rules((g, i), alt)
    for role, terms in d.items():
        for j, term in enumerate(terms):
            if term[0] in "PQ":
                which = 2 if role in "YZW" else int(term[1] == "I")
                terms[j] = PAIRS[which]["PQ".index(term[0])] + term[1]
    return d


def check_rules():
    old.laws()
    for active in [(), *product((False, True), repeat=3)]:
        left = old.full | old.plain | EXTRA if active else old.full
        d = rules(active)

        def apart(x, y):
            return x[0] + y[0] in left or x[1] + y[1] in old.full

        for terms in d.values():
            assert all(apart(x, y) for x, y in combinations(terms, 2))
        for a, b in old.full:
            assert all(apart(x, y) for x, y in product(d[a], d[b]))
    # The plain join agrees with the ordinary recursion after promotion.
    # On a spine, the right child is plain and B,H,V stay ordinary.
    for a in "BHVNAD":
        target = sorted(t.translate(old.promote) for t in old.std[a])
        actual = rules((False, False, False))[a.translate(old.promote)]
        assert sorted(t.translate(old.promote) for t in actual) == target
    assert set(rules(())) == set("BHVTIGXLJRKYZW")


def freeze(obj):
    return tuple(map(freeze, obj)) if isinstance(obj, list) else obj


def load(path=HERE / "schedule.json"):
    check_rules()
    doc = json.loads(BASE.read_bytes())
    mass = old.physical(doc)
    sched = json.loads(path.read_bytes())
    tables = freeze(sched["tables"])
    forest = freeze(sched["terminal"])
    depth = sched["depth"]
    assert type(depth) is int and depth > 0
    assert len(tables) == len(doc["rows"])
    words = doc["inner"][0]
    for w in words:
        assert len(w) == len(forest) and w.strip("*")
        assert set(w) <= set("*BHVTIGXLJRKYZW")
    for x, y in combinations(words, 2):
        assert any(a + b in old.full for a, b in zip(x, y))

    @cache
    def width(t, mode="main"):
        if isinstance(t, str):
            assert t in ("a", "b")
            return 1
        assert len(t) in (2, 5)
        if len(t) == 2:
            assert mode == "main"
            return width(t[0]) + width(t[1])
        k = width(t[0], "plain" if mode == "plain" else "spine")
        h = width(t[1], "main" if mode == "main" else "plain")
        for index in t[2:]:
            assert type(index) is int and index >= -1
            if index >= 0:
                assert mode != "plain" and k <= len(tables)
                assert index < len(tables[k - 1])
        return k + h

    for options, ts in zip(tables, doc["trees"], strict=True):
        assert isinstance(options, tuple)
        for option in options:
            assert len(option) == len(ts)
            for t in option:
                width(t)
    widths = list(map(width, forest))
    print("Checked seed, public projections, row pairs, all join rules and trees")
    print(
        "Depth",
        depth,
        "options",
        list(map(len, tables)),
        "terminal widths",
        widths,
    )
    return doc, mass, tables, forest, depth, width


SCALE = 10**50
DEN = 10**14
RATE = (HERE / "rate.txt").read_text().strip()
scaled = Fraction(RATE) * DEN
assert scaled.denominator == 1 and 3 * DEN < scaled < 4 * DEN
NUM = int(scaled)


def weight(data, num, upper=False):
    doc, mass, tables, forest, depth, width = data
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
    def public(i):
        return tuple(
            sum(
                count * power(d)
                for (d, e, o), count in mass[i].items()
                if int(not e) == bit
            )
            for bit in (0, 1)
        )

    @cache
    def parity(k):
        return tuple(((367**k + sign * 277**k) // 2) * power(k) for sign in (1, -1))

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

    def option(rows, ts):
        columns = list(map(tree, ts))
        a = b = 0
        for u, w in rows:
            f = times(v[x] for v, x in zip(columns, w, strict=True))
            p, q = public(u)
            a += mul(f, p)
            b += mul(f, q)
        return a, b

    previous = [[parity(k)] * len(opts) for k, opts in enumerate(tables, 1)]
    for _ in range(depth):
        previous = [
            [option(rows, ts) for ts in opts]
            for rows, opts in zip(doc["rows"], tables, strict=True)
        ]
        tree.cache_clear()
    cols = list(map(tree, forest))
    return sum(
        times(v[x] for v, x in zip(cols, w, strict=True)) for w in doc["inner"][0]
    )


if __name__ == "__main__":
    data = load()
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
