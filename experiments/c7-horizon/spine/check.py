"""Fixed-point proof checks for the public-spine extension of the multi-list code."""
from pathlib import Path
from functools import cache
from fractions import Fraction
from collections import Counter
import sys, json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "multilist"))
import verify as prev
from verify import old, freeze, rules, PAIRS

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
ATOMS = dict(B=1, H=4, V=6, N=5, A=0, D=2)


def align(x):
    a, b, c, d, e = (x // 7**j % 7 for j in range(5))
    return sum(y % 7 * 7**j for j, y in enumerate((4 - a, c + 5, 4 - e, -b, d + 2)))


def setup(path=HERE / "schedule.json"):
    prev.check_rules()
    doc = json.loads(prev.BASE.read_bytes())
    mass = old.physical(doc)
    # Replay the direct alternative with the original rectangular row tests.
    old.physical(
        dict(doc, rows=[SHORT] + doc["rows"][1:], trees=[["a", "a"]] + doc["trees"][1:])
    )
    # The alternate seed has identical sizes and satisfies both leaf relations.
    # On N,A,D it agrees with an isometry of the original seed.
    alt = {a: doc["public"][u] for a, u in ATOMS.items()}
    for a in ATOMS:
        assert len(alt[a]) == len(doc["seed"][a])
    for a in "NAD":
        assert set(alt[a]) == set(map(align, doc["seed"][a]))
    old.physical(dict(seed=alt, public=[], rows=[], trees=[]))
    sched = json.loads(path.read_bytes())
    tables = freeze(sched["tables"])
    forest = freeze(sched["terminal"])
    depth = sched["depth"]
    assert type(depth) is int and depth > 0 and len(tables) == len(doc["rows"])
    words = doc["inner"][0]
    assert len(forest) == 3
    for w in words:
        assert len(w) == 3 and w.strip("*") and set(w) <= set("*BHVTIGXLJRKYZW")
    from itertools import combinations

    for w, v in combinations(words, 2):
        assert any(x + y in old.full for x, y in zip(w, v))

    @cache
    def width(t, mode="main"):
        if isinstance(t, str):
            assert t in ("a", "b")
            return 1
        assert type(t) is tuple and len(t) in (2, 5)
        if len(t) == 2:
            assert mode == "main"
            return width(t[0]) + width(t[1])
        k = width(t[0], "plain" if mode == "plain" else "spine")
        h = width(t[1], "main" if mode == "main" else "plain")
        for index in t[2:]:
            assert type(index) is int and index >= -1
            if index >= 0:
                assert (
                    mode != "plain" and k <= len(tables) and index < len(tables[k - 1])
                )
        return k + h

    kinds = Counter()
    for k, opts in enumerate(tables, 1):
        for key, trees in opts:
            kinds[key] += 1
            if key == "base":
                assert len(trees) == len(doc["trees"][k - 1])
            elif key == "small":
                assert k == 1 and len(trees) == 2
            else:
                assert key in ("0", "1") and len(trees) == 3
                assert width(trees[0], "spine") == k
            for t in trees:
                width(t)
    print("Checked projections, alternate seed, isometry, row pairs, joins and calls")
    print(
        "Depth",
        depth,
        "table counts",
        dict(kinds),
        "terminal widths",
        list(map(width, forest)),
    )
    return doc, mass, tables, forest, depth, width


@cache
def projection(t):
    """Counts by possible parity mask for each ordinary role. Bits 1,2 are even, odd."""
    if type(t) is str:
        data = json.loads(prev.BASE.read_bytes())
        even = set(data["seed"]["N"])
        odd = set(data["seed"]["A"] + data["seed"]["D"])
        atoms = ATOMS.copy()
        if t == "b":
            atoms.update(A=2, D=0, H=6, V=4)

        def mask(w):
            return int(bool(old.hood(w) & even)) + 2 * int(bool(old.hood(w) & odd))

        return {a: Counter(map(mask, data["public"][i])) for a, i in atoms.items()}
    x, y = projection(t[0]), projection(t[1])
    out = {}
    for role, parts in old.std.items():
        v = Counter()
        for a, b in parts:
            for i, n in x[a].items():
                for j, m in y[b].items():
                    assert i and j
                    v[3 if 3 in (i, j) else (1 if i == j else 2)] += n * m
        out[role] = v
    return out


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

    def evaluate(k, key, ts):
        if key == "base":
            return option(doc["rows"][k - 1], ts)
        if key == "small":
            return option(SHORT, ts)
        # B,H,V are ordinary on this spine. Only their odd-only public
        # summands enter Q. All other labels enter P in their entirety.
        t, l, r = ts
        x = tree(t, "spine")
        y, z = tree(l), tree(r)
        if key == "1":
            y, z = z, y
        a = b = 0
        for i, j, h in doc["inner"][0]:
            u = mul(y[j], z[h])
            if i in "BHV":
                c = projection(t)[i]
                a += mul((c[1] + c[3]) * power(k), u)
                b += mul(c[2] * power(k), u)
            else:
                a += mul(x[i], u)
        return a, b

    previous = [[parity(k)] * len(opts) for k, opts in enumerate(tables, 1)]
    for _ in range(depth):
        previous = [
            [evaluate(k, key, ts) for key, ts in opts]
            for k, opts in enumerate(tables, 1)
        ]
        tree.cache_clear()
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
