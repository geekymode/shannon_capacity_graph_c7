"""Integer bounds for a C7 schedule with finite prefixes and public completions."""
from pathlib import Path
from functools import cache
from fractions import Fraction
from collections import Counter
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parent))
from completion import Graph
from reduced import decode, escapes, reduce_doc, EXITS
from custom_graph import align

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


def setup(path=HERE / "schedule.json"):
    prev.check_rules()
    doc = json.loads(prev.BASE.read_bytes())
    old.physical(doc)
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
    doc = reduce_doc(doc)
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

    def ordinary(t, key):
        # Only the public root may have new call descriptors.
        if isinstance(t, str) or len(t) != 5:
            return t
        out = list(t)
        for pos, j in enumerate(t[2:], 2):
            if type(j) is tuple:
                if key == "p":
                    assert pos in (2, 3) and len(j) == 1
                else:
                    assert pos == 3 and len(j) == 2
                k = width(t[0], "spine")
                assert k <= len(tables)
                assert all(type(u) is int and 0 <= u < len(tables[k - 1]) for u in j)
                out[pos] = j[0]
        return tuple(out)

    even = set(doc["seed"]["N"])
    odd = set(doc["seed"]["A"] + doc["seed"]["D"])

    def sign(x):
        a, b = bool(old.hood(x) & even), bool(old.hood(x) & odd)
        assert a or b
        return int(a) - int(b)

    compiler = Graph(doc, SHORT, sign)
    assert len(sched["fill"]) == len(tables)
    compiler.chosen = dict(enumerate(sched["fill"], 1))
    for k, j in compiler.chosen.items():
        assert type(j) == int and -1 <= j < len(tables[k - 1])
    kinds = Counter()
    for k, opts in enumerate(tables, 1):
        for tag, trees in opts:
            key, index = decode(tag)
            if index is not None:
                assert key != "p" and (
                    index == 0 if k == 1 else 0 <= index < len(tables[k - 2])
                )
            kinds[key] += 1
            if key == "base":
                assert len(trees) == len(doc["trees"][k - 1])
            elif key == "small":
                assert k == 1 and len(trees) == 2
            else:
                assert key in ("0", "1", "p", "d") and len(trees) == 3
                t = trees[0]
                root = ordinary(t, key)
                if key == "p":
                    assert (
                        type(t) == tuple and len(t) == 5 and width(t[0], "spine") == k
                    )
                else:
                    assert width(root) + int(key == "d") == k
                    if key == "d":
                        assert trees[1] == "a"
                width(root)
                compiler.filled(k, tag, t)
                trees = trees[1:]
            for t in trees:
                width(t)
    for words_added in compiler.leaves[len(doc["public"]) :]:
        for x in words_added:
            assert old.hood(x).isdisjoint(EXITS)
    print("Checked projections, alternate seed, isometry, row pairs, joins and calls")
    print(
        "Depth",
        depth,
        "table counts",
        dict(kinds),
        "terminal widths",
        list(map(width, forest)),
    )
    return doc, tables, forest, depth, width, compiler


SCALE = 10**50
DEN = 10**14
RATE = (HERE / "rate.txt").read_text().strip()
scaled = Fraction(RATE) * DEN
assert scaled.denominator == 1 and 3 * DEN < scaled < 4 * DEN
NUM = int(scaled)


def weight(data, num, upper=False, *, use_escapes=True):
    doc, tables, forest, depth, width, compiler = data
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

    unit = div(SCALE * DEN**5, num**5)
    z = unit
    for _ in range(12):
        z = unit + mul(len(EXITS) * unit, z)

    @cache
    def power(n):
        return times([z] * n)

    # At most 20 escape symbols before the final nonescape block.
    special = escapes(doc["seed"]) if use_escapes else set()
    coded = z
    for _ in range(20):
        coded = z + mul(len(special) * z, coded)

    @cache
    def tree(t, mode="main", encode=True):
        if isinstance(t, str):
            v = {a: len(s) * z for a, s in doc["seed"].items()}
            if encode:
                assert mode == "main"
                v = {
                    a: len(set(words) - special) * coded
                    for a, words in doc["seed"].items()
                }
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
                left, right = tree(t[0], "main", encode), tree(t[1], "main", encode)
            else:
                side = "plain" if mode == "plain" else "spine"
                left = tree(t[0], side, False).copy()
                right = tree(t[1], "main" if mode == "main" else "plain", encode)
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

    def const(terms):
        out = Counter()
        for d, x, n in terms:
            out[x] += n * power(d)
        return out

    plans = {
        (k, j): compiler.filled(
            k, h, None if decode(h)[0] in ("base", "small") else ts[0]
        )
        for k, row in enumerate(tables, 1)
        for j, (h, ts) in enumerate(row)
    }
    constants = {
        i: const(args)
        for i, (op, args) in enumerate(compiler.nodes)
        if op == "constant"
    }

    def product_dist(left, right):
        # First accumulate exact integer products, then round once per class.
        counts = {}
        for u, a in left.items():
            lookup = products[u]
            for v, b in right.items():
                w = lookup[v]
                counts[w] = counts.get(w, 0) + a * b
        return {w: div(v, SCALE) for w, v in counts.items()}

    from itertools import product

    signs = list(product((-1, 0, 1), repeat=4))
    products = {
        x: {y: tuple(a * b for a, b in zip(x, y)) for y in signs} for x in signs
    }

    @cache
    def node(i):
        op, args = compiler.nodes[i]
        if op == "constant":
            return constants[i]
        if op == "select":
            child, sign = args
            return {x: n for x, n in node(child).items() if x[0] == sign}
        if op == "filter":
            i, flag = args
            return {x: n for x, n in node(i).items() if (x[0] == 1) == flag}
        if op == "unturned":
            k, j, q = args
            return {x: n for x, n in hist[k - 1][j].items() if (x[3] == -1) == q}
        if op == "call":
            k, j, q = args
            return {
                x[1:] + x[:1]: n for x, n in hist[k - 1][j].items() if (x[0] == -1) == q
            }
        if op == "product":
            return product_dist(node(args[0]), node(args[1]))
        assert op == "sum"
        out = Counter()
        for j in args:
            out.update(node(j))
        return out

    def evaluate(k, j, h, ts):
        if decode(h)[0] in ("small", "base"):
            cols = list(map(tree, ts))
        else:
            cols = [
                tree(ts[0][1]) if h == "p" else {"*": SCALE},
                tree(ts[1]),
                tree(ts[2]),
            ]
        result = Counter()
        for w, i in plans[k, j]:
            v = times(c[a] for c, a in zip(cols, w, strict=True))
            for x, n in node(i).items():
                result[x] += mul(v, n)
        return result

    hist = [
        [{x: n * power(d) for (_, d, x), n in compiler.initial(k).items()}] * len(row)
        for k, row in enumerate(tables, 1)
    ]
    for _ in range(depth):
        previous = [list(map(split, row)) for row in hist]
        hist = [
            [evaluate(k, j, *opt) for j, opt in enumerate(row)]
            for k, row in enumerate(tables, 1)
        ]
        tree.cache_clear()
        node.cache_clear()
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
