"""Compass recurrences, with per-option choices for free public blocks."""
from functools import cache
from collections import Counter
from decimal import Decimal as D
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "surge"))
from check_surge import SCALE, DEN, PAIRS, rules, old
from decimal_surge import cells, SHORT
from reduced import decode, escapes, Graph, reduce_doc, EXITS


def weight(data, routes, num, upper=False, *, use_escapes=True, overrides=None):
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

    def plan(k, j, h, ts):
        tree = None if decode(h)[0] in ("base", "small") else ts[0]
        if not overrides or not overrides[k - 1][j]:
            return compiler.filled(k, h, tree)
        result = []
        for word, i in compiler.alternate(overrides[k - 1][j].get("branch", 0)).plan(
            k, h, tree
        ):
            terms = []
            for d, child in compiler.parts(i).items():
                assert 0 <= d <= k
                terms.append(
                    compiler.put("complete", (k, j, k - d, child)) if k > d else child
                )
            result.append((word, compiler.union(terms)))
        return result

    plans = {
        (k, j): plan(k, j, h, ts)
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
        if op == "complete":
            k, j, n, child = args
            rules = overrides[k - 1][j].get(str(n), {})
            groups = {}
            for x, v in node(child).items():
                default = compiler.chosen[n] if x[0] > 0 else -1 if x[0] < 0 else -2
                ix, q = rules.get(str(signs.index(x)), (default, 0))
                groups.setdefault((ix, q), {})[x] = v
            result = Counter()
            for (ix, q), prefix in groups.items():
                if ix == -2:
                    result[(0,) * 4] += sum(prefix.values())
                    continue
                tail = seeds[n - 1] if ix == -1 else hist[n - 1][ix]
                if q:
                    tail = {x[q:] + x[:q]: v for x, v in tail.items()}
                result.update(product_dist(prefix, tail))
            return result
        if op == "select":
            child, sign = args
            return {x: n for x, n in node(child).items() if x[0] == sign}
        if op == "filter":
            i, flag = args
            return {
                x: n
                for x, n in node(i).items()
                if ((x[0] == 1) if flag < 2 else (x[0] != 0)) == bool(flag % 2)
            }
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

    @cache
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
    seeds = [
        {x: n * power(d) for (_, d, x), n in compiler.initial(k).items()}
        for k in range(1, len(tables) + 1)
    ]
    assert len(routes) == depth
    for stage in routes:
        previous = [list(map(split, row)) for row in hist]
        hist = [
            [evaluate(k, j, *tables[k - 1][j]) for j in ids]
            for k, ids in enumerate(stage, 1)
        ]
        evaluate.cache_clear()
        tree.cache_clear()
        node.cache_clear()
    previous = [list(map(split, row)) for row in hist]
    cols = list(map(tree, forest))
    return sum(
        times(v[x] for v, x in zip(cols, w, strict=True)) for w in doc["inner"][0]
    )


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

    @cache
    def update(k, option, key, ts):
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
        for w, i in compiler.alternate(
            schedule["continuations"][k - 1][option].get("branch", 0)
        ).plan(k, key, t):
            price = product(cols, w)
            for (d, x), v in node(i).items():
                n = k - d
                assert n >= 0
                if not n:
                    out[x] += price * v
                else:
                    index = sum((digit + 1) * 3 ** (3 - i) for i, digit in enumerate(x))
                    policy = schedule["continuations"][k - 1][option].get(str(n), {})
                    if str(index) in policy:
                        j, q = policy[str(index)]
                    else:
                        q = 0
                        if x[0] == 1:
                            j = schedule["fill"][n - 1]
                        elif x[0] == -1:
                            j = -1
                        else:
                            j = -2
                    if j == -2:
                        out[(0,) * 4] += price * v
                    else:
                        tail = seeds[n] if j == -1 else current[n][j]
                        for y, weight in tail.items():
                            rotated = (
                                tuple(y[(a + q) % 4] for a in range(4)) if q else y
                            )
                            out[lookup[x][rotated]] += price * v * weight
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
        for j, (key, ts) in enumerate(row):
            compiler.alternate(
                schedule["continuations"][k - 1][j].get("branch", 0)
            ).plan(k, key, None if decode(key)[0] in ("base", "small") else ts[0])
    # Only public expressions reached by the selected entries contribute.
    @cache
    def node(i):
        op, args = compiler.nodes[i]
        if op == "constant":
            values = constant(i)
        elif op == "filter":
            source, flag = args
            values = {
                u: m
                for u, m in node(source).items()
                if (u[1][0] > 0 if flag in (0, 1) else abs(u[1][0]) == 1)
                == (flag in (1, 3))
            }
        elif op == "unturned":
            k, j, q = args
            values = {(k, u): m for u, m in current[k][j].items() if (u[-1] < 0) == q}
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
                for u, m in node(j).items():
                    values[u] += m
        else:
            assert op == "product"
            values = defaultdict(D)
            left, right = args
            for (d, u), m in node(left).items():
                row = lookup[u]
                for (e, v), n in node(right).items():
                    values[d + e, row[v]] += m * n
        return values

    for stage in schedule["routes"]:
        node.cache_clear()
        update.cache_clear()
        prev = {k: list(map(split, lst)) for k, lst in current.items()}
        current = {
            k: [update(k, j, *opts[j]) for j in stage[k - 1]]
            for k, opts in tables.items()
        }

        evaluate.cache_clear()
    prev = {k: list(map(split, lst)) for k, lst in current.items()}
    cols = list(map(column, freeze(schedule["terminal"])))
    return sum(product(cols, w) for w in base["inner"][0])
