"""Compile the public expression and check its separation graph."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "orbit"))
import profiles
from profiles import old, rules, EXTRA, atom_ids, size, SPECIAL, align

if not __debug__:
    raise RuntimeError("Enable assertions")


class Graph:
    """A node is a constant histogram, a call, a sum or a disjoint-block product."""

    def __init__(self, doc, short, sign):
        self.nodes = []
        self.ids = {}
        self.initial, self.direct = profiles.build(doc, short, sign)
        self.leaves = list(doc["public"])
        self.doc = doc
        self.sign = sign
        self.project = prepare(doc, self)
        self.wild = self.constant(profiles.ANY)

    def put(self, op, args):
        key = (op, args)
        if key not in self.ids:
            self.ids[key] = len(self.nodes)
            self.nodes.append(key)
        return self.ids[key]

    def constant(self, poly):
        assert all(src is None for src, d, x in poly)
        return self.put(
            "constant", tuple(sorted((d, x, n) for (_, d, x), n in poly.items()))
        )

    @cache
    def atom(self, i):
        data = Counter()
        for w in self.leaves[i]:
            x = w
            v = []
            for _ in range(4):
                v.append(self.sign(x))
                x = align(x)
            assert x == w
            data[None, 1, tuple(v)] += 1
        return self.constant(data)

    def union(self, parts):
        args = tuple(sorted(parts))
        return args[0] if len(args) == 1 else self.put("sum", args)

    def combine(self, x, y):
        return self.put("product", tuple(sorted((x, y))))

    @cache
    def plan(self, k, h, t):
        if h in ("small", "base"):
            return [(w, self.constant(poly)) for w, poly in self.direct(k, h, None)]
        out = []
        for (_, y, z), parts in zip(
            self.doc["inner"][0], self.project(t, h == "p"), strict=True
        ):
            for _, last, node in parts:
                out.append((last + (z + y if h == "1" else y + z), node))
        return out


def prepare(doc, compiler):
    atom, union, combine = compiler.atom, compiler.union, compiler.combine
    words = doc["inner"][0]
    nodes = compiler.leaves
    # Ordered by the incoming word. A replacement is local to one vertex.
    exchanges = ((3660, 6110), (13016, 13358), (11283, 13677), (16388, 16046))
    known = {}

    @cache
    def improve(u, guards):
        data = set().union(*(nodes[i] for i in u))
        result = data.copy()
        for y, x in exchanges:
            if (
                y in result
                and old.hood(x) & result == {y}
                and all(old.hood(x).isdisjoint(nodes[j]) for j in guards)
            ):
                result.remove(y)
                result.add(x)
        if result == data:
            return u
        key = frozenset(result)
        assert len(key) == sum(len(nodes[i]) for i in u)
        if key not in known:
            assert all(old.hood(x) & key == {x} for x in key)
            known[key] = len(nodes)
            nodes.append(key)
        return (known[key],)

    @cache
    def apart(i, j):
        return all(old.hood(x).isdisjoint(nodes[j]) for x in nodes[i])

    def leaf(ids):
        assert all(apart(i, j) for i, j in combinations(ids, 2))
        return union(atom(i) for i in ids)

    def special(t, a):
        if a == "*":
            return compiler.wild
        pos = "pqrsuv".index(a)
        k = size(t[0])
        j = t[2 + pos // 2]
        if isinstance(j, tuple):
            if len(j) == 1:
                return compiler.put("unturned", (k, j[0], pos % 2))
            j = j[0]
        assert j >= 0
        return compiler.put("call", (k, j, pos % 2))

    def walk(t, vertices, edges, prefix=False):
        # Vertices are (role, frozen). Frozen descendants realize exactly
        # the ordinary parity reference, including its public coordinates.
        need = [set() for _ in vertices]
        for i, j in edges:
            need[i].add(vertices[j][0])
            need[j].add(vertices[i][0])
        if isinstance(t, str):
            ids = []
            for (a, fixed), ns in zip(vertices, need):
                u = atom_ids(t, a, ns, fixed)
                assert sum(len(nodes[i]) for i in u) == sum(
                    len(nodes[i]) for i in atom_ids(t, a, ns, True)
                )
                ids.append(u)
            adj = [set() for _ in ids]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            for i, (a, fixed) in enumerate(vertices):
                if not fixed:
                    ids[i] = improve(
                        ids[i], frozenset(v for j in adj[i] for v in ids[j])
                    )
            for i, j in edges:
                assert all(apart(x, y) for x, y in product(ids[i], ids[j])), (
                    t,
                    vertices[i],
                    vertices[j],
                    ids[i],
                    ids[j],
                )
            return [leaf(u) for u in ids]
        d = dict(
            rules(tuple(isinstance(i, tuple) or i >= 0 for i in t[2:])),
            **{a: old.std[a] for a in "NAD"}
        )
        terms = []
        groups = []
        for a, fixed in vertices:
            groups.append(list(range(len(terms), len(terms) + len(d[a]))))
            for u, v in d[a]:
                if fixed:
                    assert u not in SPECIAL
                terms.append((u, v.translate(old.promote), fixed))
        comparisons = [pair for g in groups for pair in combinations(g, 2)]
        for i, j in edges:
            comparisons.extend(product(groups[i], groups[j]))
        le = []
        re = []
        fixed = {i for i, (_, _, f) in enumerate(terms) if f}
        for i, j in comparisons:
            a, b, _ = terms[i]
            x, y, _ = terms[j]
            left = a + x in old.full | old.plain | EXTRA
            right = b + y in old.full
            assert left or right
            if right and (not left or "N" in (a, x)):
                re.append((i, j))
            elif a in SPECIAL or x in SPECIAL:
                assert a + x in EXTRA
                if a == "N":
                    fixed.add(i)
                if x == "N":
                    fixed.add(j)
            else:
                le.append((i, j))

        switch = len(t) == 5 and isinstance(t[3], tuple) and len(t[3]) == 2

        def descend(side, es):
            # Merge equal roles with identical neighbor roles to keep the
            # proof small. Carry all edges into the quotient.
            neighbors = [set() for _ in terms]
            for i, j in es:
                neighbors[i].add(terms[j][side])
                neighbors[j].add(terms[i][side])
            ids = {}
            index = {}
            for i, u in enumerate(terms):
                a = u[side]
                if a in SPECIAL:
                    continue
                key = (a, i in fixed if not side else u[2], frozenset(neighbors[i]))
                # Coupled rI and sI must use the very same separated I list.
                if side and switch and u[0] in "rs":
                    assert a == "I" and not u[2]
                    key = (a, False, None)
                index[i] = ids.setdefault(key, len(ids))
            children = [(a, f) for a, f, _ in ids]
            graph = {tuple(sorted((index[i], index[j]))) for i, j in es}
            assert all(i != j for i, j in graph)
            stats = walk(t[side], children, graph)
            return [
                stats[index[i]] if i in index else special(t, terms[i][0])
                for i in range(len(terms))
            ]

        assert not (prefix and switch)
        l = descend(0, le)
        if prefix:
            # The right child is an unchanged main tree, so its edges above
            # follow directly from the full relation.
            return [tuple((terms[i][0], terms[i][1], l[i]) for i in g) for g in groups]
        r = descend(1, re)
        if switch:
            assert len({r[i] for i, u in enumerate(terms) if u[0] in "rs"}) <= 1
        # Distinct suffixes separate on the right. Equal suffixes
        # select the same call pair, so r and s still separate.
        def expression(i):
            a = terms[i][0]
            if not switch or a not in "rs":
                return combine(l[i], r[i])
            alt = compiler.put("unturned", (size(t[0]), t[3][1], int(a == "s")))
            return union(
                [
                    combine(left, compiler.put("filter", (r[i], flag)))
                    for flag, left in enumerate((l[i], alt))
                ]
            )

        return [union(expression(i) for i in g) for g in groups]

    @cache
    def project(t, prefix):
        edges = {
            (i, j)
            for i, w in enumerate(words)
            for j, v in enumerate(words[:i])
            if not any(a + b in old.full for a, b in zip(w[1:], v[1:]))
        }
        assert all(words[i][0] + words[j][0] in old.full for i, j in edges)
        result = walk(t, [(w[0], False) for w in words], edges, prefix)
        return result if prefix else [((w[0], "*", x),) for w, x in zip(words, result)]

    return project
