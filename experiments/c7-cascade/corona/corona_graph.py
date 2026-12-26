"""Surge graph extended with two extra public[0] leaf exchanges and two-sided free-block completions."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
for sub in ("surge", "facet", "prism", "orbit"):
    p = str(ROOT / sub)
    if p not in sys.path:
        sys.path.insert(0, p)

import custom_graph
from custom_graph import old, rules, EXTRA, atom_ids, size, SPECIAL
from two_columns import first
from completion import Graph as SurgeGraph

# Four original Prism exchanges plus two additional (0,0,0,-1)->(1,-1,1,-1) exchanges on public[0].
EXCHANGES_4 = (
    (3660, 6110),
    (13016, 13358),
    (11283, 13677),
    (16388, 16046),
)
EXCHANGES_6 = EXCHANGES_4 + (
    (8601, 6494),
    (1321, 15685),
)


def prepare(doc, compiler, exchanges=EXCHANGES_6):
    atom, union, combine = compiler.atom, compiler.union, compiler.combine
    words = doc["inner"][0]
    nodes = compiler.leaves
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
                assert all(apart(x, y) for x, y in product(ids[i], ids[j]))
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
            return [tuple((terms[i][0], terms[i][1], l[i]) for i in g) for g in groups]
        r = descend(1, re)
        if switch:
            assert len({r[i] for i, u in enumerate(terms) if u[0] in "rs"}) <= 1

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


class Graph(SurgeGraph):
    def __init__(self, doc, short, sign, *, exchanges=EXCHANGES_6):
        self._exchanges = exchanges
        super().__init__(doc, short, sign)
        # Rebind both primary and two-column projection compilers with the chosen exchange table.
        self.project = prepare(doc, self, exchanges)
        wds = doc["inner"][0]
        self.second = prepare(
            dict(doc, inner=[[y + x + z for x, y, z in wds]]), self, exchanges
        )
        self.chosen_neg = {}

    def _completion(self, n, j):
        if j < 0:
            return self.constant(self.initial(n))
        return self.union(self.put("unturned", (n, j, q)) for q in (0, 1))

    @cache
    def finish(self, k, i):
        out = []
        for d, node in self.parts(i).items():
            n = k - d
            assert n >= 0
            if n == 0:
                out.append(node)
                continue
            pos_tail = self._completion(n, self.chosen[n])
            neg_tail = self._completion(n, self.chosen_neg.get(n, -1))
            for sgn, tail in ((1, pos_tail), (-1, neg_tail), (0, self.wild)):
                out.append(self.combine(self.put("select", (node, sgn)), tail))
        return self.union(out)
