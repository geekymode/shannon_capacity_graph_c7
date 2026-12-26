"""Propagate the separation tests of the triples down their first column."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "multilist"))
from verify import old, rules, EXTRA

if not __debug__:
    raise RuntimeError("Enable assertions")
SPECIAL = "*pqrsuv"


def compact_tree(t):
    if type(t) == str:
        return t
    return (compact_tree(t[0]), compact_tree(t[1]), *(i >= 0 for i in t[2:]))


def atom_ids(t, a, need, fixed):
    h, v, i, g = (4, 6, 0, 2) if t == "a" else (6, 4, 2, 0)
    # The optional replacement preserves cardinality. Check every resulting
    # edge on the actual words, including edges between two changed leaves.
    if not fixed:
        if a in "NTLZ" and ("V" if t == "a" else "H") not in need:
            return (3,)
        if a == "J" and t == "a":
            return (7,)
    return {
        "B": (1,),
        "H": (h,),
        "V": (v,),
        "N": (5,),
        "A": (i,),
        "D": (g,),
        "T": (5,),
        "I": (i,),
        "G": (g,),
        "L": (5,),
        "Y": (i,),
        "Z": (5,),
        "R": (g,),
        "K": (g,),
        "X": (5, g),
        "J": (5, i),
        "W": (5, g),
    }[a]


def prepare(doc, counts, signed=False):
    words = doc["inner"][0]
    nodes = doc["public"]

    @cache
    def apart(i, j):
        return all(old.hood(x).isdisjoint(nodes[j]) for x in nodes[i])

    def leaf(ids):
        assert all(apart(i, j) for i, j in combinations(ids, 2))
        if signed:
            return tuple(
                sum(n * sign**d for i in ids for (k, sign), n in counts[i].items())
                for d in (2, 1)
            )
        return tuple(
            sum(n for i in ids for (k, e, o), n in counts[i].items() if (e, o) == mask)
            for mask in [(True, False), (False, True)]
        )

    def combine(u, v):
        a, b = u
        c, d = v
        if signed:
            return a * c, b * d
        return a * c + b * d, a * d + b * c

    def odd(x):
        a, b = x
        if signed:
            assert (a - b) % 2 == 0 and a >= abs(b)
            return (a - b) // 2
        return b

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
            for i, j in edges:
                assert all(apart(x, y) for x, y in product(ids[i], ids[j])), (
                    t,
                    vertices[i],
                    vertices[j],
                    ids[i],
                    ids[j],
                )
            return [leaf(u) for u in ids]
        d = dict(rules(t[2:]), **{a: old.std[a] for a in "NAD"})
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
                index[i] = ids.setdefault(key, len(ids))
            children = [(a, f) for a, f, _ in ids]
            graph = {tuple(sorted((index[i], index[j]))) for i, j in es}
            assert all(i != j for i, j in graph)
            stats = walk(t[side], children, graph)
            return [
                stats[index[i]] if i in index else (0, 0) for i in range(len(terms))
            ]

        l = descend(0, le)
        if prefix:
            # The right child is an unchanged main tree, so its edges above
            # follow directly from the full relation.
            return [
                tuple((terms[i][0], terms[i][1], odd(l[i])) for i in g) for g in groups
            ]
        r = descend(1, re)
        return [tuple(map(sum, zip(*(combine(l[i], r[i]) for i in g)))) for g in groups]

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
        return (
            result
            if prefix
            else [((w[0], "*", odd(x)),) for w, x in zip(words, result)]
        )

    return project
