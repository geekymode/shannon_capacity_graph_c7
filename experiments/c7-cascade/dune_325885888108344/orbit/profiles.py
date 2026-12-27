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


from collections import Counter

ONE = (1,) * 4
ANY = Counter({(None, 0, (0,) * 4): 1})


@cache
def size(t):
    return 1 if type(t) == str else size(t[0]) + size(t[1])


@cache
def multiply(x, y):
    return tuple(a * b for a, b in zip(x, y))


def union(parts):
    out = Counter()
    for part in parts:
        out.update(part)
    return out


def combine(l, r):
    out = Counter()
    for (src, d, x), m in l.items():
        for (unused, e, y), n in r.items():
            assert unused is None
            out[src, d + e, multiply(x, y)] += m * n
    return out


def align(x):
    a, b, c, d, e = (x // 7**j % 7 for j in range(5))
    return sum(y % 7 * 7**j for j, y in enumerate((4 - a, c + 5, 4 - e, -b, d + 2)))


def build(doc, short, sign):
    @cache
    def profile(x):
        y = x
        out = []
        for _ in range(4):
            out.append(sign(y))
            y = align(y)
        assert y == x
        return tuple(out)

    @cache
    def atom(i):
        if i < 0:
            return ANY
        node = doc["public"][i]
        if type(node[0]) == int:
            return Counter((None, 1, profile(x)) for x in node)
        return union(combine(atom(a), atom(b)) for a, b in node)

    seed = Counter((None, 1, profile(w)) for a in "NAD" for w in doc["seed"][a])

    @cache
    def initial(k):
        return seed if k == 1 else combine(initial(k - 1), seed)

    project = prepare(doc, atom)

    @cache
    def plan(k, h, t):
        if h in ("small", "base"):
            return [
                (w, atom(i)) for i, w in (short if h == "small" else doc["rows"][k - 1])
            ]
        out = []
        for (_, y, z), parts in zip(doc["inner"][0], project(t, h == "p"), strict=True):
            for _, last, polynomial in parts:
                out.append((last + (z + y if h == "1" else y + z), polynomial))
        return out

    return initial, plan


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


def prepare(doc, atom):
    words = doc["inner"][0]
    nodes = doc["public"]

    @cache
    def apart(i, j):
        return all(old.hood(x).isdisjoint(nodes[j]) for x in nodes[i])

    def leaf(ids):
        assert all(apart(i, j) for i, j in combinations(ids, 2))
        return union(atom(i) for i in ids)

    def special(t, a):
        if a == "*":
            return ANY
        pos = "pqrsuv".index(a)
        k = size(t[0])
        j = t[2 + pos // 2]
        assert j >= 0
        return Counter({((k, j, pos % 2), 0, ONE): 1})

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
        d = dict(rules(tuple(i >= 0 for i in t[2:])), **{a: old.std[a] for a in "NAD"})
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
                stats[index[i]] if i in index else special(t, terms[i][0])
                for i in range(len(terms))
            ]

        l = descend(0, le)
        if prefix:
            # The right child is an unchanged main tree, so its edges above
            # follow directly from the full relation.
            return [tuple((terms[i][0], terms[i][1], l[i]) for i in g) for g in groups]
        r = descend(1, re)
        return [union(combine(l[i], r[i]) for i in g) for g in groups]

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
