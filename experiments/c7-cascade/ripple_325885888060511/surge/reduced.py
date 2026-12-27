"""Restrict the last public block, then add disjoint continuations."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "facet"))
from two_columns import Graph as Two, old


from custom_graph import align

EXITS = frozenset((700, 11554))


def reduce_doc(doc):
    seed = doc["seed"]
    public = doc["public"]
    atoms = set().union(*(x for x in public if type(x[0]) == int))
    alphabet = atoms.union(*seed.values())
    assert set(map(align, EXITS)) == EXITS
    assert EXITS <= atoms
    for x in EXITS:
        assert old.hood(x) & alphabet == {x}
        assert {a for a, w in seed.items() if x in w} == {"B", "N"}
    leaves = [sorted(set(u) - EXITS) if type(u[0]) == int else u for u in public]
    assert all(leaves)
    return dict(
        doc, seed={a: sorted(set(u) - EXITS) for a, u in seed.items()}, public=leaves
    )


def escapes(seed):
    union = set().union(*seed.values())
    special = {x for x in union if old.hood(x) & union == {x}}
    assert len(special) == 30
    for a, words in seed.items():
        assert len(special.intersection(words)) == (30 if a in "BN" else 0)
    return special


def decode(h):
    kind, sep, index = h.partition(".")
    return kind, int(index) if sep else None


class Graph(Two):
    def __init__(self, doc, short, sign):
        super().__init__(doc, short, sign)
        self.short = short
        alphabet = set().union(*(set(n) for n in doc["public"] if type(n[0]) == int))
        self.iso = frozenset(x for x in alphabet if old.hood(x) & alphabet == {x})
        assert len(self.iso) == 30
        self.idiso = len(self.leaves)
        self.leaves.append(self.iso)
        self.reduced = {}

    @cache
    def atom(self, i):
        u = super().atom(i)
        data = set(self.leaves[i])
        assert all(old.hood(x) & self.iso <= {x} for x in data)
        j = len(self.leaves)
        self.leaves.append(data - self.iso)
        trimmed = super().atom(j)
        assert self.reduced.setdefault(u, trimmed) == trimmed
        return u

    def combine(self, x, y):
        return self.put("product", (x, y))

    @cache
    def trim(self, i):
        op, args = self.nodes[i]
        if op == "constant":
            return self.reduced[i]
        if op == "sum":
            return self.union(self.trim(x) for x in args)
        if op == "filter":
            return self.put(op, (self.trim(args[0]), args[1]))
        assert op == "product"
        return self.combine(args[0], self.trim(args[1]))

    @cache
    def raw(self, i):
        if i < 0:
            return self.wild
        data = self.doc["public"][i]
        if type(data[0]) == int:
            return self.atom(i)
        return self.union(self.combine(self.raw(a), self.raw(b)) for a, b in data)

    @cache
    def plan(self, k, h, t):
        kind, j = decode(h)
        if h in ("base", "small"):
            rows = self.short if h == "small" else self.doc["rows"][k - 1]
            return [(w, self.raw(i)) for i, w in rows]
        if j is None:
            return super().plan(k, kind, t)
        assert kind in ("base", "small", "0", "1", "d")
        if kind in ("base", "small"):
            rows = self.short if kind == "small" else self.doc["rows"][k - 1]
            original = [(w, self.raw(i)) for i, w in rows]
        else:
            original = super().plan(k, kind, t)
        out = [(w, self.trim(i)) for w, i in original]
        node = self.atom(self.idiso)
        if k > 1:
            whole = self.union(self.put("unturned", (k - 1, j, bit)) for bit in (0, 1))
            node = self.combine(whole, node)
        out.append(("*" * len(out[0][0]), node))
        return out
