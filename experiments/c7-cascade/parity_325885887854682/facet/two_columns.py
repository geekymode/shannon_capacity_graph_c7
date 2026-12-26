"""Compile two public columns on disjoint blocks."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "prism"))
from custom_graph import old, size
import custom_graph

# Two ordinary public columns in a triple, leftmost realized by one block.
first = (1, 1, 4, 4, 4, 4, 6, 6, 6, 5, 5, 0, 0, 2, 5, 7, 2, 2)


class Graph(custom_graph.Graph):
    def __init__(self, doc, short, sign):
        super().__init__(doc, short, sign)
        nodes = doc["public"]
        wds = doc["inner"][0]
        assert len(first) == len(wds)
        # The middle projection may rely on any original first-column edge.
        for i, w in enumerate(wds):
            for j, v in enumerate(wds[:i]):
                if w[0] + v[0] in old.full:
                    assert all(
                        old.hood(x).isdisjoint(nodes[first[j]]) for x in nodes[first[i]]
                    )
        self.second = custom_graph.prepare(
            dict(doc, inner=[[y + x + z for x, y, z in wds]]), self
        )

    @cache
    def plan(self, k, h, t):
        if h != "d":
            return super().plan(k, h, t)
        assert k == 1 + size(t)
        # The two public factors consume no separate private label weights.
        return [
            ("**" + w[2], self.combine(self.atom(a), node))
            for a, w, ((_, _, node),) in zip(
                first, self.doc["inner"][0], self.second(t, False), strict=True
            )
        ]
