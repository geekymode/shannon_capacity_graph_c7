"""Separate a fixed one-block table against paired calls, free rows and the even reference."""
from collections import defaultdict
from copy import copy
from itertools import combinations
from custom_graph import old, align, SPECIAL, EXTRA
from reduced import EXITS


def separate(w, u):
    assert len(w) == len(u) == 3
    return any(a + b in old.full for a, b in zip(w, u))


def table(C):
    from projection import prepare

    # Produce the constant incidences with a dummy prefix. Only the call
    # labels survive, without any dependence on the dummy slot numbers.
    branch = {57: 55, 58: 56, 59: 52, 60: 54}.get(C.prefix_swap, C.prefix_swap)
    local = copy(C)
    if branch >= 52:
        words = ["GBITVTHX"[i] + w for i, w in C.short]
        assert len(words) == 14 and all(
            separate(w, u) for w, u in combinations(words, 2)
        )
        local.doc = dict(C.doc, inner=[words])
    local.atom = lambda i: frozenset(local.leaves[i])
    local.union = lambda it: frozenset().union(*it)
    local.put = lambda op, x: (op, x)
    local.wild = ("wild", ())
    data = prepare(local.doc, local)(("b", "a", 0, 0, -1), True)
    assigned = defaultdict(set)
    special = []
    for (_, y, z), parts in zip(local.doc["inner"][0], data, strict=True):
        for label, start, node in parts:
            if label in SPECIAL:
                special.append((label, start + y + z))
            else:
                for v in node:
                    assert start + y + z not in assigned[v]
                    assigned[v].add(start + y + z)

    def change(vertices, removed, inserted):
        for v in vertices:
            for w in removed:
                assigned[v].remove(w)
            assert assigned[v].isdisjoint(inserted)
            assigned[v].update(inserted)

    if branch <= 51:
        change([15910, 12277], [], ["THT", "TLH"])
        change([15953, 14328], ["THJ", "TVK", "TLV"], ["THI", "TVG"])
        if branch == 50:
            change([15910, 12277], ["VBY", "VJZ"], ["VBI", "VIL", "VLT"])
            change([15953, 14328], ["HKZ", "HLK"], ["HLG", "HKL"])
        if branch == 51:
            change([15910, 12277], ["VBY", "VJZ"], ["VBI", "VTL", "VIL"])
            change([15953, 14328], ["HKZ"], ["HGL"])
    if branch in (52, 54, 55, 56):
        change([15910, 12277], [], ["VTK", "VLZ", "TXV"])
        change([15953, 14328], ["HJZ", "VXR", "TXV"], ["HIZ", "VGK"])
    if branch in (53, 54, 56):
        change([13158, 14733], [], ["TLZ"])
        change([12864, 2385], ["TJZ"], ["TIZ"])
    if branch in (55, 56):
        change([15910, 12277], ["TVJ"], ["TVT", "TVI"])
        change([15953, 14328], ["THK"], ["THG"])
    if C.prefix_swap >= 57:
        special.remove(("p", "GXH"))
        special.remove(("q", "GXV"))
        special.extend([("*", "GLH"), ("p", "GKH"), ("q", "GKV")])
    rows = defaultdict(set)
    assert len(assigned) == 710
    for v, ws in assigned.items():
        for w in ws:
            rows[w].add(v)
    assert all(label in "*pqrs" for label, w in special)
    assert all(
        len(w) == 3 and set(w) <= set("*BHVTIGXLJRKYZW")
        for w in list(rows) + [u for _, u in special]
    )
    for (a, w), (b, u) in combinations(special, 2):
        assert separate(w, u) or a + b in EXTRA
    seed = set(map(align, C.doc["seed"]["N"]))
    for w, vs in rows.items():
        assert all(
            old.hood(x) & vs == {x} and old.hood(x).isdisjoint(EXITS) for x in vs
        )
        assert all(
            separate(w, u) or (label in "qs" and vs <= seed) for label, u in special
        )
    for w, u in combinations(rows, 2):
        if not separate(w, u):
            assert all(old.hood(v).isdisjoint(rows[u]) for v in rows[w])
    result = []
    for w, vs in sorted(rows.items()):
        i = len(C.leaves)
        C.leaves.append(frozenset(vs))
        result.append((w, i))
    return tuple(result), tuple(special)


def plan(C, t):
    assert len(t) == 5 and t[0] == "b" and t[4] == -1
    rows, special = C.prefix_table()
    result = [(w, C.atom(i)) for w, i in rows]
    for a, w in special:
        if a == "*":
            node = C.wild
        else:
            i = "pqrs".index(a)
            call = t[2 + i // 2]
            if isinstance(call, tuple):
                assert len(call) == 1 and call[0] >= 0
                node = C.put("unturned", (1, call[0], i % 2))
            else:
                assert type(call) == int and call >= 0
                node = C.put("call", (1, call, i % 2))
        result.append((w, node))
    return result
