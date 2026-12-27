"""Separate a fixed one-block table against paired calls, free rows and the even reference."""
from collections import defaultdict
from copy import copy
from itertools import combinations
from custom_graph import old, align, SPECIAL, EXTRA
from reduced import EXITS


def separate(w, u):
    assert len(w) == len(u) == 3
    return any(a + b in old.full for a, b in zip(w, u))


VARIANTS = {
    176: (57, 0, 0, 1),
    177: (57, 0, 1, 0),
    178: (57, 0, 1, 1),
    179: (57, 1, 0, 0),
    180: (57, 1, 0, 1),
    181: (57, 1, 1, 0),
    182: (57, 1, 1, 1),
    183: (57, 2, 0, 0),
    184: (57, 2, 0, 1),
    185: (57, 2, 1, 0),
    186: (57, 2, 1, 1),
    187: (58, 0, 0, 1),
    188: (58, 0, 1, 0),
    189: (58, 0, 1, 1),
    190: (58, 1, 0, 0),
    191: (58, 1, 0, 1),
    192: (58, 1, 1, 0),
    193: (58, 1, 1, 1),
    194: (58, 2, 0, 0),
    195: (58, 2, 0, 1),
    196: (58, 2, 1, 0),
    197: (58, 2, 1, 1),
    198: (59, 0, 0, 1),
    199: (59, 0, 1, 0),
    200: (59, 0, 1, 1),
    201: (60, 0, 0, 1),
    202: (60, 0, 1, 0),
    203: (60, 0, 1, 1),
}


def exchange(rows, special, move):
    _, turn, free, shift = move
    if turn == 1:
        rows["TVJ"].update(rows.pop("TVI"))
        assert rows.pop("TVT") == rows["VTK"]
        rows["THR"] = rows.pop("THG")
    if turn == 2:
        rows["THR"] = rows.pop("THK")
        rows["VRZ"] = rows.pop("VKZ")
    if free:
        special.remove(("*", "GLH"))
        rows["GLH"] = set(rows["BIH"])
        rows["GJH"] = rows.pop("GIH")
        assert rows["GJH"] == rows["TXR"]
    if shift:
        rows["VRR"] = rows.pop("VGK")
        rows["VLR"] = rows.pop("VTK")


def reassign(rows, special, code):
    mode = (code - 204) // 4
    if mode < 4:
        for pair in [("r", "IVB"), ("s", "IHK"), ("s", "IVJ")]:
            special.remove(pair)
        rows["IVB"] = set(rows["VKZ"])
        rows.pop("VGK")
        if mode % 2 == 0:
            rows["IHX"] = set(rows["VIH"])
            rows["IVI"] = set(rows["VIH"])
            rows["IVJ"] = set(rows["TXH"])
            rows["IHK"] = set(rows["TXH"])
            rows["VGR"] = set(rows["VTK"])
        else:
            assert rows["TXH"].isdisjoint(rows["VIH"])
            rows["IHR"] = rows["TXH"] | rows["VIH"]
            rows["IVJ"] = rows["TXH"] | rows["VIH"]
            rows["VGK"] = set(rows["VTK"])
    if mode in (2, 3, 4):
        special.remove(("*", "GLH"))
        rows["GLH"] = set(rows["BIH"])
        rows["GJH"] = rows.pop("GIH")
    if mode == 4:
        special.remove(("*", "IXV"))
        rows["IXV"] = set(rows["BIH"])
        rows["IJH"] = rows.pop("IIH")
        rows["IRV"] = set(rows["TXR"])
    if mode == 5:
        rows["GIH"], rows["HIH"], rows["IIH"], rows["VIH"] = (
            set(rows["TVV"]),
            set(rows["VIH"]),
            set(rows["TXR"]),
            set(rows["TXH"]),
        )
    if mode == 6:
        special.remove(("*", "IXV"))
        rows["IKV"] = set(rows["BIH"])
        rows["IRV"] = set(rows["TXR"])
        assert rows["BIH"].isdisjoint(rows["TXR"])
        rows["ILV"] = rows["BIH"] | rows["TXR"]


JOINT = {
    232: (208, 1, 1, 0),
    233: (208, 1, 1, 2),
    234: (208, 1, 1, 3),
    235: (208, 1, 2, 0),
    236: (208, 1, 2, 2),
    237: (208, 1, 2, 3),
    238: (209, 1, 1, 0),
    239: (209, 1, 1, 2),
    240: (209, 1, 2, 0),
    241: (209, 1, 2, 2),
    242: (210, 1, 1, 0),
}


def joined(rows, special, params):
    _, swap, merge, free = params
    if swap:
        rows.pop("HVV")
        rows["VVV"] = set(rows["VKZ"])
    if merge:
        a = rows.pop("VGK")
        b = rows.pop("VTK")
        assert a == b
        if merge == 1:
            assert rows["VXR"].isdisjoint(a)
            rows["VXR"].update(a)
        else:
            rows["VRR"] = a
            rows["VLR"] = b
    if free:
        special.remove(("*", "IXV"))
        rows["IXV"] = set(rows["BIH"])
        if free in (1, 2):
            special.remove(("*", "GLH"))
            rows["GLH"] = set(rows["BIH"])
            rows["GLV"] = set(rows["TXR"])
            if free == 1:
                assert rows["IXV"].isdisjoint(rows["TXR"])
                rows["IXV"].update(rows["TXR"])
            else:
                rows["IRV"] = set(rows["TXR"])
                rows["ILV"] = set(rows["TXR"])
        else:
            rows.pop("IIH")
            rows["IJH"] = set(rows["TVV"])
            rows["IRV"] = set(rows["TXR"])


def table(C):
    from projection import prepare

    # Produce the constant incidences with a dummy prefix. Only the call
    # labels survive, without any dependence on the dummy slot numbers.
    move = VARIANTS.get(C.prefix_swap)
    joint = JOINT.get(C.prefix_swap)
    base = joint[0] if joint else C.prefix_swap
    code = move[0] if move else base
    if code >= 204:
        assert 204 <= code <= 231
        code = 57 + (code - 204) % 4
    branch = {57: 55, 58: 56, 59: 52, 60: 54}.get(code, code)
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
    if C.prefix_swap >= 204:
        reassign(rows, special, base)
    if joint:
        joined(rows, special, joint)
    if move:
        exchange(rows, special, move)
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
