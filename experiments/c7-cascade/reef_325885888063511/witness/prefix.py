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


PATTERNS = (
    ("IVB THG TVI TVJ TVT VKZ", "TVJ:IVB VXR:TVJ TVJ:VKZ VLZ:IVB THG:THK VLZ:VRZ"),
    ("HIR HIZ VKZ VLZ VXR", "VXR:VRW TVJ:VLK TVJ:HIK VLZ:VLK THG:HIK VLZ:VZZ THG:HYZ"),
    (
        "IVB THG TKZ TVI TVT VKZ",
        "TVJ:IVB TVJ:VRZ TXR:TRZ VLZ:IVB VLZ:TVJ THG:THR VLZ:VRZ",
    ),
)
SIX = (
    (232, 0),
    (232, 1),
    (232, 2),
    (233, 0),
    (233, 1),
    (233, 2),
    (234, 0),
    (234, 1),
    (234, 2),
    (235, 0),
    (235, 2),
    (236, 0),
    (236, 2),
    (237, 0),
    (237, 2),
    (238, 0),
    (238, 1),
    (238, 2),
    (239, 0),
    (239, 1),
    (239, 2),
    (240, 0),
    (240, 2),
    (241, 0),
    (241, 2),
    (204, 0),
    (204, 2),
    (205, 0),
    (205, 2),
    (208, 0),
    (208, 2),
    (209, 0),
    (209, 2),
    (212, 0),
    (212, 2),
    (213, 0),
    (213, 2),
    (216, 0),
    (216, 2),
    (217, 0),
    (217, 2),
)


def regroup(rows, pattern):
    drop, copies = PATTERNS[pattern]
    original = dict(rows)
    for w in drop.split():
        del rows[w]
    for item in copies.split():
        source, destination = item.split(":")
        copy = original[source]
        receiving = rows.get(destination, set())
        assert receiving.isdisjoint(copy)
        rows[destination] = receiving | copy


TRADES = (
    ("IIH ILV IRV IVJ", "TXH:IVJ VIH:IVJ TVV:IJH TXR:IKV"),
    ("GIH GHK GLH GKH GKV", "GKH:GRH IXV:GLH GKV:GHR GKV:GRV TXR:GJH"),
    (
        "GIH GLV IIH ILV TBY TXV",
        "VVV:TXV TJZ:TBY VIH:TXV TIZ:TBY TXR:GJH TJZ:IJH TLZ:ILV TIZ:IIH",
    ),
    (
        "HBY HIR HIZ IVB VLZ VXR",
        "VXR:VXK VKZ:IVB VKZ:HBY THK:HIK VRZ:IVB HIZ:HBY VRZ:VZZ HIZ:HYZ",
    ),
    ("HBY IRV IXV VRW", "VVV:VKW TVJ:HBY GLH:IRV IXV:ILV THG:HBY"),
    ("GIH GLV TIR TXR TXV", "VVV:TXV TXR:TXK VIH:TXV TVV:TIK TXR:GJH"),
    (
        "TBY TIZ TKZ TLZ TXV",
        "VVV:TXV TJZ:TBY TXR:TRZ VIH:TKV VIH:TLV TIZ:TBY TLZ:TZZ TIZ:TYZ",
    ),
    (
        "HBY HIK HYZ IVB VVV VZZ",
        "TVJ:IVB TVJ:HBY HIK:HIR TVJ:HVV VZZ:IVB THG:HBY VZZ:VLZ THG:HIZ VZZ:VVV",
    ),
)

CORAL = (
    (310, 3),
    (311, 7),
    (313, 0),
    (313, 3),
    (313, 5),
    (314, 0),
    (314, 4),
    (314, 5),
    (314, 7),
    (315, 0),
    (315, 5),
    (316, 1),
    (316, 3),
    (317, 1),
    (317, 4),
    (317, 7),
    (318, 1),
    (319, 3),
    (321, 0),
    (321, 3),
    (321, 5),
    (322, 0),
    (322, 5),
    (323, 1),
    (323, 3),
    (324, 1),
    (325, 3),
    (325, 6),
    (326, 6),
    (326, 7),
    (328, 0),
    (328, 2),
    (328, 3),
    (328, 5),
    (328, 6),
    (329, 0),
    (329, 2),
    (329, 4),
    (329, 5),
    (329, 6),
    (329, 7),
    (330, 0),
    (330, 2),
    (330, 5),
    (331, 3),
    (331, 6),
    (333, 0),
    (333, 2),
    (333, 3),
    (333, 5),
    (333, 6),
    (334, 0),
    (334, 2),
    (334, 5),
    (335, 3),
    (337, 3),
    (339, 3),
    (341, 3),
    (343, 3),
    (345, 3),
    (347, 3),
    (349, 3),
    (233, 0),
    (233, 5),
    (234, 1),
    (236, 0),
    (236, 5),
    (237, 1),
    (238, 6),
    (239, 0),
    (239, 2),
    (239, 5),
    (239, 6),
    (240, 6),
    (241, 0),
    (241, 2),
    (241, 5),
    (241, 6),
)


def transfer(rows, special, idx):
    drop, moves = TRADES[idx]
    drop = set(drop.split())
    original = dict(rows)
    old_calls = {w: a for a, w in special}
    assert len(old_calls) == len(special)
    assert drop <= original.keys() | old_calls.keys()
    for w in drop:
        rows.pop(w, None)
    special[:] = [(a, w) for a, w in special if w not in drop]
    for item in moves.split():
        src, dst = item.split(":")
        assert (src in original) != (src in old_calls)
        if src in old_calls:
            special.append((old_calls[src], dst))
        else:
            prev = rows.get(dst, set())
            assert prev.isdisjoint(original[src])
            rows[dst] = prev | original[src]


def table(C):
    third = None
    if C.prefix_swap >= 351:
        C = copy(C)
        C.prefix_swap, third = CORAL[C.prefix_swap - 351]
    from projection import prepare

    # Produce the constant incidences with a dummy prefix. Only the call
    # labels survive, without any dependence on the dummy slot numbers.
    pattern = None
    if C.prefix_swap >= 310:
        C = copy(C)
        C.prefix_swap, pattern = SIX[C.prefix_swap - 310]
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
    if pattern is not None:
        regroup(rows, pattern)
    if third is not None:
        transfer(rows, special, third)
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
