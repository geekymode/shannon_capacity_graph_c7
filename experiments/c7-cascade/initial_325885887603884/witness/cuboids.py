"""Expand a recursive prefix into products indexed by the width of the initial call."""
from rectangles import prepare, copy, cache, separate, prefixes, old
from itertools import combinations
from collections import Counter


def shape(k):
    return "b" if k == 1 else (shape(k - 1), "b", 0, 1, -1)


def generate(C, k):
    loc = copy(C)
    loc.atom = lambda i: frozenset(loc.leaves[i])

    def union(parts):
        parts = list(parts)
        if isinstance(parts[0], frozenset):
            return frozenset().union(*parts)
        return tuple(q for group in parts for q in group)

    loc.union = union
    loc.put = lambda op, args: "pqrs"[2 * args[1] + args[2]]
    loc.wild = "*"

    def combine(a, b):
        if type(a) in (str, frozenset):
            a = ((a,),)
        assert isinstance(b, frozenset)
        return tuple(x + (b,) for x in a)

    loc.combine = combine
    raw = prepare(loc.doc, loc)((shape(k), "a", 0, 1, -1), True)
    boxes = []
    for (_, y, z), group in zip(loc.doc["inner"][0], raw, strict=True):
        for _, x, node in group:
            for box in ((node,),) if isinstance(node, str) else node:
                assert len(box) == k or type(box[0]) == str
                boxes.append((x + y + z, box))
    return boxes


def changed(C, k, code):
    assert k in (3, 4) and 77 <= code <= 82
    boxes = generate(C, k)
    S = frozenset(C.leaves[3]) & frozenset(C.leaves[5])
    assert len(S) == 318
    if code < 81:
        S = frozenset(v for v in S if C.sign(v) == 1)
        assert len(S) == 204
    U = frozenset([15910, 12277])
    V = frozenset([15953, 14328])
    assert not S & (U | V)

    def change(axis, X, drop, add):
        nonlocal boxes
        cells = tuple(X if i == axis else S for i in range(k))
        left = Counter({w: len(X) * len(S) ** (k - 1) for w in drop})
        out = []
        for w, b in boxes:
            if (
                w not in drop
                or type(b[0]) == str
                or any(a.isdisjoint(y) for a, y in zip(b, cells))
            ):
                out.append((w, b))
                continue
            area = 1
            prefix = ()
            for j, (a, y) in enumerate(zip(b, cells, strict=True)):
                if a - y:
                    out.append((w, prefix + (a - y,) + b[j + 1 :]))
                prefix += (a & y,)
                area *= len(a & y)
            left[w] -= area
        assert not any(left.values()), left
        boxes = out + [(w, cells) for w in add]

    change(0, U, [], ["THT", "TLH"])
    change(0, V, ["THJ", "TLV", "TVK"], ["THI", "TVG"])
    if code in (79, 80):
        change(0, U, ["VBY", "VJZ"], ["VBI", "VIL", "VLT"])
        change(0, V, ["HKZ", "HLK"], ["HLG", "HKL"])
    for i in range(1, k):
        if code % 2:
            change(i, U, [], ["HTZ", "THY", "TVZ"])
            change(i, V, ["HKZ", "THJ", "VJZ"], ["HGZ", "VIZ"])
        else:
            change(i, U, [], ["HLZ", "THY", "TVZ"])
            change(i, V, ["THJ", "VJZ"], ["VIZ"])
        if code in (79, 80):
            change(i, U, ["TLV"], ["TTV"])
            change(i, V, ["TKH"], ["TGH"])
    return tuple(boxes)


@cache
def explicit(a, b):
    return all(old.hood(x).isdisjoint(b) for x in a)


@cache
def checked(C, k, code):
    from reduced import EXITS

    return validate(C, k, changed(C, k, code))


def validate(C, k, boxes):
    from reduced import EXITS

    E, O = prefixes(C)

    @cache
    def internal(a):
        return bool(a) and all(
            old.hood(x) & a == {x} and old.hood(x).isdisjoint(EXITS) for x in a
        )

    @cache
    def even(b):
        return all(a <= E or a <= O for a in b) and sum(a <= O for a in b) % 2 == 0

    def apart(b, d):
        if len(b) > len(d):
            b, d = d, b
        for a, c in zip(reversed(b[1:]), reversed(d[1:])):
            if explicit(a, c):
                return True
        if len(b) == len(d):
            a, c = b[0], d[0]
            if isinstance(c, str):
                a, c = c, a
            if type(a) != str:
                return explicit(a, c)
            if type(c) == str:
                return a + c in ("pq", "qp", "rs", "sr")
            return a in "qs" and c <= E
        return (
            b[0] in ("q", "s") and type(d[0]) != str and even(d[: len(d) - len(b) + 1])
        )

    for w, b in boxes:
        assert len(w) == 3 and set(w) <= set("*BHVTIGXLJRKYZW")
        assert 1 <= len(b) <= k
        s = type(b[0]) == str
        assert (s and b[0] in "*pqrs") or (not s and len(b) == k)
        assert all(internal(a) for a in b[int(s) :])
    for (w, b), (v, d) in combinations(boxes, 2):
        if not separate(w, v):
            assert apart(b, d), (
                w,
                v,
                [a if type(a) == str else len(a) for a in b],
                [a if type(a) == str else len(a) for a in d],
            )
    return boxes


def plan(C, k, t):
    roots = {}
    for width in range(k, 0, -1):
        assert type(t) == tuple and len(t) == 5 and t[4] == -1
        assert t[1] == "b" or width == k
        for call in t[2:4]:
            if isinstance(call, tuple):
                assert len(call) == 1
                call = call[0]
            assert type(call) == int and call >= 0
        roots[width] = t
        t = t[0]
    assert t == "b"
    out = []
    for w, b in checked(C, k, C.cube_code):
        a = b[0]
        if a == "*":
            node = C.wild
        elif type(a) == str:
            width = k - len(b) + 1
            pos = "pqrs".index(a)
            j = roots[width][2 + pos // 2]
            node = (
                C.put("unturned", (width, j[0], pos % 2))
                if type(j) == tuple
                else C.put("call", (width, j, pos % 2))
            )
        else:
            node = C.rect_atom(a)
        for c in b[1:]:
            node = C.combine(node, C.rect_atom(c))
        out.append((w, node))
    return out
