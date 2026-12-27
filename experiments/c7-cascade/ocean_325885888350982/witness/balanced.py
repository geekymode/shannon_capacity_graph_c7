"""Direct public products with independent calls in two subtrees."""
from rectangles import prepare, copy, cache, old, separate, prefixes
from reduced import decode, EXITS
from collections import Counter, defaultdict
from itertools import combinations
from custom_graph import size


first_shapes = (
    (4, False, "chain"),
    (4, False, "split"),
    (5, False, "partial"),
    (5, True, "full"),
    (5, False, "full"),
    (6, True, "full"),
    (6, False, "full"),
    (7, True, "full"),
)


def boundary_at(n):
    return 5 if n >= 9 else n - (3 if n >= 7 else 2)


def shape(n, switch, second):
    if second in ("stub", "join"):
        assert n == 4 and not switch
        pair = ("b", "b", 0, 1, -1)
        if second == "stub":
            return ((pair, "b", 0, -1, -1), "b", 0, -1, -1)
        return (pair, ("b", "a", 0, 1, -1), 0, 1, -1)

    if isinstance(second, str) and len(second) in (3, 4) and set(second) <= set("ab"):
        assert len(second) == n
        t = second[0]
        for c in second[1:]:
            t = (t, c, 0, 1, -1)
        return (*t[:3], (1, 1), -1) if switch else t
    if second in ("split", "chain", "partial", "full"):
        assert (n, switch, second) in first_shapes
        left = ("a", "b", 0, 1, -1)
        if second == "chain":
            return ((left, "b", 0, -1, -1), "b", 0, -1, -1)
        full = second != "partial"
        for _ in range(n - (5 if n == 7 else 4)):
            left = (left, "b", 0, 1 if full else -1, -1)
        right = ("b", "a", 0, 1, -1)
        if n == 7:
            right = (right, "a", 0, 1, -1)
        return left, right, 0, (1, 1) if switch else 1 if full else -1, -1
    if n in (9, 10):
        assert (n, switch, second) in (
            (9, True, "a"),
            (9, True, "b"),
            (9, False, "b"),
            (10, False, "b"),
        )
        left = second
        for _ in range(4):
            left = (left, "b", 0, 1, -1)
        right = ("b", "a", 0, 1, -1)
        if n == 10:
            right = (right, "a", 0, 1, -1)
        right = (right, ("a", "b", 0, 1, -1), 0, 1, -1)
        return left, right, 0, (1, 1) if switch else 1, -1
    assert n in (5, 6, 7, 8)
    if second == 2:
        assert not switch and n in (5, 6, 7)
        t = ("b", "b", 0, 1, -1)
        for _ in range(1 if n == 5 else 2):
            t = (t, "b", 0, -1, -1)
        right = ("b", "a", 0, 1, -1)
        if n == 7:
            right = (right, "a", 0, 1, -1)
        return (t, right, 0, -1 if n == 5 else 1, -1)
    if n >= 7:
        assert second
    t = "b"
    for _ in range(n - (4 if n >= 7 else 3)):
        t = (t, "b", 0, 1 if second else -1, -1)
    right = ("b", "a", 0, 1, -1)
    if n >= 7:
        right = (right, "a", 0, 1, -1)
    return (t, right, 0, (1, 1) if switch else 1 if second else -1, -1)


def generate(C, n, switch, second):
    loc = copy(C)
    loc.atom = lambda i: frozenset(loc.leaves[i])
    loc.free_span = lambda width: "*" + str(width)

    def union(parts):
        parts = list(parts)
        if type(parts[0]) == frozenset:
            return tuple((x,) for x in parts)
        return tuple(q for group in parts for q in group)

    loc.union = union

    def put(op, args):
        if op == "filter":
            return args[0] if args[1] % 2 == 0 else ()
        assert op in ("call", "unturned")
        k, j, b = args
        return "pqrs"[2 * j + b] + str(k)

    loc.put = put

    def rows(x):
        return ((x,),) if type(x) in (frozenset, str) else x

    loc.combine = lambda x, y: tuple(a + b for a in rows(x) for b in rows(y))
    raw = prepare(loc.doc, loc, branch=7 if switch else 0)(
        shape(n, switch, second), False
    )
    return [
        (y + z, b)
        for (_, y, z), group in zip(loc.doc["inner"][0], raw, strict=True)
        for _, _, node in group
        for b in node
    ]


def span(a):
    return 1 if type(a) != str else int(a[1:])


def change(boxes, region, drop, add):
    k = len(region)
    goal = 1
    for a in region:
        goal *= len(a)
    left = Counter({w: goal for w in drop})
    out = []
    for w, b in boxes:
        if (
            w not in drop
            or any(type(a) == str for a in b)
            or any(a.isdisjoint(y) for a, y in zip(b, region))
        ):
            out.append((w, b))
            continue
        area = 1
        prefix = ()
        for j, (a, y) in enumerate(zip(b, region, strict=True)):
            if a - y:
                out.append((w, prefix + (a - y,) + b[j + 1 :]))
            prefix += (a & y,)
            area *= len(a & y)
        left[w] -= area
    assert not any(left.values()), left
    return out + [(w, region) for w in add]


def edit_chain(C, n, switch, letters, code):
    short = 160 <= code <= 175
    if short:
        assert n == 4 and not switch and letters == ("stub" if code < 168 else "join")
    assert short or (
        134 <= code <= 149
        and n in (3, 4)
        and len(letters) == n
        and set(letters) <= set("ab")
    )
    mode = code % 8 if short else (code - 134) % 8
    common = frozenset(C.leaves[3]) & frozenset(C.leaves[5])
    S = frozenset(x for x in common if C.sign(x) == 1)
    assert len(S) == 204 and len(common) == 318
    sets = [
        frozenset(pair)
        for pair in [(15953, 14328), (15910, 12277), (13158, 14733), (12864, 2385)]
    ]
    assert all(common.isdisjoint(X) for X in sets)
    boxes = generate(C, n, switch, letters)
    added = []
    # The rightmost leaf in the balanced shape has the opposite orientation.
    for axis, leaf in enumerate("bbbb" if short else letters):
        flipped = (leaf == "b") == (axis == 0)
        partners = S
        if flipped:
            before = ["HJ LV VK", "KH", "BY IK JZ VV", "KK KZ LK"]
            after = ["VR", "HJ KH LH", "BY IR JZ", "RZ VV XR"]
            if mode in (6, 7):
                after[:2] = ["VG", "HI HT KH LH"]
        else:
            if mode == 0:
                continue
            before = ["HJ KH", "LV VK", "KK KZ LK", "BY IK JZ VV"]
            if mode in (1, 2, 6):
                after = ["GH", "HY TV VW" if mode != 2 else "HY TV VK VZ", *before[2:]]
            elif mode == 5:
                partners = common
                after = ["RH", "HI LV VK VL", "RL XR", "BI IR JL VV"]
            else:
                after = [
                    "GH",
                    "HI TV VK VL",
                    "LR RX" if mode == 4 else "RL XR",
                    "BI IR JL VV",
                ]
        for group, drop, put in zip(sets, before, after, strict=True):
            if drop == put:
                continue
            region = tuple(group if i == axis else partners for i in range(n))
            boxes = change(boxes, region, drop.split(), put.split())
            added.extend((w, region) for w in put.split())
    return tuple(boxes), tuple(added)


def retile(C, n, switch, second, code):
    assert 5 <= n <= 7 and code in range(256, 264)
    base = 126 if code >= 260 else 121
    boxes, prior = edited(C, n, switch, second, base)
    mode = code % 4
    drop = {"TV", "GH", "XR", "IR" if mode < 2 else "RZ"}
    move = [("GH", "RH"), ("VW", "LV")]
    if mode < 2:
        move.append(("IR", "IK"))
        variants = ["XK"] if mode == 0 else ["RR", "LR"]
    else:
        variants = ["XK", "KZ"] if mode == 2 else ["RR", "KZ", "LK"]
    move.extend(("XR", w) for w in variants)
    assert all((w, b) in prior for w, b in boxes if w in drop)
    keep = [(w, b) for w, b in boxes if w not in drop]
    fresh = [(w, b) for w, b in prior if w not in drop]
    for donor, target in move:
        source = [b for w, b in boxes if w == donor]
        assert len(source) == (n - 1 if donor in ("GH", "VW") else 1)
        for b in source:
            assert all(type(a) == frozenset for a in b)
            keep.append((target, b))
            fresh.append((target, b))
    return tuple(keep), tuple(fresh)


def band(C, n, switch, second, code):
    assert 264 <= code < 276
    base = (130, 132, 121, 123, 151, 153, 126, 128)[
        (code - 264) // 3 * 2 + (code % 3 == 2)
    ]
    mode = (7, 8, 5)[code % 3]
    boxes, prior = edited(C, n, switch, second, base)
    first = 0 if base in (130, 132) else 1
    if mode == 5:
        drop = {"GH", "TV"}
        move = [("GH", "RH"), ("TV", "LV")]
    else:
        drop = {"GH", "TV", "VW"}
        move = [
            ("GH", "RH"),
            ("TV", "LV"),
            ("VW", "VZ"),
            ("VW", "VR" if mode == 8 else "VK"),
        ]
    assert all((w, q) in prior for w, q in boxes if w in drop)
    keep = [(w, q) for w, q in boxes if w not in drop]
    fresh = [(w, q) for w, q in prior if w not in drop]
    for donor, target in move:
        source = [q for w, q in prior if w == donor]
        assert len(source) == n - first
        for q in source:
            keep.append((target, q))
            fresh.append((target, q))
    return tuple(keep), tuple(fresh)


def edited(C, n, switch, second, code):
    if code >= 264:
        return band(C, n, switch, second, code)
    if code >= 256:
        return retile(C, n, switch, second, code)
    if 134 <= code < 150 or 160 <= code <= 175:
        return edit_chain(C, n, switch, second, code)
    vg = 150 <= code <= 159
    if vg:
        code -= 30
    if 120 <= code <= 129:
        assert 5 <= n <= 8 and second and ((second == 2) == (code >= 125))
        mode = (code - 120) % 5
        if mode == 0:
            boxes, added = generate(C, n, switch, second), []
        else:
            other = (
                [113, 114, 117, 118]
                if second == 2
                else [107, 108, 115, 116]
                if n <= 6
                else [111, 112, 115, 116]
            )[mode - 1]
            boxes, prior = edited(C, n, switch, second, other)
            added = list(prior)
        S = frozenset(v for v in set(C.leaves[3]) & set(C.leaves[5]) if C.sign(v) == 1)
        assert len(S) == 204
        for pair, drop, put in [
            ((15953, 14328), ["HJ", "LV", "VK"], ["VG" if vg else "VR"]),
            (
                (15910, 12277),
                ["KH"],
                ["HI", "HT", "KH", "LH"] if vg else ["HJ", "KH", "LH"],
            ),
            ((13158, 14733), ["BY", "IK", "JZ", "VV"], ["BY", "IR", "JZ"]),
            ((12864, 2385), ["KK", "KZ", "LK"], ["RZ", "VV", "XR"]),
        ]:
            assert S.isdisjoint(pair)
            region = (frozenset(pair),) + (S,) * (n - 1)
            boxes = change(boxes, region, drop, put)
            added.extend((w, region) for w in put)
        return tuple(boxes), tuple(added)
    leading = 130 <= code <= 133
    if leading:
        assert (n, switch, second) in first_shapes
        code = [107, 108, 115, 116][code - 130]
    elif code == 119:
        assert n in (9, 10)
    elif code >= 115:
        assert second and ((second == 2) == (code >= 117))
    else:
        assert (code >= 113) == (second == 2)
    if not leading and code < 113:
        assert (code >= 111) == (n >= 7)
    boxes = generate(C, n, switch, second)
    S = frozenset(C.leaves[3]) & frozenset(C.leaves[5])
    assert len(S) == 318 and 107 <= code <= 119
    if code <= 108 or code >= 111:
        S = frozenset(v for v in S if C.sign(v) == 1)
        assert len(S) == 204
    U = frozenset([15910, 12277])
    V = frozenset([15953, 14328])
    assert not S & (U | V)
    added = []
    for i in range(0 if leading or second == "a" else 1 if second else n - 2, n):

        def region(a):
            return tuple(a if i == j else S for j in range(n))

        if 115 <= code <= 118:
            A = frozenset([13158, 14733])
            B = frozenset([12864, 2385])
            assert S.isdisjoint(A | B)
            for x, drop, put in [
                (U, ["LV", "VK"], ["HI", "TV", "VK", "VL"]),
                (V, ["HJ", "KH"], ["GH"]),
                (A, ["KK", "KZ", "LK"], ["RL", "XR"] if code % 2 else ["LR", "RX"]),
                (B, ["BY", "IK", "JZ", "VV"], ["BI", "IR", "JL", "VV"]),
            ]:
                boxes = change(boxes, region(x), drop, put)
                added.extend((w, region(x)) for w in put)
            continue
        left = ["HY", "TV", "VW"] if code % 2 else ["HY", "TV", "VZ"]
        boxes = change(boxes, region(U), ["VK", "LV"] if code % 2 else ["LV"], left)
        boxes = change(boxes, region(V), ["HJ", "KH"], ["GH"])
        added.extend((w, region(U)) for w in left)
        added.append(("GH", region(V)))
    return tuple(boxes), tuple(added)


@cache
def disjoint(a, b):
    return all(old.hood(x).isdisjoint(b) for x in a)


def comparisons(C, boxes, added, n, switch, chain=False):
    E, O = prefixes(C)

    @cache
    def internal(a):
        return a and all(
            old.hood(x) & a == {x} and old.hood(x).isdisjoint(EXITS) for x in a
        )

    @cache
    def even(a):
        return all(x <= E or x <= O for x in a) and sum(x <= O for x in a) % 2 == 0

    def apart(b, d):
        start = 0
        for a in d:
            width = span(a)
            if type(a) == str:
                if a[0] in "qs" and even(b[start : start + width]):
                    return True
            elif disjoint(b[start], a):
                return True
            start += width
        return False

    for w, b in boxes:
        assert len(w) == 2 and sum(map(span, b)) == n
        assert all(type(a) == str or internal(a) for a in b)
    for w, b in added:
        assert boxes.count((w, b)) == 1
        assert all(type(a) == frozenset for a in b)
        for v, d in boxes:
            if w == v and b == d:
                continue
            assert separate(w, v) or apart(b, d), (
                w,
                v,
                [a if type(a) == str else len(a) for a in b],
                [a if type(a) == str else len(a) for a in d],
            )
    if switch:
        r = "r" + str(n - 1 if chain else boundary_at(n))
        s = "s" + str(n - 1 if chain else boundary_at(n))
        lists = [Counter(d[1:] for w, d in boxes if d[0] == u) for u in (r, s)]
        assert set(lists[0]) == set(lists[1]) and lists[0]


@cache
def table(C, n, switch, second, code):
    boxes, new = edited(C, n, switch, second, code)
    comparisons(C, boxes, new, n, switch, 134 <= code < 150)
    return boxes


def structure(t, n, mixed=False, leading=False, chain=False, short=0):
    if chain:
        if n not in (3, 4):
            return
        letters = ""
        node = t
        for _ in range(n - 1):
            if type(node) != tuple or len(node) != 5 or node[1] not in ("a", "b"):
                return
            letters = node[1] + letters
            node = node[0]
        if node not in ("a", "b"):
            return
        letters = node + letters
    if n == 4 and not leading and not chain and not short:
        return
    if (
        (n not in (4, 5, 6, 7, 8, 9, 10) and not chain)
        or type(t) != tuple
        or len(t) != 5
    ):
        return
    switch = type(t[3]) == tuple and len(t[3]) == 2
    second = t[3] != -1
    if short:
        if n != 4 or switch or short not in range(160, 176):
            return
        second = "stub" if short < 168 else "join"
    elif chain:
        second = letters
    elif leading:
        second = (
            ("chain" if t[1] == "b" else "split")
            if n == 4
            else ("partial" if t[3] == -1 else "full")
        )
        if (n, switch, second) not in first_shapes:
            return
    elif n >= 9:
        first = t[0]
        while type(first) == tuple and len(first) == 5:
            first = first[0]
        if (n, switch, first) not in (
            (9, True, "a"),
            (9, True, "b"),
            (9, False, "b"),
            (10, False, "b"),
        ):
            return
        second = first
    if mixed:
        if n not in (5, 6, 7) or switch:
            return
        second = 2
    if n >= 7 and not second:
        return
    slots = {}

    def visit(a, b, offset):
        if type(b) == str:
            return a == b
        if type(a) != tuple or len(a) != 5 or a[4] != -1:
            return False
        width = size(b[0])
        if (offset, width) in slots:
            return False
        slots[offset, width] = a
        for x, y in zip(a[2:4], b[2:4]):
            if y == -1:
                if x != -1:
                    return False
            elif type(x) == tuple:
                if len(x) != (2 if type(y) == tuple else 1) or not all(
                    type(i) == int and i >= 0 for i in x
                ):
                    return False
            elif type(y) == tuple or type(x) != int or x < 0:
                return False
        return visit(a[0], b[0], offset) and visit(a[1], b[1], offset + width)

    if visit(t, shape(n, switch, second), 0):
        return switch, second, slots


@cache
def factor(boxes, boundary):
    # Preserve multiplicity. Keep every right list for a given left prefix.
    pairs = defaultdict(list)
    for w, b in boxes:
        i = 0
        stop = 0
        while stop < boundary:
            stop += span(b[i])
            i += 1
        assert stop == boundary
        pairs[w, b[:i]].append(b[i:])
    groups = defaultdict(list)
    for (w, left), right in pairs.items():
        groups[w, tuple(right)].append(left)
    return tuple((w, tuple(left), right) for (w, right), left in groups.items())


COVE = (((7, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'KH'), (10, 'HY TV VW', 'HY LV VW'), (11, 'GH', 'KH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'RH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'KH'))), ((6, 121, False, True), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'KH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'KH'))), ((7, 126, False, 2), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'KH'), (10, 'HY TV VW', 'HY LV VW'), (11, 'GH', 'KH'))), ((7, 126, False, 2), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'KH'), (10, 'HY TV VW', 'HY LV VK VZ'), (11, 'GH', 'KH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'RH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'KH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'KH'))), ((5, 126, False, 2), ((8, 'VR', 'VG'), (9, 'HJ KH LH', 'HI HT XH'), (10, 'BY IR JZ', 'BY IW'), (11, 'RZ VV XR', 'VV XW'))), ((5, 153, False, True), ((16, 'VG', 'VK'), (17, 'HI HT KH LH', 'HJ KH LH'), (18, 'BY IR JZ', 'BY IR IZ'), (19, 'RZ VV XR', 'VV XW'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'RH'))), ((7, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'KH'), (10, 'HY TV VW', 'HY LV VK VZ'), (11, 'GH', 'KH'))), ((6, 121, False, True), ((10, 'VR', 'VG'), (11, 'HJ KH LH', 'HI HT LH RH'), (12, 'BY IR JZ', 'BY IR IZ'), (13, 'RZ VV XR', 'VV XW'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'KH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'KH'))), ((5, 153, False, True), ((16, 'VG', 'VK'), (17, 'HI HT KH LH', 'HJ LH RH'), (18, 'BY IR JZ', 'BY IW'), (19, 'RZ VV XR', 'VV XW'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'RH'))), ((4, 130, False, 'chain'), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'RH'))), ((6, 121, False, True), ((10, 'VR', 'VG'), (11, 'HJ KH LH', 'HI HT LH RH'), (12, 'BY IR JZ', 'BY IW'), (13, 'RZ VV XR', 'VV XW'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'RH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'KH'))), ((5, 126, False, 2), ((8, 'VR', 'VG'), (9, 'HJ KH LH', 'HI HT KH LH'), (10, 'BY IR JZ', 'BY IR IZ'), (11, 'RZ VV XR', 'VV XW'))), ((4, 130, False, 'chain'), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'RH'))), ((5, 126, False, 2), ((8, 'VR', 'VG'), (9, 'HJ KH LH', 'HI HT XH'), (10, 'BY IR JZ', 'BY IR IZ'), (11, 'RZ VV XR', 'VV XW'))), ((6, 121, False, True), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'RH'))), ((6, 256, False, True), ((0, 'HY LV VW', 'HY TV VW'), (1, 'HY LV VW', 'HY TV VW'), (2, 'HY LV VW', 'HY TV VW'), (3, 'HY LV VW', 'HY TV VW'), (4, 'HY LV VW', 'HY TV VW'), (9, 'RH', 'GH'), (10, 'RH', 'GH'), (11, 'RH', 'GH'), (12, 'RH', 'GH'), (13, 'RH', 'GH'))), ((5, 153, False, True), ((16, 'VG', 'VK'), (17, 'HI HT KH LH', 'HJ XH'), (18, 'BY IR JZ', 'BY IW'), (19, 'RZ VV XR', 'VV XW'))), ((5, 153, False, True), ((16, 'VG', 'VK'), (17, 'HI HT KH LH', 'HJ XH'), (18, 'BY IR JZ', 'BY IR IZ'), (19, 'RZ VV XR', 'VV XW'))), ((6, 121, False, True), ((10, 'VR', 'VG'), (11, 'HJ KH LH', 'HI HT XH'), (12, 'BY IR JZ', 'BY IW'), (13, 'RZ VV XR', 'VV XW'))), ((3, 137, False, 'bbb'), ((5, 'HI TV VK VL', 'HI TV VX'), (6, 'RL XR', 'XX'), (7, 'BI IR JL VV', 'BI IX VV'), (9, 'HI TV VK VL', 'HI TV VX'), (10, 'RL XR', 'XX'), (11, 'BI IR JL VV', 'BI IX VV'))), ((5, 126, False, 2), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'KH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'KH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'KH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VK VZ'), (9, 'GH', 'KH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VW'), (1, 'GH', 'KH'), (2, 'HY TV VW', 'HY LV VW'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VW'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VW'), (7, 'GH', 'KH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'RH'))), ((6, 126, False, 2), ((0, 'HY TV VW', 'HY LV VK VZ'), (1, 'GH', 'RH'), (2, 'HY TV VW', 'HY LV VK VZ'), (3, 'GH', 'RH'), (4, 'HY TV VW', 'HY LV VK VZ'), (5, 'GH', 'RH'), (6, 'HY TV VW', 'HY LV VK VZ'), (7, 'GH', 'RH'), (8, 'HY TV VW', 'HY LV VW'), (9, 'GH', 'RH'))), ((3, 137, False, 'bbb'), ((5, 'HI TV VK VL', 'HI TV VX'), (6, 'RL XR', 'XX'), (7, 'BI IR JL VV', 'BI IX VV'), (9, 'HI TV VK VL', 'HI TV VX'), (10, 'RL XR', 'XX'), (11, 'BI IR JL VV', 'BI IL IR VV'))), ((6, 256, False, True), ((0, 'HY LV VW', 'HY TV VK VZ'), (1, 'HY LV VW', 'HY TV VK VZ'), (2, 'HY LV VW', 'HY TV VK VZ'), (3, 'HY LV VW', 'HY TV VK VZ'), (4, 'HY LV VW', 'HY TV VK VZ'), (9, 'RH', 'GH'), (10, 'RH', 'GH'), (11, 'RH', 'GH'), (12, 'RH', 'GH'), (13, 'RH', 'GH'))), ((3, 138, False, 'bbb'), ((5, 'HI TV VK VL', 'HI TV VX'), (6, 'LR RX', 'XX'), (7, 'BI IR JL VV', 'BI IK IL VV'), (9, 'HI TV VK VL', 'HI TV VL VR'), (10, 'LR RX', 'XX'), (11, 'BI IR JL VV', 'BI IK IL VV'))), ((4, 137, False, 'bbbb'), ((4, 'GH', 'HJ XH'), (5, 'HI TV VK VL', 'VR'), (6, 'RL XR', 'XW'), (7, 'BI IR JL VV', 'BY IR IZ VV'), (8, 'GH', 'HJ XH'), (9, 'HI TV VK VL', 'VR'), (10, 'RL XR', 'VV XW'), (11, 'BI IR JL VV', 'BY IR IZ'), (12, 'GH', 'HJ XH'), (13, 'HI TV VK VL', 'VR'), (14, 'RL XR', 'VV XW'), (15, 'BI IR JL VV', 'BY IW'))), ((5, 153, False, True), ((16, 'VG', 'VK'), (17, 'HI HT KH LH', 'HJ LH RH'), (18, 'BY IR JZ', 'BY IR IZ'), (19, 'RZ VV XR', 'VV XW'))), ((4, 137, False, 'bbbb'), ((4, 'GH', 'HJ VR XH'), (5, 'HI TV VK VL', ''), (6, 'RL XR', 'XW'), (7, 'BI IR JL VV', 'BY IR IZ VV'), (8, 'GH', 'HJ VR XH'), (9, 'HI TV VK VL', ''), (10, 'RL XR', 'VV XW'), (11, 'BI IR JL VV', 'BY IR IZ'), (12, 'GH', 'HJ RH'), (13, 'HI TV VK VL', 'LV VR'), (14, 'RL XR', 'VV XW'), (15, 'BI IR JL VV', 'BY IR IZ'))), ((7, 121, False, True), ((12, 'VR', 'VG'), (13, 'HJ KH LH', 'HI HT KH LH'), (14, 'BY IR JZ', 'BY IW'), (15, 'RZ VV XR', 'VV XW'))), ((7, 121, False, True), ((12, 'VR', 'VG'), (13, 'HJ KH LH', 'HI HT XH'), (14, 'BY IR JZ', 'BY IW'), (15, 'RZ VV XR', 'VV XW'))))

HARBOR = (((5, 126, False, 2), ((8, 'VR', 'VG'), (9, 'HJ KH LH', 'HI HT LH RH'))),
 ((5, 153, False, True), ((16, 'VG', 'VR'), (17, 'HI HT KH LH', 'HJ LH RH'))),
 ((6, 121, False, True), ((10, 'VR', 'VG'), (11, 'HJ KH LH', 'HI HT LH RH'))),
 ((5, 153, False, True),
  ((0, 'HI TV VK VL', 'HY TV VR VZ'),
   (2, 'RL XR', 'RZ XR'),
   (3, 'BI IR JL VV', 'BY IR JZ VV'),
   (4, 'HI TV VK VL', 'HY TV VR VZ'),
   (6, 'RL XR', 'RZ XR'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (8, 'HI TV VK VL', 'HY TV VR VZ'),
   (10, 'RL XR', 'RZ XR'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'),
   (12, 'HI TV VK VL', 'HY TV VR VZ'),
   (14, 'RL XR', 'LR RR RZ'),
   (15, 'BI IR JL VV', 'BY IR JZ VV'),
   (16, 'VG', 'VR'),
   (17, 'HI HT KH LH', 'HJ LH RH'))),
 ((4, 137, False, 'bbbb'),
  ((4, 'GH', 'RH'),
   (5, 'HI TV VK VL', 'HI LV VX'),
   (8, 'GH', 'RH'),
   (9, 'HI TV VK VL', 'HI LV VX'),
   (12, 'GH', 'RH'),
   (13, 'HI TV VK VL', 'HI LV VX'))),
 ((3, 137, True, 'abb'),
  ((1, 'HI TV VK VL', 'HY TV VR VZ'),
   (2, 'RL XR', 'LR RR RZ'),
   (3, 'BI IR JL VV', 'BY IR JZ VV'),
   (5, 'HI TV VK VL', 'HY TV VR VZ'),
   (6, 'RL XR', 'LR RR RZ'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (9, 'HI TV VK VL', 'HY TV VR VZ'),
   (10, 'RL XR', 'RZ XR'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'))),
 ((4, 141, False, 'bbbb'),
  ((5, 'HI TV VK VL', 'HY TV VR VZ'),
   (6, 'RL XR', 'RZ XR'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (9, 'HI TV VK VL', 'HY TV VR VZ'),
   (10, 'RL XR', 'RZ XR'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'),
   (13, 'HI TV VK VL', 'HY TV VR VZ'),
   (14, 'RL XR', 'LR RR RZ'),
   (15, 'BI IR JL VV', 'BY IR JZ VV'))),
 ((7, 121, False, True), ((12, 'VR', 'VG'), (13, 'HJ KH LH', 'HI HT LH RH'))),
 ((4, 141, True, 'bbbb'),
  ((5, 'HI TV VK VL', 'HY TV VR VZ'),
   (6, 'RL XR', 'LR RR RZ'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (9, 'HI TV VK VL', 'HY TV VR VZ'),
   (10, 'RL XR', 'LR RR RZ'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'),
   (13, 'HI TV VK VL', 'HY TV VR VZ'),
   (14, 'RL XR', 'LR RR RZ'),
   (15, 'BI IR JL VV', 'BY IR JZ VV'))),
 ((7, 151, False, True), ((12, 'VG', 'VR'), (13, 'HI HT KH LH', 'HJ LH RH'))),
 ((6, 151, False, True), ((10, 'VG', 'VR'), (11, 'HI HT KH LH', 'HJ LH RH'))),
 ((5, 123, False, True),
  ((0, 'HI TV VK VL', 'HY LV VR VZ'),
   (1, 'GH', 'RH'),
   (2, 'RL XR', 'LR RR RZ'),
   (3, 'BI IR JL VV', 'BY IR JZ VV'),
   (4, 'HI TV VK VL', 'HY LV VR VZ'),
   (5, 'GH', 'RH'),
   (6, 'RL XR', 'LR RR RZ'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (8, 'HI TV VK VL', 'HY LV VR VZ'),
   (9, 'GH', 'RH'),
   (10, 'RL XR', 'LR RR RZ'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'),
   (12, 'HI TV VK VL', 'HY LV VR VZ'),
   (13, 'GH', 'RH'),
   (14, 'RL XR', 'LR RR RZ'),
   (15, 'BI IR JL VV', 'BY IR JZ VV'))),
 ((5, 123, False, True),
  ((0, 'HI TV VK VL', 'HI LV VX'),
   (1, 'GH', 'RH'),
   (4, 'HI TV VK VL', 'HI LV VX'),
   (5, 'GH', 'RH'),
   (8, 'HI TV VK VL', 'HI LV VX'),
   (9, 'GH', 'RH'),
   (12, 'HI TV VK VL', 'HI LV VX'),
   (13, 'GH', 'RH'))),
 ((3, 141, True, 'bbb'),
  ((5, 'HI TV VK VL', 'HY TV VR VZ'),
   (6, 'RL XR', 'LR RR RZ'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (9, 'HI TV VK VL', 'HY TV VR VZ'),
   (10, 'RL XR', 'LR RR RZ'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'))),
 ((4, 137, False, 'bbbb'),
  ((4, 'GH', 'HJ RH'),
   (5, 'HI TV VK VL', 'LV VR'),
   (6, 'RL XR', 'LR RR RZ'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (8, 'GH', 'HJ RH'),
   (9, 'HI TV VK VL', 'LV VR'),
   (10, 'RL XR', 'LR RR RZ'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'),
   (12, 'GH', 'HJ RH'),
   (13, 'HI TV VK VL', 'LV VR'),
   (14, 'RL XR', 'LR RR RZ'),
   (15, 'BI IR JL VV', 'BY IR JZ VV'))),
 ((4, 140, True, 'bbbb'), ((2, 'BY IR JZ', 'BI IR JL'), (3, 'RZ VV XR', 'LR RL RR VV'))),
 ((5, 123, False, True),
  ((0, 'HI TV VK VL', 'HY TV VR VZ'),
   (2, 'RL XR', 'LR RR RZ'),
   (3, 'BI IR JL VV', 'BY IR JZ VV'),
   (4, 'HI TV VK VL', 'HY TV VR VZ'),
   (6, 'RL XR', 'LR RR RZ'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (8, 'HI TV VK VL', 'HY TV VR VZ'),
   (10, 'RL XR', 'LR RR RZ'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'),
   (12, 'HI TV VK VL', 'HY TV VR VZ'),
   (14, 'RL XR', 'LR RR RZ'),
   (15, 'BI IR JL VV', 'BY IR JZ VV'))),
 ((4, 137, False, 'bbbb'),
  ((5, 'HI TV VK VL', 'HY TV VR VZ'),
   (6, 'RL XR', 'RZ XR'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (9, 'HI TV VK VL', 'HY TV VR VZ'),
   (10, 'RL XR', 'RZ XR'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'),
   (13, 'HI TV VK VL', 'HY TV VR VZ'),
   (14, 'RL XR', 'LR RR RZ'),
   (15, 'BI IR JL VV', 'BY IR JZ VV'))),
 ((4, 137, False, 'bbbb'),
  ((4, 'GH', 'HJ LV RH'),
   (5, 'HI TV VK VL', 'VR'),
   (6, 'RL XR', 'LR RR RZ'),
   (7, 'BI IR JL VV', 'BY IR JZ VV'),
   (8, 'GH', 'HJ LV RH'),
   (9, 'HI TV VK VL', 'VR'),
   (10, 'RL XR', 'LR RR RZ'),
   (11, 'BI IR JL VV', 'BY IR JZ VV'),
   (12, 'GH', 'HJ RH'),
   (13, 'HI TV VK VL', 'LV VR'),
   (14, 'RL XR', 'RZ XR'),
   (15, 'BI IR JL VV', 'BY IR JZ VV'))),
 ((3, 141, True, 'bbb'), ((2, 'BY IR JZ', 'BI IR JL'), (3, 'RZ VV XR', 'LR RL RR VV'))),
 ((3, 137, True, 'bbb'),
  ((4, 'GH', 'HJ RH'),
   (5, 'HI TV VK VL', 'LV VR'),
   (6, 'RL XR', 'LR RR RZ VV'),
   (7, 'BI IR JL VV', 'BY IR JZ'),
   (8, 'GH', 'HJ RH'),
   (9, 'HI TV VK VL', 'LV VR'),
   (10, 'RL XR', 'LR RR RZ VV'),
   (11, 'BI IR JL VV', 'BY IR JZ'))))

INLET = (((4, 140, True, 'bbbb'), 0, 377, 9),
 ((4, 140, True, 'bbbb'), 1, 418, 27),
 ((4, 140, True, 'bbbb'), 2, 391, 18),
 ((3, 140, True, 'bbb'), 0, 172, 4),
 ((3, 140, True, 'bbb'), 1, 188, 12),
 ((5, 152, True, True), 1, 936, 48),
 ((5, 152, True, True), 3, 966, 64),
 ((3, 137, True, 'abb'), 0, 213, 6),
 ((5, 130, True, 'full'), 0, 841, 20),
 ((5, 130, True, 'full'), 1, 940, 60),
 ((5, 151, True, True), 0, 865, 16),
 ((5, 151, True, True), 1, 946, 48),
 ((5, 151, True, True), 2, 895, 32),
 ((5, 151, True, True), 3, 976, 64),
 ((3, 140, False, 'bbb'), 0, 172, 4),
 ((3, 141, True, 'bbb'), 0, 211, 4),
 ((3, 141, True, 'bbb'), 2, 216, 8),
 ((3, 135, False, 'bbb'), 0, 171, 4),
 ((3, 137, False, 'bbb'), 0, 210, 4))

@cache
def widen(C, n, switch, second, code, mode):
    boxes, prior = edited(C,n,switch,second,code)
    boxes = list(boxes)
    added = []
    W = frozenset(C.leaves[3]) & frozenset(C.leaves[5])
    S = frozenset(x for x in W if C.sign(x) == 1)
    T = W - S
    assert (len(S), len(T)) == (204, 114)
    V,U,A,B = map(frozenset,[(15953,14328),(15910,12277),(13158,14733),(12864,2385)])
    assert all(X.isdisjoint(W) for X in (V,U,A,B))
    assert 0 <= mode < 4
    moves = [(A, "", "VV"),(B, "VV", "")]
    if mode & 1:
        moves = [(A, "", "LZ VV"),(B, "JZ VV", "IZ")]
    if mode & 2:
        moves += [(U, "LV", ""),(V, "", "LH")]
    for i in range(n):
        if 134 <= code < 150:
            if (second[i] == "b") == (i == 0):
                continue
        elif i == 0 and code not in (130,132):
            continue
        for j in range(n):
            if j == i:
                continue
            for group, drop, put in moves:
                region = tuple(group if d==i else S if d<j else T if d==j else W for d in range(n))
                boxes = change(boxes,region,drop.split(),put.split())
                added.extend((w,region) for w in put.split())
    assert added
    assert all(boxes.count(term) == 1 for term in prior)
    comparisons(C,boxes,tuple(prior)+tuple(added),n,switch,134<=code<150)
    return tuple(boxes), tuple(added)


def inset(C, n, code, switch, second, option):
    key, mode, size, count = INLET[option - 686]
    assert key == (n, code, switch, second)
    boxes, added = widen(C, n, switch, second, code, mode)
    assert (len(boxes), len(added)) == (size, count)
    return boxes, added


@cache
def revised(C,n,switch,second,code,option):
    key,changes=HARBOR[option-665] if option>=665 else COVE[option-455]
    assert key==(n,code,switch,second)
    boxes,prior=edited(C,n,switch,second,code)
    groups=list(dict.fromkeys(b for w,b in prior))
    labels={b:sorted(w for w,a in prior if a==b) for b in groups}
    changed=set()
    for i,old,new in changes:
        b=groups[i]
        assert b not in changed and labels[b]==old.split()
        changed.add(b)
        labels[b]=new.split()
    fixed=Counter(boxes)
    fixed.subtract(prior)
    assert all(amount>=0 for amount in fixed.values())
    added=tuple((w,b) for b in groups for w in labels[b])
    assert len(added)==len(set(added))
    result=tuple(fixed.elements())+added
    comparisons(C,result,added,n,switch,134<=code<150)
    return result,added


BAY = (
    ((4, 130, False, 'chain'), 0, 594, 64),
    ((4, 130, False, 'chain'), 1, 606, 76),
    ((4, 130, False, 'chain'), 2, 597, 67),
    ((4, 132, False, 'chain'), 0, 640, 92),
    ((4, 132, False, 'chain'), 1, 652, 104),
    ((4, 132, False, 'chain'), 2, 643, 95),
    ((4, 130, False, 'chain'), -1, 382, 22),
    ((4, 132, False, 'chain'), -1, 494, 50),
    ((4, 130, False, 'chain'), 0, 612, 70),
    ((4, 130, False, 'chain'), 1, 624, 82),
    ((4, 130, False, 'chain'), 2, 615, 73),
    ((4, 132, False, 'chain'), 0, 658, 98),
    ((4, 132, False, 'chain'), 1, 670, 110),
    ((4, 132, False, 'chain'), 2, 661, 101),
)

@cache
def extend(C,k,code,switch,second,option):
    key,mode,size,count=BAY[option-499]
    assert key==(k,code,switch,second) and not switch
    boxes,added=edited(C,k,switch,second,code)
    added=list(added)
    W=frozenset(C.leaves[3])&frozenset(C.leaves[5])
    S=frozenset(x for x in W if C.sign(x)==1)
    T=W-S
    assert len(S)==204 and len(T)==114 and all(C.sign(x)==0 for x in T)
    assert code in (130,132) and k==4 and second=="chain"
    sets=tuple(map(frozenset,[(15910,12277),(13158,14733),(12864,2385)]))
    assert all(x.isdisjoint(W) for x in sets)
    for i in range(k if mode>=0 else 0):
        for j in range(k):
            if i==j:continue
            alt=mode==1 or (mode==2 and i==k-1)
            for group,drop,put in zip(sets,("VK","KK KZ LK","IK JZ VV"),("VR","VV XW","IK IZ" if alt else "IW")):
                region=tuple(group if d==i else S if d<j else T if d==j else W for d in range(k))
                boxes=change(boxes,region,drop.split(),put.split())
                added.extend((w,region) for w in put.split())
    if option >= 505:
        Y = frozenset((839,5848,6093,6450,12844,13529))
        V, U = frozenset((15953,14328)), sets[0]
        assert Y.isdisjoint(W | V | U) and V.isdisjoint(W | U)
        for i in (1, 2, 3):
            source = tuple(Y if d == 0 else V if d == i else W for d in range(k))
            target = tuple(Y if d == 0 else U if d == i else W for d in range(k))
            boxes = change(boxes, source, ["HB", "KH", "LH"], [])
            boxes = change(boxes, target, [], ["HB", "XH"])
            added.extend((label, target) for label in ("HB", "XH"))
    assert (len(boxes),len(added))==(size,count)
    comparisons(C,boxes,added,k,switch,134<=code<150)
    return boxes,added

KEEL = (
    (4, 141, True, 'bbbb'),
    (4, 140, True, 'bbbb'),
    (4, 137, False, 'bbbb'),
    (4, 141, False, 'bbbb'),
    (4, 138, False, 'bbbb'),
    (5, 151, True, True),
    (5, 153, False, True),
    (5, 152, True, True),
    (5, 260, False, 2),
    (5, 151, False, True),
    (5, 123, False, True),
    (5, 120, True, True),
    (5, 126, False, 2),
    (5, 122, True, True),
    (5, 256, True, True),
    (6, 151, False, True),
    (6, 151, True, True),
    (6, 260, False, 2),
    (6, 130, True, 'full'),
    (6, 121, True, True),
    (6, 262, False, 2),
    (6, 261, False, 2),
    (6, 121, False, True),
    (6, 124, True, True),
    (6, 263, False, 2),
    (7, 151, False, True),
    (7, 151, True, True),
    (7, 260, False, 2),
    (7, 152, True, True),
    (7, 121, False, True),
    (7, 256, False, True),
    (7, 258, False, True),
)


def substitute(C,n,boxes,moves):
    E,O=prefixes(C)
    @cache
    def even(b):
        return all(a<=E or a<=O for a in b) and sum(a<=O for a in b)%2==0
    @cache
    def internal(a):
        return all(old.hood(x)&a=={x} and old.hood(x).isdisjoint(EXITS) for x in a)
    out=list(boxes)
    # Each bit indexes a product. Symbolic factors of width > 1 are indexed by
    # start and span, and use the parity test from the parent comparison.
    cells=[defaultdict(int) for _ in range(n)]
    symbols=defaultdict(int)
    labels=defaultdict(int)
    live=[]
    for i,(w,b) in enumerate(boxes):
        mask=1<<i
        labels[w]|=mask
        offset=0
        for a in b:
            if type(a)==str:
                if a[0] in 'qs':symbols[offset,span(a)]|=mask
            else:cells[offset][a]|=mask
            offset+=span(a)
        assert offset==n
        if all(type(a)!=str for a in b):live.append(i)
    @cache
    def nearby(w):
        return sum(m for v,m in labels.items() if not separate(w,v))
    @cache
    def separated(j,a):
        return sum(m for d,m in cells[j].items() if disjoint(a,d))
    def conflicts(i,w,b):
        left=nearby(w)&~(1<<i)
        for j,a in enumerate(b):
            left &= ~separated(j,a)
            if not left:return False
        for (j,l),mask in symbols.items():
            if left&mask and even(b[j:j+l]):left &= ~mask
        return bool(left)
    hits=Counter()
    for x,y in moves:
        for j in reversed(range(n)):
            for i in live:
                w,b=out[i]
                a=b[j]
                if x not in a or y in a:continue
                fresh=(a-{x})|{y}
                if not internal(fresh):continue
                new=b[:j]+(fresh,)+b[j+1:]
                if conflicts(i,w,new):continue
                cells[j][a]^=1<<i
                cells[j][fresh]|=1<<i
                separated.cache_clear()
                out[i]=w,new
                hits[x]+=1
    changed=tuple(new for oldrow,new in zip(boxes,out) if oldrow!=new)
    return tuple(out),changed,hits

@cache
def redirected(C,n,switch,second,code,option):
    from cuboids import SUBSTITUTIONS
    assert KEEL[option-728]==(n,code,switch,second)
    boxes = table(C,n,switch,second,code)
    result,changed,hits = substitute(C,n,boxes,SUBSTITUTIONS)
    assert changed and all(hits[x]>0 for x,y in SUBSTITUTIONS)
    comparisons(C,result,changed,n,switch,134<=code<150)
    return result


LIGHTHOUSE = (
    (3,140,True,"bbb"), (3,135,False,"bbb"), (3,140,False,"bbb"),
    (3,141,True,"bbb"), (3,137,False,"bbb"), (3,138,False,"bbb"),
    (3,137,True,"bbb"), (3,141,False,"bbb"), (3,137,True,"abb"),
) + KEEL


def flexible(C,n,switch,second,c,boxes):
    from cuboids import SUBSTITUTIONS as pairs
    E,O=prefixes(C)
    @cache
    def even(b):
        return all(type(a)==frozenset and (a<=E or a<=O) for a in b) and sum(a<=O for a in b)%2==0
    @cache
    def expanded(b):
        return tuple(item for a in b for item in ([a]+[None]*(span(a)-1)))
    @cache
    def internal(a):
        return all(old.hood(x)&a=={x} and old.hood(x).isdisjoint(EXITS) for x in a)
    out=list(boxes)
    cells=[defaultdict(int) for _ in range(n)]
    symbols=defaultdict(int)
    labels=defaultdict(int)
    live=[]
    width=n-1 if 134<=c<150 else boundary_at(n)
    for i,(w,b) in enumerate(boxes):
        mask=1<<i
        labels[w]|=mask
        offset=0
        for a in b:
            if type(a)==str:symbols[offset,a]|=mask
            else:cells[offset][a]|=mask
            offset+=span(a)
        assert offset==n
        if not any(type(a)==str for a in b):continue
        if switch and b[0] in ('r'+str(width),'s'+str(width)):continue
        live.append(i)
    @cache
    def nearby(w):
        return sum(m for v,m in labels.items() if not separate(w,v))
    @cache
    def separated(j,a):
        return sum(m for d,m in cells[j].items() if disjoint(a,d))
    def conflicts(i,w,b):
        left=nearby(w)&~(1<<i)
        full=expanded(b)
        for j,a in enumerate(full):
            if type(a)==frozenset:
                left &= ~separated(j,a)
                if not left:return False
        for (j,s),mask in symbols.items():
            if left&mask and s[0] in 'qs' and even(full[j:j+span(s)]):
                left &= ~mask
        for j,a in enumerate(full):
            if type(a)!=str:continue
            if a[0] in 'pqrs':
                opposite={'p':'q','q':'p','r':'s','s':'r'}[a[0]]+a[1:]
                left &= ~symbols.get((j,opposite),0)
            if a[0] in 'qs':
                cand=left
                while cand:
                    bit=cand&-cand
                    d=expanded(out[bit.bit_length()-1][1])
                    if even(d[j:j+span(a)]):left&=~bit
                    cand-=bit
        return bool(left)
    hits=Counter()
    for x,y in pairs:
        for j in reversed(range(n)):
            for i in live:
                w,b=out[i]
                a=expanded(b)[j]
                if type(a)!=frozenset or x not in a or y in a:continue
                fresh=(a-{x})|{y}
                if not internal(fresh):continue
                t=sum(v is not None for v in expanded(b)[:j])
                assert b[t]==a
                new=b[:t]+(fresh,)+b[t+1:]
                if conflicts(i,w,new):continue
                cells[j][a]^=1<<i
                cells[j][fresh]|=1<<i
                separated.cache_clear()
                out[i]=w,new
                hits[x]+=1
    changed=tuple(new for prev,new in zip(boxes,out) if prev!=new)
    return tuple(out),changed,hits


def symbolic_comparisons(C,boxes,changed):
    E,O=prefixes(C)
    @cache
    def positions(b):
        d={}
        j=0
        for x in b:
            d[j]=x
            j+=span(x)
        return d
    @cache
    def even(b,j,n):
        d=positions(b)
        factors=[d.get(k) for k in range(j,j+n)]
        return all(type(x)==frozenset and (x<=E or x<=O) for x in factors) and sum(x<=O for x in factors)%2==0
    def apart(b,d):
        right=positions(d)
        for j,x in positions(b).items():
            y=right.get(j)
            if type(x)==str:
                if type(y)==str and x[1:]==y[1:] and x[0]+y[0] in ("pq","qp","rs","sr"):
                    return True
                if x[0] in "qs" and even(d,j,span(x)):
                    return True
            elif type(y)==frozenset and disjoint(x,y):
                return True
        return any(type(y)==str and y[0] in "qs" and even(b,j,span(y)) for j,y in right.items())
    for w,b in changed:
        assert boxes.count((w,b))==1
        for u,d in boxes:
            if (w,b)!=(u,d) and not separate(w,u):
                assert apart(b,d), (w,u)


@cache
def illuminated(C,n,switch,second,code,option):
    assert LIGHTHOUSE[option-760]==(n,code,switch,second)
    if n==3:
        parent = table(C,n,switch,second,code)
    else:
        parent = redirected(C,n,switch,second,code,option-41)
    result,changed,hits = flexible(C,n,switch,second,code,parent)
    assert changed
    symbolic_comparisons(C,result,changed)
    return result


def plan(C, n, h, t, original=False, packed=True):
    kind, index = decode(h)
    assert kind in ("0", "1")
    code = getattr(C, "balanced_code", 0)
    chain = 134 <= code < 150
    data = structure(
        t,
        n,
        getattr(C, "balanced_code", 0)
        in (
            113,
            114,
            117,
            118,
            125,
            126,
            127,
            128,
            129,
            155,
            156,
            157,
            158,
            159,
            260,
            261,
            262,
            263,
            273,
            274,
            275,
        ),
        130 <= code <= 133 or 264 <= code <= 266,
        chain,
        code if 160 <= code <= 175 else 0,
    )
    assert data
    switch, second, slots = data
    boxes = (
        generate(C, n, switch, second)
        if original
        else layered(C,n,switch,second,code,C.ocean_code)[0]
        if getattr(C,"ocean_code",None)
        else narrows(C,n,switch,second,code,C.narrows_code)[1]
        if getattr(C,"narrows_code",None)
        else widened(C,n,switch,second,code,C.mast_code)
        if getattr(C,"mast_code",None)
        else illuminated(C,n,switch,second,code,C.lighthouse_code)
        if getattr(C,"lighthouse_code",None)
        else redirected(C,n,switch,second,code,C.keel_code)
        if getattr(C,"keel_code",None)
        else inset(C,n,code,switch,second,C.inlet_code)[0]
        if getattr(C,"inlet_code",None)
        else extend(C,n,code,switch,second,C.bay_code)[0]
        if getattr(C,"bay_code",None)
        else revised(C,n,switch,second,code,C.cove_code)[0]
        if getattr(C,"cove_code",None)
        else table(C, n, switch, second, C.balanced_code)
    )

    @cache
    def build(b, offset):
        x = b[0]
        k = span(x)
        if type(x) != str:
            i = C.rect_atom(x)
        elif x[0] == "*":
            i = C.wild
        else:
            pair, bit = divmod("pqrs".index(x[0]), 2)
            ref = slots[offset, k][2 + pair]
            if type(ref) == tuple and len(ref) == 2:
                assert (
                    switch
                    and offset == 0
                    and k == (n - 1 if chain else boundary_at(n))
                    and pair == 1
                )
                suffix = build(b[1:], k)
                return C.union(
                    C.combine(
                        C.put("unturned" if j else "call", (k, u, bit)),
                        C.put("filter", (suffix, j if 134 <= code < 142 else 2 + j)),
                    )
                    for j, u in enumerate(ref)
                )
            i = (
                C.put("unturned", (k, ref[0], bit))
                if type(ref) == tuple
                else C.put("call", (k, ref, bit))
            )
        if len(b) == 1:
            return i
        return C.combine(i, build(b[1:], offset + k))

    groups = defaultdict(list)

    def emit(w, node):
        groups["*" + (w[::-1] if kind == "1" else w)].append(
            node if index is None else C.trim(node)
        )

    if n < 7 or not packed:
        for w, b in boxes:
            emit(w, build(b, 0))
    else:
        boundary = boundary_at(n)
        for w, left, right in factor(tuple(boxes), boundary):
            suffix = C.union(build(b, boundary) for b in right)
            rest = []
            for a in left:
                if switch and a[0] in ("r" + str(boundary), "s" + str(boundary)):
                    assert len(a) == 1
                    bit = int(a[0][0] == "s")
                    emit(
                        w,
                        C.union(
                            C.combine(
                                C.put("unturned" if j else "call", (boundary, u, bit)),
                                C.put("filter", (suffix, 2 + j)),
                            )
                            for j, u in enumerate(t[3])
                        ),
                    )
                else:
                    rest.append(build(a, 0))
            if rest:
                emit(w, C.combine(C.union(rest), suffix))
    build.cache_clear()
    rows = [(w, C.union(us)) for w, us in groups.items()]
    if index is not None:
        prior = C.union(C.put("unturned", (n - 1, index, j)) for j in (0, 1))
        rows.append(("***", C.combine(prior, C.atom(C.idiso))))
    return rows


# Three relay shapes and twelve larger balanced projections.
RELAY = ((5,2),(6,0),(7,0))
MAST = tuple(
    (8,code,switch,True)
    for code in (121,122,151,152)
    for switch in (False,True)
) + ((9,119,True,"a"),(9,119,True,"b"),(9,119,False,"b"),(10,119,False,"b"))


def final_cover(C,n,parent,final,internal,apart,swaps=None):
    # Validate the final configuration from scratch for each altered row.
    # Position masks are immutable during this test.
    E,O=prefixes(C)
    whole=(1<<len(final))-1
    slots=[defaultdict(int) for _ in range(n)]
    calls=defaultdict(int)
    byword=defaultdict(int)
    even=[0]*n
    odd=[0]*n
    changes=[]
    edits=dict(swaps) if swaps else {16388:16046,8601:6494,1321:15685}
    for i,((u,b),(w,d)) in enumerate(zip(parent,final,strict=True)):
        assert u==w
        bit=1<<i
        byword[w]|=bit
        j=0
        for x,y in zip(b,d,strict=True):
            if type(y)==str:
                assert y==x
                calls[j,y]|=bit
            else:
                assert type(x)==type(y)==frozenset and len(x)==len(y)
                if x!=y:
                    assert x-y==edits.keys() and y-x==set(edits.values())
                    assert internal(y)
                slots[j][y]|=bit
                if y<=E:even[j]|=bit
                if y<=O:odd[j]|=bit
            j+=span(y)
        assert j==n
        if b!=d:changes.append(i)
    assert changes
    @cache
    def parity_mask(start,length):
        a,b=whole,0
        for j in range(start,start+length):
            a,b=(a&even[j])|(b&odd[j]),(a&odd[j])|(b&even[j])
        return a
    @cache
    def fixed(j,x):
        return sum(bits for y,bits in slots[j].items() if apart(x,y))
    @cache
    def private(w):
        return sum(bits for u,bits in byword.items() if separate(w,u))
    @cache
    def symbols(j,x):
        if x[0]=="*":return 0
        dual={"p":"q","q":"p","r":"s","s":"r"}[x[0]]+x[1:]
        m=calls.get((j,dual),0)
        if x[0] in "qs":m|=parity_mask(j,span(x))
        return m
    for i in changes:
        w,d=final[i]
        covered=private(w)|(1<<i)
        j=0
        for x in d:
            covered|=symbols(j,x) if type(x)==str else fixed(j,x)
            j+=span(x)
        bit=1<<i
        for (j,x),value in calls.items():
            if x[0] in "qs" and parity_mask(j,span(x))&bit:covered|=value
        assert covered==whole,(n,i,w,(whole^covered).bit_count())
    return len(changes)


def checked_batch(C,n,rows,switch,relay=False):
    result,hits=batch(C,n,switch,rows,relay)
    assert hits>0
    if switch:
        start=1 if relay else 0
        width=n-3 if relay else boundary_at(n)
        fixed=("r"+str(width),"s"+str(width))
        for (w,b),(v,d) in zip(rows,result,strict=True):
            if b[start] in fixed:assert b==d
    if relay:
        assert all(b[0]==d[0] for (_,b),(_,d) in zip(rows,result,strict=True))
    @cache
    def internal(a):
        return a and all(old.hood(x)&a=={x} and old.hood(x).isdisjoint(EXITS) for x in a)
    final_cover(C,n,rows,result,internal,disjoint)
    return result


@cache
def widened(C,n,switch,second,code,option):
    assert MAST[option-804]==(n,code,switch,second)
    boxes=table(C,n,switch,second,code) if n==8 else generate(C,n,switch,second)
    return checked_batch(C,n,boxes,switch)


def batch(C,n,switch,boxes,relay=False,swaps=None,chain=False):
    from cuboids import SUBSTITUTIONS
    pairs=swaps or SUBSTITUTIONS
    E,O=prefixes(C)
    @cache
    def parity(a):
        if type(a)!=frozenset:return -1
        return 0 if a<=E else 1 if a<=O else -1
    @cache
    def even(seq):
        return all(parity(a)>=0 for a in seq) and sum(parity(a) for a in seq)%2==0
    @cache
    def full(seq):
        return tuple(t for a in seq for t in ([a]+[None]*(span(a)-1)))
    @cache
    def internal(a):
        return all(old.hood(x)&a=={x} and old.hood(x).isdisjoint(EXITS) for x in a)
    out=list(boxes)
    cells=[defaultdict(int) for j in range(n)]
    syms=defaultdict(int)
    label=defaultdict(int)
    width=n-3 if relay else n-1 if chain else boundary_at(n)
    skip={'r'+str(width),'s'+str(width)} if switch else set()
    edits=[[] for j in range(n)]
    src,dst=map(frozenset,zip(*pairs))
    for i,(w,b) in enumerate(boxes):
        bit=1<<i
        label[w]|=bit
        j=0
        for ix,a in enumerate(b):
            if type(a)==str:syms[j,a]|=bit
            else:
                cells[j][a]|=bit
                if (not relay or j>0) and b[1 if relay else 0] not in skip and src<=a and dst.isdisjoint(a):edits[j].append((i,ix))
            j+=span(a)
        assert j==n
    @cache
    def near(w):
        return sum(m for v,m in label.items() if not separate(w,v))
    @cache
    def apart(j,a):
        return sum(m for v,m in cells[j].items() if disjoint(a,v))
    @cache
    def positive(j,l):
        e=(1<<len(out))-1;o=0
        for t in range(j,j+l):
            even0=sum(m for a,m in cells[t].items() if parity(a)==0)
            odd=sum(m for a,m in cells[t].items() if parity(a)==1)
            e,o=(e&even0)|(o&odd),(e&odd)|(o&even0)
        return e
    def conflict(i,w,b):
        left=near(w)&~(1<<i)
        expanded=full(b)
        for j,a in enumerate(expanded):
            if type(a)==frozenset:left&=~apart(j,a)
            elif type(a)==str:
                if a[0] in 'pqrs':
                    y='qpsr'['pqrs'.index(a[0])]+a[1:]
                    left&=~syms.get((j,y),0)
                if a[0] in 'qs':
                    left&=~positive(j,span(a))
            if not left:return False
        for (j,a),mask in syms.items():
            if left&mask and a[0] in 'qs' and even(expanded[j:j+span(a)]):
                left&=~mask
        return bool(left)
    hits=0
    for j in reversed(range(n)):
        changed=[]
        for i,t in edits[j]:
            w,b=out[i]
            oldset=b[t]
            fresh=(oldset-src)|dst
            if not internal(fresh):continue
            trial=b[:t]+(fresh,)+b[t+1:]
            if not conflict(i,w,trial):changed.append((i,w,trial,oldset,fresh))
        for i,w,b,a,d in changed:
            out[i]=w,b
            cells[j][a]^=1<<i
            cells[j][d]|=1<<i
        hits+=len(changed)
        apart.cache_clear();positive.cache_clear()
    return tuple(out),hits



def relay_shape(k):
    assert 5<=k<=7
    left='a'
    for _ in range(3 if k==5 else k-4):
        left=(left,'b',0,-1 if k==5 else 1,-1)
    if k==5:return left
    return (left,('b','a',0,1,-1),0,(1,1),-1)
def relay_slots(k,t):
    result={}
    def visit(f,d,j):
        if type(f)==str:return f==d
        if type(d)!=tuple or len(d)!=5 or d[4]!=-1:return False
        n=size(f[0])
        if (j,n) in result:return False
        result[j,n]=d
        for a,b in zip(f[2:4],d[2:4]):
            if a==-1:
                if b!=-1:return False
            elif type(a)==tuple:
                if type(b)!=tuple or len(b)!=2:return False
            elif b==-1 or (type(b)==tuple and len(b)!=1):return False
        return visit(f[0],d[0],j) and visit(f[1],d[1],j+n)
    if visit(relay_shape(k),t,1):return result
@cache
def relay(C,k,code):
    loc=copy(C)
    loc.atom=lambda i:frozenset(loc.leaves[i])
    loc.free_span=lambda n:'*'+str(n)
    def union(parts):
        parts=list(parts)
        if type(parts[0])==frozenset:return tuple((p,) for p in parts)
        return tuple(q for part in parts for q in part)
    loc.union=union
    def put(op,args):
        if op=='filter':return args[0] if args[1]==0 else ()
        assert op in ('call','unturned')
        n,j,b=args
        return 'pqrs'[2*j+b]+str(n)
    loc.put=put
    def rows(x):return ((x,),) if type(x) in (str,frozenset) else x
    loc.combine=lambda x,y:tuple(a+b for a in rows(x) for b in rows(y))
    doc=dict(C.doc,inner=[[y+x+z for x,y,z in C.doc['inner'][0]]])
    data=prepare(doc,loc,C.transferred,code)(relay_shape(k),False)
    return tuple((w[2],(frozenset(C.leaves[a]),)+b)
        for a,w,((_,_,group),) in zip(C.first,C.doc['inner'][0],data,strict=True)
        for b in rows(group))
@cache
def processed(C,k,base,mode):
    orig=relay(C,k,base)
    if mode==0:return orig
    return checked_batch(C,k,orig,k!=5,True)


def relay_plan(C,k,h,t,base,mode):
    data=relay_slots(k,t)
    assert data
    kind,index=decode(h)
    assert kind=='d'
    @cache
    def build(b,j):
        x=b[0];n=span(x)
        if type(x)!=str:node=C.rect_atom(x)
        elif x[0]=='*':node=C.wild
        else:
            pair,bit=divmod('pqrs'.index(x[0]),2)
            ref=data[j,n][2+pair]
            if type(ref)==tuple and len(ref)==2:
                assert k!=5 and j==1 and n==k-3 and pair==1
                suffix=build(b[1:],j+n)
                return C.union(C.combine(C.put('unturned' if m else 'call',(n,y,bit)),C.put('filter',(suffix,m))) for m,y in enumerate(ref))
            node=C.put('unturned',(n,ref[0],bit)) if type(ref)==tuple else C.put('call',(n,ref,bit))
        return node if len(b)==1 else C.combine(node,build(b[1:],j+n))
    groups=defaultdict(list)
    for w,b in processed(C,k,base,mode):
        groups[w].append(build(b,0))
    rows=[('**'+w,C.union(group)) for w,group in groups.items()]
    if index==None:return rows
    prior=C.union(C.put('unturned',(k-1,index,b)) for b in (0,1))
    return [(w,C.trim(i)) for w,i in rows]+[('***',C.combine(prior,C.atom(C.idiso)))]


@cache
def narrows(C,n,switch,second,code,option):
    from rectangles import NARROWS,NARROWS_EXTRA
    mode,idx=divmod(option-869,41)
    assert 0<=mode<=3 and LIGHTHOUSE[idx]==(n,code,switch,second)
    base=table(C,n,switch,second,code) if mode<3 else illuminated(C,n,switch,second,code,760+idx)
    swaps=NARROWS[mode] if mode<3 else NARROWS_EXTRA
    return public_step(C,n,switch,base,swaps,134<=code<150)


def public_step(C,n,switch,base,swaps,chain):
    out,hits=batch(C,n,switch,base,swaps=swaps,chain=chain)
    if hits:
        if switch:
            width=n-1 if chain else boundary_at(n)
            for (_,b),(_,d) in zip(base,out,strict=True):
                if b[0] in ("r"+str(width),"s"+str(width)):assert b==d
        @cache
        def internal(a):
            return a and all(old.hood(x)&a=={x} and old.hood(x).isdisjoint(EXITS) for x in a)
        final_cover(C,n,base,out,internal,disjoint,swaps)
    else:
        assert out==tuple(base)
    return base,out,swaps


# B and A favor different targets. They can be used in different factors.
def sequence(n,base):
    if (n,base) in BAG_PARENTS:
        return "BAG"
    return "BG"


@cache
def layered(C,n,switch,second,code,option):
    from cuboids import SUBSTITUTIONS
    from rectangles import NARROWS,NARROWS_EXTRA
    assert 1033<=option<=1073 and LIGHTHOUSE[option-1033]==(n,code,switch,second)
    groups={"A":SUBSTITUTIONS,"B":NARROWS[0],"G":NARROWS_EXTRA}
    rows=tuple(table(C,n,switch,second,code))
    checks=[]
    for name in sequence(n,code):
        step=public_step(C,n,switch,rows,groups[name],134<=code<150)
        checks.append(step)
        rows=step[1]
    return rows,tuple(checks)

BAG_PARENTS = frozenset([(3, 137), (3, 140), (3, 141), (4, 140), (4, 141), (6, 121), (6, 130)])
