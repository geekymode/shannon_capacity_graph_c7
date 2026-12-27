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


def exchange(C, k, code):
    base, remove, add = {
        250: (79, "VIK VIL VLT HLG", "HKZ:VIK TGH:VIK HKL:HLK VLT:VJL HKL:VIR"),
        251: (79, "HKK VLT HLG HKL", "HKZ:HKK TGH:HKR VLT:VTT HKL:HGR HKL:HTG HKL:HGL"),
        252: (79, "HKK VIL VLT HLG", "HKZ:HKK TGH:HKK HKL:HXR VLT:VJL"),
        253: (80, "VIK TTV TGH", "HKZ:VIK TGH:TRH TTV:TLV HKL:VIR"),
        254: (80, "VIK VIL VLT HLG", "HKZ:VIK HKL:HLK VLT:VJL HKL:VIR"),
        255: (79, "HKK VLT HLG HKL", "HKZ:HKK TGH:HKK VLT:VTT HKL:HGX HKL:HTG"),
    }[code]
    source = changed(C, k, base)
    drop = set(remove.split())
    assert drop <= {w for w, b in source}
    result = [(w, b) for w, b in source if w not in drop]
    for pair in add.split():
        left, right = pair.split(":")
        terms = [(right, b) for w, b in source if w == left]
        assert terms
        result.extend(terms)
    return tuple(result)


TRANSFERS = (
    (250, 0),
    (250, 1),
    (250, 2),
    (250, 4),
    (250, 5),
    (251, 2),
    (251, 3),
    (252, 0),
    (252, 1),
    (252, 2),
    (252, 4),
    (252, 5),
    (253, 2),
)


WIDE_COPIES=(
("IHJ IVK IHB VJL VIR","HLK:IHB VIV:IVR VIV:IHJ TLV:IVR TLV:IHJ TXH:VIK TXH:VLL TXH:VIL"),
("TLK TKK ILH IKH TTV TGH","IKH:IXH TKK:TRR TLK:TLR HKR:TRH TTV:TLV"),
("IIV IHJ IVK IHB","HLK:IHB VIV:IVK VIV:IHJ TLV:IVK TLV:IHJ TKK:IIV TXH:IHB"),
)
WIDE_OPTIONS=((289,0),(293,1),(294,1),(296,2))

LAGOON_COPIES=(('IHB IVK IHJ IIV', 'GKV:IHB GKH:IVK GKH:IHJ TLK:IIV'), ('GLV ILH TLH TLV', 'VJZ:JLH VIV:*LH TLV:*LV HKZ:RLV TTV:ILH TTV:GLV TXH:ILH TXH:GLV'), ('TLK TKK TKV TRH TLH TLV', 'TRH:TXH IIV:TRR IIV:TLK TKV:TRV TKV:TLV'))

# Public width, original option, number of products, number of substitutions.
JETTY = (
    (3, 79, 316, 69), (3, 250, 323, 69), (3, 253, 314, 69),
    (4, 250, 815, 261), (4, 253, 798, 261),
    (5, 282, 2201, 885), (5, 284, 2200, 885), (5, 438, 2808, 2751),
)
SUBSTITUTIONS = ((16388, 16046), (8601, 6494), (1321, 15685))


def redirect(C, k, code):
    if code>=861:
        from rectangles import NARROWS_EXTRA
        swaps=NARROWS_EXTRA
        base=705+code-861
        width,_,size,_=JETTY[code-861]
        count=(36,36,36,122,122,400,400,1356)[code-861]
    else:
        swaps=SUBSTITUTIONS
        width, base, size, count = JETTY[code-705]
    assert k == width
    rows = list(changed(C,k,base))
    assert len(rows) == size
    internal, apart = comparisons(C)

    @cache
    def others(w):
        return [j for j,(v,_) in enumerate(rows) if not separate(w,v)]

    moved = 0
    for source, target in swaps:
        for axis in range(-1,-k-1,-1):
            for i,(w,b) in enumerate(rows):
                if len(b) < -axis:
                    continue
                a = b[axis]
                if isinstance(a,str) or source not in a or target in a:
                    continue
                fresh = (a - {source}) | {target}
                if not internal(fresh):
                    continue
                factors = list(b)
                factors[axis] = fresh
                candidate = tuple(factors)
                if all(i == j or apart(candidate,rows[j][1]) for j in others(w)):
                    rows[i] = w,candidate
                    moved += 1
    assert moved == count
    return tuple(rows)


def changed(C, k, code):
    if code >= 705:
        return redirect(C,k,code)
    if code>=439:
        from rectangles import transfer
        assert code<443 and k in (3,4,5)
        rows=changed(C,k,438)
        for j in ((0,),(1,),(2,),(0,1))[code-439]:
            rows=transfer(rows,LAGOON_COPIES[j])
        return rows
    if code>=435:
        from rectangles import transfer
        base,mode=WIDE_OPTIONS[code-435]
        return transfer(changed(C,k,base), WIDE_COPIES[mode])
    if code >= 288:
        assert k in (3, 4, 5) and code < 288 + len(TRANSFERS)
        base, mode = TRANSFERS[code - 288]
        return shift(C, k, base + 32 if k == 5 else base, mode)
    if code >= 276:
        assert k == 5 and code < 288
        code = code - 276 + 77 if code < 282 else code - 282 + 250
    if code in range(250, 256):
        return exchange(C, k, code)
    assert k in (3, 4, 5) and 77 <= code <= 82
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


def comparisons(C):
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

    return internal, apart


def validate(C, k, boxes):
    internal, apart = comparisons(C)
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


def shift(C, k, base, mode):
    first = ("TLK TKH TLV TLH", "THJ:TXH TKK:TLK THB:TKH THB:TLH TKV:TLV VJL:TXH")
    second = ("TKH TLV TLH", "THJ:TRH VJZ:TLH THB:TRH VIV:TLH HIV:TLV VJL:TXH")
    third = ("IHJ IVK IHB", "GKV:IHB GKH:IVR GKH:IHJ")
    fourth = ("VTT HGR HTG", "HGL:HRR HGL:HLK VTT:VTL")
    source = changed(C, k, base)
    rules = ((first,), (second,), (third,), (fourth,), (first, third), (second, third))[
        mode
    ]
    drop = {w for a, b in rules for w in a.split()}
    assert drop <= {w for w, b in source}
    keep = [(w, b) for w, b in source if w not in drop]
    for _, moves in rules:
        for item in moves.split():
            donor, target = item.split(":")
            copies = [(target, b) for w, b in source if w == donor]
            assert copies
            keep.extend(copies)
    return tuple(keep)
