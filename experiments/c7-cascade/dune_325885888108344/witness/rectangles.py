"""Expand a two-block recursive prefix into physical products and call rows."""
from custom_graph import old, align
from itertools import combinations
from functools import cache
from projection import prepare
from copy import copy
from collections import Counter
from custom_graph import SPECIAL, EXTRA


def rectangles(C):
    loc = copy(C)
    loc.atom = lambda i: frozenset(loc.leaves[i])

    def union(parts):
        parts = list(parts)
        if type(parts[0]) == frozenset:
            return frozenset().union(*parts)
        return tuple(q for group in parts for q in group)

    loc.union = union
    loc.put = lambda op, args: (
        "pqrs"[2 * args[1] + args[2]] if args[0] == 1 else "PQRS"[2 * args[1] + args[2]]
    )
    loc.wild = "*"
    loc.combine = lambda left, right: ((left, right),)
    root = (("b", "b", 0, 1, -1), "a", 0, 1, -1)
    raw = prepare(loc.doc, loc)(root, True)
    rows = [
        (u + y + z, node)
        for (_, y, z), group in zip(loc.doc["inner"][0], raw, strict=True)
        for sym, u, node in group
    ]
    rects = []
    outer = []
    for w, group in rows:
        if isinstance(group, str):
            outer.append((w, group))
        else:
            for a, b in group:
                assert isinstance(b, frozenset)
                rects.append((w, a, b))
    return rects, outer


def prefixes(C):
    return set(map(align, C.doc["seed"]["N"])), set(
        map(align, C.doc["seed"]["A"] + C.doc["seed"]["D"])
    )


@cache
def separate(w, u):
    return any(a + b in old.full for a, b in zip(w, u))


def redistribute(rs, code):
    # Every donor is read from the original expansion, before any deletion.
    drop = set()
    add = []

    def copy(source, *targets):
        products = [(a, b) for w, a, b in rs if w == source]
        assert products
        add.extend((t, a, b) for t in targets for a, b in products)

    if code in (243, 245, 247, 248, 249):
        drop.update(("HKK", "VLT", "HKL"))
        copy("HKZ", "HKK")
        copy("TGH", "HKK")
        copy("VLT", "VTT")
        if code in (247, 248):
            copy("HKL", "HGT", "HRG")
        else:
            drop.add("HLG")
            if code == 249:
                copy("HKL", "HGK", "HTG", "HGL")
            else:
                copy("HKL", "HGX", "HTG")
    if code in (244, 245, 246, 248, 249):
        drop.update(("TVV", "THI", "THY", "TVZ"))
        copy("TKK", "TVV")
        copy("VLT", "THI")
        copy("VIZ" if code == 246 else "TGH", "THI")
        copy("TVZ" if code == 246 else "TTV", "TVL")
    assert drop <= {w for w, a, b in rs}
    return [(w, a, b) for w, a, b in rs if w not in drop] + add


PAIR_SHIFTS = (
    (244, "TGH"),
    (244, "VIZ"),
    (246, "VIZ"),
    (245, "TGH"),
    (245, "VIZ"),
    (248, "TGH"),
    (248, "VIZ"),
    (249, "TGH"),
    (249, "VIZ"),
)


def shift(rs, base, donor):
    expanded = redistribute(rs, base)
    drop = {"TKH", "THT", "TVG", "THI"}
    assert drop <= {w for w, a, b in expanded}
    result = [(w, a, b) for w, a, b in expanded if w not in drop]
    for source, label, target in [
        (expanded, "TKH", "TRH"),
        (rs, "HKL", "TVR"),
        (rs, "VLT", "THJ"),
        (expanded, donor, "THI"),
    ]:
        products = [(target, a, b) for w, a, b in source if w == label]
        assert products
        result += products
    return result


PAIR_COPIES=(
("VIK VIL VLT HLG","HKK:VIR TVR:HLR VLT:VJL"),
("HKK VLT HLG HKL","HKK:HRR TVR:HLR VLT:VTL TVR:HGL"),
)
PAIR_OPTIONS=tuple((b,m) for b in range(301,304) for m in range(2))


def transfer(products, recipe):
    removed,moves=recipe
    drop=set(removed.split())
    assert drop<={r[0] for r in products}
    output=[r for r in products if r[0] not in drop]
    for move in moves.split():
        src,dst=move.split(":")
        items=[(dst,*r[1:]) for r in products if r[0]==src]
        assert items
        output.extend(items)
    return tuple(output)


def expand(C, code):
    from reduced import EXITS

    rs, outer = rectangles(C)
    even, odd = prefixes(C)
    common = frozenset(C.leaves[3]) & frozenset(C.leaves[5])
    assert len(common) == 318
    supplement=None
    if code>=453:
        code=(430,432)[code-453]
        supplement=('VIK VIL HRR HLR VTL HGL ILH IKH', 'IKH:IXH HRR:HKK HKZ:VIK HGL:HLK VTL:VJL HGL:HKL THI:VIR HGL:VIR')
    recipe=None
    if code>=429:
        code,mode=PAIR_OPTIONS[code-429]
        recipe=PAIR_COPIES[mode]
    donor = None
    if 301 <= code <= 309:
        code, donor = PAIR_SHIFTS[code - 301]
    joint = code if 243 <= code <= 249 else None
    if joint:
        code = 74 if joint == 246 else 69
    assert 60 <= code <= 76
    variant = code
    if code >= 69:
        code = 67 + (code - 69) % 2
    slices = common
    if code >= 65:
        slices = frozenset(v for v in common if C.sign(v) == 1)
        assert len(slices) == 204
        code -= 4
    uu = frozenset([15910, 12277])
    vv = frozenset([15953, 14328])
    assert not (slices & (uu | vv))

    def change(axis, source, removed, added):
        nonlocal rs
        x, y = (source, slices) if not axis else (slices, source)
        left = Counter({w: len(x) * len(y) for w in removed})
        out = []
        for w, a, b in rs:
            if w not in removed or isinstance(a, str) or not a & x or not b & y:
                out.append((w, a, b))
                continue
            left[w] -= len(a & x) * len(b & y)
            if a - x:
                out.append((w, a - x, b))
            if b - y:
                out.append((w, a & x, b - y))
        assert not any(left.values()), left
        rs = out + [(w, x, y) for w in added]

    if code in (61, 63, 64):
        change(0, uu, [], ["THT", "TLH"])
        change(0, vv, ["THJ", "TLV", "TVK"], ["THI", "TVG"])
    if code in (62, 63):
        change(1, uu, [], ["HTZ", "THY", "TVZ"])
        change(1, vv, ["HKZ", "THJ", "VJZ"], ["HGZ", "VIZ"])
    if code == 64:
        change(1, uu, [], ["HLZ", "THY", "TVZ"])
        change(1, vv, ["THJ", "VJZ"], ["VIZ"])

    if variant >= 69:
        if variant not in (73, 74):
            change(1, uu, ["TLV"], ["TTV"])
            change(1, vv, ["TKH"], ["TGH"])
        if variant in (69, 70, 73, 74):
            change(0, uu, ["VBY", "VJZ"], ["VBI", "VIL", "VLT"])
            change(0, vv, ["HKZ", "HLK"], ["HLG", "HKL"])
        if variant in (71, 72):
            change(0, uu, ["VBY", "VJZ"], ["VBI", "VIL", "VTL"])
            change(0, vv, ["HKZ"], ["HGL"])

    if joint:
        rs = shift(rs, joint, donor) if donor else redistribute(rs, joint)
    if recipe is not None:
        used=set(recipe[0].split())|{t.split(":")[0] for t in recipe[1].split()}
        assert used.isdisjoint(w for w,s in outer)
        rs=transfer(rs,recipe)
    if supplement:
        all_rows=transfer(tuple(rs)+tuple(outer),supplement)
        rs=[r for r in all_rows if len(r)==3]
        outer=[r for r in all_rows if len(r)==2]

    @cache
    def internal(a):
        return bool(a) and all(
            old.hood(v) & a == {v} and old.hood(v).isdisjoint(EXITS) for v in a
        )

    @cache
    def apart(a, b):
        if isinstance(a, str):
            if isinstance(b, str):
                return a + b in EXTRA
            return a in "qs" and b <= even
        if isinstance(b, str):
            return apart(b, a)
        return all(old.hood(v).isdisjoint(b) for v in a)

    for w, a, b in rs:
        assert internal(b) and (a in "*pqrs" if isinstance(a, str) else internal(a))
        for u, sym in outer:
            if not separate(w, u):
                assert (
                    sym in "QS"
                    and not isinstance(a, str)
                    and ((a <= even and b <= even) or (a <= odd and b <= odd))
                ), (w, u, sym)
    for (w, a, b), (u, c, d) in combinations(rs, 2):
        if not separate(w, u):
            assert apart(a, c) or apart(b, d), (w, u, len(a), len(b), len(c), len(d))
    for (w, s), (u, t) in combinations(outer, 2):
        assert separate(w, u) or s.lower() + t.lower() in EXTRA
    return tuple(rs), tuple(outer)


def plan(C, t):
    assert len(t) == 5 and len(t[0]) == 5 and t[0][:2] == ("b", "b")
    for root in (t, t[0]):
        assert root[4] == -1
        for j in root[2:4]:
            if isinstance(j, tuple):
                assert len(j) == 1
                j = j[0]
            assert type(j) == int and j >= 0

    def symbol(root, k, label):
        if label == "*":
            return C.wild
        pos = "pqrs".index(label.lower())
        call = root[2 + pos // 2]
        if isinstance(call, tuple):
            return C.put("unturned", (k, call[0], pos % 2))
        return C.put("call", (k, call, pos % 2))

    rows, outer = C.rect_table()
    out = []
    for w, a, b in rows:
        left = symbol(t[0], 1, a) if isinstance(a, str) else C.rect_atom(a)
        out.append((w, C.combine(left, C.rect_atom(b))))
    for w, a in outer:
        out.append((w, symbol(t, 2, a)))
    return out
