"""Cut edited rectangles out of width-two public products, then recheck the entire family."""
from functools import cache
from itertools import combinations

from custom_graph import old, align
from reduced import EXITS


def repack(C, choice, free=False, swap=False):
    public = C.leaves
    terms = [
        (w, tuple(frozenset(public[i]) if i >= 0 else None for i in pair))
        for w, pair in C.expanded
    ]

    def apply(q, vs, ss, before, after):
        nonlocal terms
        if not ss:
            return
        vs = frozenset(vs)
        ss = frozenset(ss)
        assert not (vs | ss) & EXITS
        assert not (ss if q == 0 else vs) & C.iso

        def pair(a, b):
            return (a, b) if q == 0 else (b, a)

        keep = []
        removed = {w: 0 for w in before}
        for w, ab in terms:
            a, b = pair(*ab)
            if (
                w not in removed
                or a is None
                or b is None
                or a.isdisjoint(vs)
                or b.isdisjoint(ss)
            ):
                keep.append((w, ab))
                continue
            removed[w] += len(a & vs) * len(b & ss)
            if a - vs:
                keep.append((w, pair(a - vs, b)))
            if b - ss:
                keep.append((w, pair(a & vs, b - ss)))
        assert all(n == len(vs) * len(ss) for n in removed.values()), (
            q,
            removed,
            vs,
            len(ss),
        )
        terms = keep + [(w, pair(vs, ss)) for w in after]

    for q, kind, slice_group in choice:
        assert q in (0, 1)
        if kind == "a":
            apply(q, [15953, 14328], slice_group, ["HR"], ["HG"])
            apply(q, [15910, 12277], slice_group, ["VJ"], ["VT", "VI"])
        elif kind in ("s", "f"):
            apply(q, [15953, 14328], slice_group, ["HR"], ["GH"] if kind == "s" else [])
            apply(
                q,
                [15910, 12277],
                slice_group,
                ["VJ", "XV"],
                ["HY", "VW", "TV", "IV"] if kind == "s" else ["VB", "*V"],
            )
            apply(q, [16204, 10219], slice_group, ["IH"], [])
        elif kind == "d":
            apply(q, [14733, 13158], slice_group, ["KZ", "XR"], ["XW"])
            apply(q, [2385, 12864], slice_group, ["IR", "JZ"], ["IW"])
        else:
            raise ValueError(kind)

    if free:
        count = 0
        for words, a, b in independent(terms):
            b = b - C.iso
            if not b:
                continue
            assert words == ("BB", "HR", "IH", "VJ", "XV")
            count += len(a) * len(b)
            apply(0, a, b, words, ["**"])
        assert count == 92

    if swap:
        count = 0
        for words, a, b in independent(terms, True):
            b = b - C.iso
            if not b:
                continue
            count += len(a) * len(b)
            apply(0, a, b, ["IH", "XV"], ["KV", "JH"])
        assert count == 29, count

    @cache
    def apart(a, b):
        return (
            a is not None
            and b is not None
            and all(old.hood(x).isdisjoint(b) for x in a)
        )

    for a in {a for w, ab in terms for a in ab if a is not None}:
        assert a and all(
            old.hood(x) & a == {x} and old.hood(x).isdisjoint(EXITS) for x in a
        )
    for (w, p), (u, r) in combinations(terms, 2):
        if not any(a + b in old.full for a, b in zip(w, u)):
            assert any(apart(a, b) for a, b in zip(p, r)), (
                w,
                u,
                [None if x is None else len(x) for x in p],
                [None if x is None else len(x) for x in r],
            )
    return terms


def choices(C, branch):
    assert branch in range(23, 26)
    words = {w: set(C.leaves[i]) for i, w in C.short}
    pool = (words["HK"] & words["VJ"] & words["XV"]) - C.iso
    assert len(pool) == 288

    def signs(v):
        out = []
        for i in range(4):
            out.append(C.sign(v))
            v = align(v)
        return tuple(out)

    out = []
    for q in (0, 1):
        data = pool | (C.iso if q else set())
        for kind in ["a", "d", "ad"][branch - 23]:
            selected = set()
            for v in data:
                a, b, c, d = signs(v)
                if d == 1 and (a == 1 if kind == "a" else b == 1) and min(a, b, c) >= 0:
                    selected.add(v)
            out.append((q, kind, selected))
    return out


def independent(terms, swap=False):
    from collections import defaultdict, Counter

    def group(q):
        live = set().union(*(p[q] for _, p in terms if p[q] is not None))
        W = {
            v: sum(
                1 << i
                for i, (_, p) in enumerate(terms)
                if p[q] is not None and v in p[q]
            )
            for v in live
        }
        wild = sum(1 << i for i, (_, p) in enumerate(terms) if p[q] is None)
        classes = defaultdict(set)
        for v in live:
            near = wild
            for y in old.hood(v) & live - {v}:
                near |= W[y]
            classes[W[v], near].add(v)
        return classes

    a, b = group(0), group(1)
    result = []
    for (x, nx), left in a.items():
        for (y, ny), right in b.items():
            guards = (x & ny) | (nx & y) | (nx & ny)
            if not x & y or (guards and not swap):
                continue
            labels = tuple(
                sorted(w for i, (w, p) in enumerate(terms) if (x & y) >> i & 1)
            )
            if swap:
                if set(labels) not in ({"BB", "IH", "XV"}, {"BB", "IH", "XV", "VJ"}):
                    continue
                if any(
                    not any(a + b in old.full for a, b in zip(w, u))
                    for i, (w, _) in enumerate(terms)
                    if guards >> i & 1
                    for u in ("KV", "JH")
                ):
                    continue
            result.append((labels, frozenset(left), frozenset(right)))
    return result


def joint(C, branch, style):
    out = []
    for q, kind, ss in choices(C, branch):
        if q == 1 and kind == "a" and style is not None:
            out.append((q, style, ss & C.iso))
            ss = ss - C.iso
        out.append((q, kind, ss))
    return out


def expanded(C, index):
    if index <= 25:
        return repack(C, choices(C, index))
    swap = index >= 37
    if swap:
        index = (28, 33, 36, 26, 31)[index - 37]
    base, style, free = alternatives[index - 26]
    return repack(C, joint(C, base, style), free, swap)


alternatives = [
    (base, style, free)
    for base in (23, 25)
    for style in (None, "s", "f")
    for free in (False, True)
    if free or style
] + [(24, None, True)]
assert len(alternatives) == 11
