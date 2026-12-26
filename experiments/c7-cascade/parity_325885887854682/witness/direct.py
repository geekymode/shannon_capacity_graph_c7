from rectangles import prepare, copy, cache, old
from cuboids import validate
from reduced import decode
from itertools import combinations
from collections import Counter


def shape(k):
    return "b" if k == 1 else (shape(k - 1), "b", 0, 1, -1)


def generate(C, switch, k, branch):
    first = "a" if k == 3 else ("a", "b", 0, 1, -1)
    loc = copy(C)
    loc.atom = lambda i: frozenset(loc.leaves[i])

    def union(parts):
        parts = list(parts)
        if isinstance(parts[0], frozenset):
            return frozenset().union(*parts)
        return tuple(q for group in parts for q in group)

    loc.union = union
    loc.put = (
        lambda op, args: (args[0] if args[1] == 0 else frozenset())
        if op == "filter"
        else "pqrs"[2 * args[1] + args[2]]
    )
    loc.wild = "*"

    def combine(a, b):
        if not b:
            return ()
        if type(a) in (str, frozenset):
            a = ((a,),)
        assert isinstance(b, frozenset)
        return tuple(x + (b,) for x in a)

    loc.combine = combine
    raw = prepare(loc.doc, loc, branch=branch)(
        ((first, "b", 0, 1, -1), "b", 0, ((1, 1) if switch else 1), -1), False
    )
    boxes = []
    for (_, y, z), group in zip(loc.doc["inner"][0], raw, strict=True):
        for _, x, node in group:
            for box in ((node,),) if isinstance(node, str) else node:
                assert len(box) == k or type(box[0]) == str
                boxes.append((x + y + z, box))
    return boxes


@cache
def table(C, code, switch):
    assert code in range(83, 107)
    variant = code
    if variant >= 95:
        code = 83 + (variant - 95) % 12
    k = 3 if code < 87 else 4
    boxes = generate(C, switch, k, 2 if code >= 91 else 0)
    S = frozenset(C.leaves[3]) & frozenset(C.leaves[5])
    assert len(S) == 318
    if (code - 83) % 4 < 2:
        S = frozenset(v for v in S if C.sign(v) == 1)
        assert len(S) == 204
    U = frozenset((15910, 12277))
    V = frozenset((15953, 14328))
    assert S.isdisjoint(U | V)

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

    if variant < 95:
        for axis in range(k):
            if code % 2:
                change(axis, U, ["*LV", "*VK"], ["*HY", "*TV", "*VW"])
            else:
                change(axis, U, ["*LV"], ["*HY", "*TV", "*VZ"])
            change(axis, V, ["*HJ", "*KH"], ["*GH"])
    else:
        A = frozenset((14733, 13158))
        B = frozenset((2385, 12864))
        assert S.isdisjoint(A | B)
        for axis in range(k):
            change(axis, V, ["*HJ", "*KH"], ["*GH"] if (code - 83) % 4 < 2 else ["*RH"])
            change(
                axis,
                U,
                ["*LV", "*VK"],
                ["*HI", "*TV", "*VK", "*VL"]
                if (code - 83) % 4 < 2
                else ["*HI", "*LV", "*VK", "*VL"],
            )
            change(
                axis,
                A,
                ["*KK", "*KZ", "*LK"],
                ["*RL", "*XR"] if code % 2 else ["*LR", "*RX"],
            )
            change(axis, B, ["*BY", "*IK", "*JZ", "*VV"], ["*BI", "*IR", "*JL", "*VV"])
    if switch:
        assert len({b[1] for w, b in boxes if len(b) == 2 and b[0] in ("r", "s")}) == 1
    assert all(w[0] == "*" and len(b) >= 2 for w, b in boxes)
    return validate(C, k, tuple(boxes))


def eligible(t, n=3):
    if n == 4:
        if not (
            type(t) == tuple
            and len(t) == 5
            and t[1] == "b"
            and type(t[0]) == tuple
            and len(t[0]) == 5
        ):
            return False
        if type(t[0][3]) == tuple and len(t[0][3]) > 1:
            return False
        if not eligible(t[0]):
            return False
        t = (t[0][0], *t[1:])
    if not (
        type(t) == tuple
        and len(t) == 5
        and t[1] == "b"
        and type(t[0]) == tuple
        and len(t[0]) == 5
        and t[0][:2] == ("a", "b")
    ):
        return False
    for root in (t, t[0]):
        if root[4] != -1:
            return False
        for pos, call in enumerate(root[2:4]):
            if isinstance(call, tuple):
                if len(call) != 1 and not (len(call) == 2 and root is t and pos == 1):
                    return False
                if not all(type(j) == int and j >= 0 for j in call):
                    return False
            elif type(call) != int or call < 0:
                return False
    return True


def plan(C, h, t):
    kind, index = decode(h)
    n = 3 if (C.direct_code - 83) % 12 < 4 else 4
    assert kind == "0" and eligible(t, n)
    switch = isinstance(t[3], tuple) and len(t[3]) == 2
    out = []
    for w, b in table(C, C.direct_code, switch):
        a = b[0]
        if a == "*":
            node = C.wild
        elif type(a) == str:
            k = n + 1 - len(b)
            assert 1 <= k < n
            root = t
            for _ in range(n - k - 1):
                root = root[0]
            i = "pqrs".index(a)
            call = root[2 + i // 2]
            if type(call) == tuple and len(call) == 2:
                assert k == n - 1 and i >= 2 and switch
                tail = C.rect_atom(b[1])
                node = C.union(
                    C.combine(
                        C.put("unturned" if j else "call", (k, slot, i % 2)),
                        C.put("filter", (tail, j)),
                    )
                    for j, slot in enumerate(call)
                )
                out.append((w, node))
                continue
            node = (
                C.put("unturned", (k, call[0], i % 2))
                if type(call) == tuple
                else C.put("call", (k, call, i % 2))
            )
        else:
            node = C.rect_atom(a)
        for c in b[1:]:
            node = C.combine(node, C.rect_atom(c))
        out.append((w, node))
    if index is None:
        return out
    prior = C.union(C.put("unturned", (n - 1, index, bit)) for bit in (0, 1))
    return [(w, C.trim(i)) for w, i in out] + [
        ("***", C.combine(prior, C.atom(C.idiso)))
    ]
