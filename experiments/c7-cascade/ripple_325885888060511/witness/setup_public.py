"""Validate Pivot schedules, extending the public-tree grammar in Surge."""
from collections import Counter
from functools import cache
import json
from check_surge import (
    prev,
    old,
    SHORT,
    ATOMS,
    align,
    freeze,
    reduce_doc,
    decode,
    EXITS,
)
from projection import Graph


def setup(path):
    prev.check_rules()
    doc = json.loads(prev.BASE.read_bytes())
    old.physical(doc)
    # Replay the direct alternative with the original rectangular row tests.
    old.physical(
        dict(doc, rows=[SHORT] + doc["rows"][1:], trees=[["a", "a"]] + doc["trees"][1:])
    )
    # The alternate seed has identical sizes and satisfies both leaf relations.
    # On N,A,D it agrees with an isometry of the original seed.
    alt = {a: doc["public"][u] for a, u in ATOMS.items()}
    for a in ATOMS:
        assert len(alt[a]) == len(doc["seed"][a])
    for a in "NAD":
        assert set(alt[a]) == set(map(align, doc["seed"][a]))
    old.physical(dict(seed=alt, public=[], rows=[], trees=[]))
    doc = reduce_doc(doc)
    sched = json.loads(path.read_bytes())
    tables = freeze(sched["tables"])
    forest = freeze(sched["terminal"])
    depth = sched["depth"]
    assert type(depth) is int and depth > 0 and len(tables) == len(doc["rows"])
    words = doc["inner"][0]
    assert len(forest) == 3
    for w in words:
        assert len(w) == 3 and w.strip("*") and set(w) <= set("*BHVTIGXLJRKYZW")
    from itertools import combinations

    for w, v in combinations(words, 2):
        assert any(x + y in old.full for x, y in zip(w, v))

    @cache
    def width(t, mode="main", public=False, root=None):
        if isinstance(t, str):
            assert t in ("a", "b")
            return 1
        assert type(t) is tuple and len(t) in (2, 5)
        if len(t) == 2:
            assert mode == "main"
            return width(t[0], public=public) + width(t[1], public=public)
        k = width(t[0], "plain" if mode == "plain" else "spine", public)
        h = width(t[1], "main" if mode == "main" else "plain", public and root != "p")
        for pos, value in enumerate(t[2:], 2):
            if isinstance(value, tuple):
                # A pair is one shared-suffix test. An individual unturned
                # call always takes the same orientation on both sides.
                assert public and mode != "plain"
                if len(value) == 2:
                    assert pos == 3 and root in ("0", "1", "d")
                else:
                    assert len(value) == 1
                    if root == "p":
                        assert pos in (2, 3)
                assert k <= len(tables)
                for index in value:
                    assert type(index) is int and 0 <= index < len(tables[k - 1])
            else:
                assert type(value) is int and value >= -1
                if value >= 0:
                    assert (
                        mode != "plain"
                        and k <= len(tables)
                        and value < len(tables[k - 1])
                    )
        return k + h

    even = set(doc["seed"]["N"])
    odd = set(doc["seed"]["A"] + doc["seed"]["D"])

    def sign(x):
        a, b = bool(old.hood(x) & even), bool(old.hood(x) & odd)
        assert a or b
        return int(a) - int(b)

    compiler = Graph(doc, SHORT, sign)
    assert len(sched["fill"]) == len(tables)
    compiler.chosen = dict(enumerate(sched["fill"], 1))
    for k, j in compiler.chosen.items():
        assert type(j) == int and -1 <= j < len(tables[k - 1])
    kinds = Counter()
    for k, opts in enumerate(tables, 1):
        for tag, trees in opts:
            key, index = decode(tag)
            if index is not None:
                assert key != "p" and (
                    index == 0 if k == 1 else 0 <= index < len(tables[k - 2])
                )
            kinds[key] += 1
            if key == "base":
                assert len(trees) == len(doc["trees"][k - 1])
            elif key == "small":
                assert k == 1 and len(trees) == 2
            else:
                assert key in ("0", "1", "p", "d") and len(trees) == 3
                t = trees[0]
                total = width(t, public=True, root=key)
                if key == "p":
                    assert type(t) is tuple and len(t) == 5
                    assert width(t[0], "spine", True) == k
                else:
                    assert total + int(key == "d") == k
                    if key == "d":
                        assert trees[1] == "a"
                compiler.filled(k, tag, t)
                trees = trees[1:]
            for t in trees:
                width(t)
    for words_added in compiler.leaves[len(doc["public"]) :]:
        for x in words_added:
            assert old.hood(x).isdisjoint(EXITS)
    print("Checked projections, alternate seed, isometry, row pairs, joins and calls")
    print(
        "Depth",
        depth,
        "table counts",
        dict(kinds),
        "terminal widths",
        list(map(width, forest)),
    )
    return doc, tables, forest, depth, width, compiler
