"""Apply the selected tree substitutions to the a272b01 trial in a scratch directory."""

import json
import sys
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
trial = Path(sys.argv[1])
base = trial / "base.json"
schedule = trial / "schedule.json"
before = "299087f459ec069a2a9b8594d9ae519f853b6dfac0dcf1208ecf41e812f774d3"
after = "387a7aebaaa8747e4a4aac78ec58f7c00ad9a28e8e27b72306c2ed1cdebca424"
assert sha256(base.read_bytes()).hexdigest() == before
assert (
    sha256(schedule.read_bytes()).hexdigest()
    == "550ee873d0bd8c7083367ba1b3326b346ca515bc597db88747f61409de786dff"
)
b = json.loads(base.read_bytes())
s = json.loads(schedule.read_bytes())
trees = b["private"]
covers = json.loads((here.parents[1] / "matching-ten-rate/packings.json").read_bytes())

# Use the same product words on new subtrees. Both the cut and its
# separation from the required neighbors are checked during replay.
templates = [
    (20, "(((((ab)b)b)(ba))(ba))", "((((((ab)b)b)b)(ba))(ba))", list("abbbbaba")),
    (
        34,
        "(((((((ab)b)b)b)(ba))((ba)a))(((ba)a)(ab)))",
        trees[25 - 19],
        ["((((ab)b)b)b)", "b", "a", "b", "a", "a", "(ba)", "a", "a", "b"],
    ),
    (
        35,
        "((((((ab)b)b)(ba))(ba))((ba)(ab)))",
        trees[21 - 19],
        ["((ab)b)", "b", "b", "a", "b", "a", "b", "a", "a", "b"],
    ),
]
added = {}
for k, tree, source, parts in templates:
    old, words = covers[source]["X"]
    assert tree not in covers and len(old) == len(parts)
    added[tree] = {"X": [parts, words]}
    trees[k - 19] = tree

# IDs 34 through 48 use the AX terminal rule. Only 20 was already active.
trees[37 - 19] = trees[23 - 19]
trees[38 - 19] = "((((ab)b)b)(ba))"
trees[39 - 19] = trees[21 - 19]
moves = {
    (5, 23, 26): (5, 34, 35),
    (6, 23, 26): (6, 37, 26),
    (7, 23, 26): (7, 37, 26),
    (9, 23, 30): (9, 37, 30),
    (9, 23, 26): (9, 37, 26),
    (26, 9, 6): (35, 9, 6),
    (9, 6, 26): (9, 6, 35),
    (7, 26, 8): (7, 35, 8),
    (5, 9, 27, 46): (5, 9, 38, 39),
}


def move(row, offset):
    # Retain the original parent pools, including alternate pool numbers.
    key = tuple((k - 101) % 9 + 1 if k > 100 else k for k in row[offset:])
    if key not in moves:
        return 0
    for i, (old, new) in enumerate(zip(key, moves[key], strict=True), offset):
        if old != new:
            assert 19 <= old <= 48 and 19 <= new <= 48
            row[i] = new
    return 1


count = sum(move(shape, 0) for shape, words in b["custom"])
assert count == 9
for plan in (b, s):
    count = sum(move(row, 2) for menu in plan["policies"] for row in menu if row[1] >= 0)
    assert count == 26
count = sum(move(pair["query"], 2) for pair in b["couplings"])
assert count == 1
w = json.loads((here / "weights.json").read_bytes())
assert set(w) == {"numerator", "x", "u"} and w["numerator"] > s["numerator"]
s.update(w)
raw = json.dumps(b).encode()
sched = (json.dumps(s, indent=2) + "\n").encode()
packed = json.dumps({**covers, **added}, separators=(",", ":")).encode()
assert sha256(raw).hexdigest() == after
assert (
    sha256(sched).hexdigest() == "91a4098f430703b9288ef5410bbb5b0cfa69011c61e525841019bc88b1b3e20d"
)
assert (
    sha256(packed).hexdigest() == "64552b20673d93e8e98ffe2fdd748b4e79c1e6d2826ddf954c6c3e02cdb2d50e"
)
for name in ("schedule_base.py", "audit_modes.py", "expand_modes.py"):
    path = trial / name
    data = path.read_bytes()
    assert data.count(before.encode()) == 1
    path.write_bytes(data.replace(before.encode(), after.encode()))
base.write_bytes(raw)
schedule.write_bytes(sched)
(trial / "packings.json").write_bytes(packed)
with (trial / "tiles.py").open("a") as f:
    f.write("\nTILES.update(" + repr(added) + ")\n")
print("PASS 3 transferred covers, 9 lists, 26 ordinary choices and 1 paired request")
