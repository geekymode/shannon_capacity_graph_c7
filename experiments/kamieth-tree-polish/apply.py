from pathlib import Path
import json, sys, hashlib, runpy

here = Path(__file__).resolve().parent
trial = Path(sys.argv[1])
if not __debug__:
    raise RuntimeError("Enable assertions")

base = trial / "base.json"
schedule = trial / "schedule.json"
before = hashlib.sha256(base.read_bytes()).hexdigest()
# Pin the Kamieth v2 inputs before executing the upstream tile definitions.
assert before == "3bcf393fa730be1d4a80a2916d1146569ceebb823b37aeb6b1f2cdb57c82bee6"
assert hashlib.sha256(schedule.read_bytes()).hexdigest() == "bbdda2312cd7d932ffa610ec01eac0bdefd21a2e204ba29cf4786064af2aebe5"
assert hashlib.sha256((trial / "tiles.py").read_bytes()).hexdigest() == "ae50c925488bc84aabd9f2df5cfe57638c8db6ef875c06ef28394a784b5a7c14"

b = json.loads(base.read_bytes())
s = json.loads(schedule.read_bytes())
trees = b["private"]
covers = runpy.run_path(str(trial / "tiles.py"))["TILES"]

# 1. Transfer private trees 20, 34, 35 (from kamieth-tree)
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

# IDs 34 through 48 use the AX terminal rule.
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
    key = tuple((k - 101) % 9 + 1 if k > 100 else k for k in row[offset:])
    if key not in moves:
        return 0
    for i, (old, new) in enumerate(zip(key, moves[key], strict=True), offset):
        if old != new:
            assert 19 <= old <= 48 and 19 <= new <= 48
            row[i] = new
    return 1


assert sum(move(shape, 0) for shape, words in b["custom"]) == 9
for plan in (b, s):
    assert sum(move(row, 2) for menu in plan["policies"] for row in menu if row[1] >= 0) == 26
assert sum(move(pair["query"], 2) for pair in b["couplings"]) == 1

# 2. Upgrade pol 48[0] (23,8,26)->(37,8,26) and pol 45[0] (23,9,26)->(37,9,26) (AX tie-break)
assert b["policies"][48][0][2:] == [23, 8, 26] and s["policies"][48][0][2:] == [23, 8, 26]
assert b["policies"][45][0][2:] == [23, 9, 26] and s["policies"][45][0][2:] == [23, 9, 26]
b["policies"][48][0][2:] = [37, 8, 26]
s["policies"][48][0][2:] = [37, 8, 26]
b["policies"][45][0][2:] = [37, 9, 26]
s["policies"][45][0][2:] = [37, 9, 26]

custom_map = {tuple(sh): W for sh, W in b["custom"]}
b["custom"] = [
    [sh, W] for sh, W in b["custom"] if tuple(sh) not in ((23, 8, 26), (23, 9, 26))
] + [
    [[37, 8, 26], custom_map[(23, 8, 26)]],
    [[37, 9, 26], custom_map[(23, 9, 26)]],
]
assert len(b["custom"]) == 261

# 3. Append the 24 compressed public Y(w=6) refinement DAG nodes
pub_y6 = json.loads((here / "pub_y6_nodes.json").read_bytes())
assert len(b["refinement"]["nodes"]) == 1270
b["refinement"]["nodes"].extend(pub_y6["added_nodes"])
assert len(b["refinement"]["nodes"]) == 1294
b["refinement"]["roots"][5]["Y"] = pub_y6["root_w6_Y"]

# 4. Overlay the 6 OTF-LNS improved private covers (trees 34, 21, 23/37, 30, 26, 35)
improved_covers = json.loads((here / "covers.json").read_bytes())
merged_covers = {**covers, **added}
merged_covers.update(improved_covers)

# 5. Apply refitted integer weights (syncing offer policies into base.json as required by verify.py)
w = json.loads((here / "weights.json").read_bytes())
assert set(w) == {"numerator", "x", "u", "policies", "variants"}
assert w["numerator"] == 3258852559320000000000000000000 > 3258852559250000000000000000000
for key in ("x", "u"):
    assert len(w[key]) == len(s[key]) == 72
for h, (bmenu, smenu, amounts) in enumerate(zip(b["policies"], s["policies"], w.pop("policies"), strict=True)):
    for brow, srow, amount in zip(bmenu, smenu, amounts, strict=True):
        srow[0] = amount
        if brow[1] < 0:
            brow[0] = amount
for row, amount in zip(s["variants"], w.pop("variants"), strict=True):
    row[2] = amount
s.update(w)

raw = json.dumps(b).encode()
after = hashlib.sha256(raw).hexdigest()
sched = (json.dumps(s, indent=2) + "\n").encode()
packed = json.dumps(merged_covers, separators=(",", ":")).encode()

assert after == "a432621409dbe9395797bbb787154af0e59122af695c0604dcf5f9498455f1b7", after
assert hashlib.sha256(sched).hexdigest() == "2bb9ad9cec149cc3c59494aa810f8c1b8199cbeaf23bb829948b06adeec9a149"
assert hashlib.sha256(packed).hexdigest() == "b136e4fb838d951bf1d9a9ff15b7ea62f54524f8ceca0826dabfffa7671b1884"

for name in ("schedule_base.py", "audit_modes.py", "expand_modes.py"):
    path = trial / name
    data = path.read_bytes()
    assert data.count(before.encode()) == 1
    path.write_bytes(data.replace(before.encode(), after.encode()))

base.write_bytes(raw)
schedule.write_bytes(sched)
(trial / "packings.json").write_bytes(packed)
with (trial / "tiles.py").open("a") as f:
    f.write("\nimport json as _j; from pathlib import Path as _P\n")
    f.write("TILES.update(_j.loads((_P(__file__).resolve().parent / 'packings.json').read_bytes()))\n")

print("PASS 6 polished private covers, 2 AX list upgrades, 24 pub-Y(w=6) nodes, and refitted 3.25885255932 weights")
