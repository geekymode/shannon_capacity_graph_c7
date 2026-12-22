from pathlib import Path
import json,sys,hashlib,runpy
here=Path(__file__).resolve().parent
trial=Path(sys.argv[1])
if not __debug__: raise RuntimeError('Enable assertions')
base=trial/'base.json';schedule=trial/'schedule.json'
before=hashlib.sha256(base.read_bytes()).hexdigest()
# Pin the v2 inputs before executing the upstream tile definitions.
assert before=='3bcf393fa730be1d4a80a2916d1146569ceebb823b37aeb6b1f2cdb57c82bee6'
assert hashlib.sha256(schedule.read_bytes()).hexdigest()=='bbdda2312cd7d932ffa610ec01eac0bdefd21a2e204ba29cf4786064af2aebe5'
assert hashlib.sha256((trial/'tiles.py').read_bytes()).hexdigest()=='ae50c925488bc84aabd9f2df5cfe57638c8db6ef875c06ef28394a784b5a7c14'
b=json.loads(base.read_bytes());s=json.loads(schedule.read_bytes());trees=b['private']
covers=runpy.run_path(str(trial/'tiles.py'))['TILES']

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
w=json.loads((here/'weights.json').read_bytes())
assert set(w)=={'numerator','x','u','policies','variants'}
assert w['numerator'] == 3258852559250000000000000000000 > s['numerator']
for key in ('x','u'):
    assert len(w[key]) == len(s[key]) == 72
for menu, amounts in zip(s['policies'],w.pop('policies'),strict=True):
    for row, amount in zip(menu,amounts,strict=True):
        row[0]=amount
for row, amount in zip(s['variants'],w.pop('variants'),strict=True):
    row[2]=amount
s.update(w)
raw=json.dumps(b).encode();after=hashlib.sha256(raw).hexdigest()
sched=(json.dumps(s,indent=2)+'\n').encode()
packed=json.dumps({**covers,**added},separators=(',',':')).encode()
assert after=='f42e620b6c46676256b60b71a12f25223f4cf57c240a496de7dd6f1a57705b1a'
assert hashlib.sha256(sched).hexdigest()=='bcace206c018c897e52bab317b7b3a1b8c2c716624e4eb820225f096242fcf27'
assert hashlib.sha256(packed).hexdigest()=='3f236568d80003c66c19e26e62280685858cdaf95cb5ef2f521150d83b9a02b3'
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
