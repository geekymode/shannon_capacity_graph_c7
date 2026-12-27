"""Verify a four-sign schedule with two additional guarded exchanges."""
import sys, json, unittest
from fractions import Fraction
from decimal import Decimal, localcontext, ROUND_FLOOR
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "zenith"))
import verify_zenith as v

sys.path.insert(0, str(here))
import compass_weight as w
import projection
import setup_public

v.integer.setup = setup_public.setup

# Use the same extra guarded exchanges in both compilers. The two
# comparison recurrences use these leaves with completions disabled.
w.Graph = projection.Graph
v.integer.Graph = projection.Graph
v.original.Graph = projection.Graph
v.weights.Graph = projection.Graph


def load(folder):
    v.schedule = folder / "schedule.json"
    v.rate = (folder / "rate.txt").read_text().strip()
    v.scaled = Fraction(v.rate) * v.integer.DEN
    assert v.scaled.denominator == 1 and 3 < Fraction(v.rate) < 4
    raw = json.loads(v.schedule.read_bytes())
    validate(raw)
    return raw


def validate(raw):
    routes = v.validate(raw)
    sizes = list(map(len, routes[0]))
    for k, (row, opts) in enumerate(
        zip(raw["continuations"], raw["tables"], strict=True), 1
    ):
        assert type(row) is list and len(row) == len(opts)
        for option, (tag, _) in zip(row, opts, strict=True):
            assert type(option) is dict
            for width, mapping in option.items():
                if width == "branch":
                    assert type(mapping) == int
                    if mapping >= 1033:
                        from balanced import LIGHTHOUSE
                        assert mapping<=1073 and tag.split(".")[0] in ("0","1")
                        n,mapping,_,_=LIGHTHOUSE[mapping-1033]
                        assert k==n
                    if mapping >= 869:
                        from balanced import LIGHTHOUSE
                        assert mapping<=1032 and tag.split(".")[0] in ("0","1")
                        n,mapping,_,_=LIGHTHOUSE[(mapping-869)%41]
                        assert k==n
                    if mapping >= 861:
                        assert k in (3,4,5) and tag=="p"
                        mapping=705+mapping-861
                    if mapping >= 816:
                        assert k==2 and tag=="p"
                        mapping=713+(mapping-816)%15
                    if mapping >= 804:
                        from balanced import MAST
                        assert mapping < 804+len(MAST) and tag.split(".")[0] in ("0","1")
                        n,mapping,_,_ = MAST[mapping-804]
                        assert n==k
                    if mapping >= 801:
                        from balanced import RELAY
                        assert tag.split(".")[0]=="d"
                        n,mapping=RELAY[mapping-801]
                        assert n==k
                    if mapping >= 760:
                        from balanced import LIGHTHOUSE
                        assert mapping < 760+len(LIGHTHOUSE) and tag.split(".")[0] in ("0","1")
                        n,mapping,_,_ = LIGHTHOUSE[mapping-760]
                        assert n==k
                    if mapping >= 728:
                        from balanced import KEEL
                        assert mapping < 728+len(KEEL) and tag.split(".")[0] in ("0","1")
                        n,mapping,_,_ = KEEL[mapping-728]
                        assert n==k
                    if mapping >= 713:
                        from rectangles import KEEL_PAIRS
                        assert k==2 and tag=="p"
                        mapping=KEEL_PAIRS[mapping-713]
                    if mapping >= 705:
                        from cuboids import JETTY
                        assert mapping < 705 + len(JETTY) and tag == "p"
                        width, base, _, _ = JETTY[mapping-705]
                        assert width == k
                        mapping = base
                    if mapping >= 686:
                        from balanced import INLET
                        assert mapping < 686 + len(INLET) and tag.split(".")[0] in ("0","1")
                        spec = INLET[mapping-686][0]
                        assert spec[0] == k
                        mapping = spec[1]
                    if mapping >= 665:
                        from balanced import HARBOR
                        assert mapping < 665 + len(HARBOR) and tag.split(".")[0] in ("0","1")
                        spec = HARBOR[mapping-665][0]
                        assert spec[0] == k
                        mapping = spec[1]
                    if mapping >= 654:
                        assert mapping <= 664 and k == 2 and tag == "p"
                        mapping = (245, 245, 245, 249, 303, 245, 245, 244, 301, 429, 430)[mapping-654]
                    if mapping >= 649:
                        from prefix import FJORD
                        assert mapping < 649 + len(FJORD) and k == 1 and tag == "p"
                        mapping = FJORD[mapping - 649][0]
                    if mapping >= 513:
                        from prefix import CAPE
                        assert mapping < 513 + len(CAPE) and k == 1 and tag == "p"
                        mapping = CAPE[mapping - 513][0]
                    if mapping>=499:
                        from balanced import BAY
                        assert mapping<499+len(BAY)
                        assert BAY[mapping-499][0][0]==k and tag.split(".")[0] in ("0","1")
                        mapping=BAY[mapping-499][0][1]
                    if mapping>=455:
                        from balanced import COVE
                        assert mapping<455+len(COVE)
                        assert COVE[mapping-455][0][0]==k and tag.split(".")[0] in ("0","1")
                        mapping=COVE[mapping-455][0][1]
                    if k == 1 and tag == "small.0":
                        assert mapping in range(14, 23)
                    elif k == 2 and tag.startswith("base."):
                        assert mapping in range(23, 42)
                    elif (
                        k in (3, 4)
                        and tag.split(".")[0] in ("0", "1")
                        and (
                            mapping in range(134, 150)
                            or (k == 4 and mapping in range(160, 176))
                        )
                    ):
                        pass
                    elif (
                        k in (4, 5, 6, 7)
                        and tag.split(".")[0] in ("0", "1")
                        and (mapping in range(130, 134) or mapping in range(264, 267))
                    ):
                        pass
                    elif (
                        k in (5, 6, 7)
                        and tag.split(".")[0] in ("0", "1")
                        and (mapping in range(256, 264) or mapping in range(267, 276))
                    ):
                        pass
                    elif k in (9, 10) and tag.split(".")[0] in ("0", "1"):
                        assert mapping in range(14) or mapping == 119
                    elif k in (7, 8) and tag.split(".")[0] in ("0", "1"):
                        assert (
                            mapping in range(14)
                            or mapping in (111, 112, 115, 116)
                            or mapping in range(150, 160 if k == 7 else 155)
                            or mapping in range(120, 130 if k == 7 else 125)
                            or (k == 7 and mapping in (113, 114, 117, 118))
                        )
                    elif k in (5, 6) and tag.split(".")[0] in ("0", "1"):
                        assert (
                            mapping in range(14)
                            or mapping in range(107, 111)
                            or mapping in range(113, 119)
                            or mapping in range(120, 130)
                            or mapping in range(150, 160)
                        )
                    elif k == 4 and tag.split(".")[0] == "0":
                        assert (
                            mapping in range(14)
                            or mapping in range(87, 95)
                            or mapping in range(99, 107)
                        )
                    elif k == 3 and tag.split(".")[0] == "0":
                        assert (
                            mapping in range(14)
                            or mapping in range(83, 87)
                            or mapping in range(95, 99)
                        )
                    elif k in (3, 4) and tag == "p":
                        assert (
                            mapping in range(14)
                            or mapping in range(77, 83)
                            or mapping in range(250, 256)
                            or mapping in range(288, 301) or mapping in range(435, 443)
                        )
                    elif k == 5 and tag == "p":
                        assert mapping in range(14) or mapping in range(276, 301) or mapping in range(435, 443)
                    elif k == 2 and tag == "p":
                        assert (
                            mapping in range(14)
                            or mapping in range(61, 77)
                            or mapping in range(243, 250)
                            or mapping in range(301, 310) or mapping in range(429, 435) or mapping in (453,454)
                        )
                    elif k == 1 and tag == "p":
                        assert (
                            mapping in range(14)
                            or mapping in range(42, 61)
                            or mapping in range(176, 243)
                            or mapping in range(310, 429) or mapping in range(443,453)
                        )
                    else:
                        assert mapping in range(14)
                        assert tag.split(".")[0] not in ("base", "small")
                    continue
                n = int(width)
                assert 1 <= n <= k and str(n) == width and type(mapping) is dict
                for sign, pair in mapping.items():
                    assert 0 <= int(sign) < 81 and str(int(sign)) == sign
                    assert type(pair) is list and len(pair) == 2
                    j, q = pair
                    assert type(j) is int and -2 <= j < sizes[n - 1]
                    assert type(q) is int and 0 <= q < 4 and (q == 0 or j != -2)


def run(folder, mode):
    raw = load(folder)
    if mode == "integer":
        data = v.integer.setup(v.schedule)
        scale = v.integer.SCALE
        lo = (
            w.weight(data, raw["routes"], int(v.scaled), overrides=raw["continuations"])
            - scale
        )
        print("Excess at", v.rate, "at least", lo, "/", scale)
        assert lo > 0
        print("PASS strict lower endpoint", v.rate)
    elif mode == "decimal":
        doc = json.loads(v.decimal.BASE.read_bytes())
        counts = v.decimal.cells.check(doc)
        with localcontext() as ctx:
            ctx.prec = 80
            ctx.rounding = ROUND_FLOOR
            t = Decimal(v.rate)
            assert Fraction(t) == Fraction(v.rate) and len(t.as_tuple().digits) <= 16
            value = w.calculate(doc, raw, counts, t)
            print("Directed decimal weight at", t, "at least", value)
            assert value > 1
            print("PASS cell-box projections and decimal arithmetic")
    elif mode == "tests":
        unittest.main(argv=[sys.argv[0]])
    else:
        raise ValueError(mode)


class TestCompass(v.TestZenith):
    def test_nested_singleton(self):
        width = self.data[4]
        nested = ("b", ("a", "b", (0,), 1, -1), 0, 1, -1)
        self.assertEqual(width(nested, "main", True, "1"), 3)
        for kind in ("main", "spine", "plain"):
            with self.assertRaises(AssertionError):
                width(nested, kind)
        with self.assertRaises(AssertionError):
            width(nested, "main", True, "p")

    def test_bad_nested(self):
        width = self.data[4]
        for desc in ((True,), (-1,), (1000000,), (), (0, 1), (2, 3, 4)):
            t = ("b", ("a", "b", 1, desc, -1), 0, 1, -1)
            with self.assertRaises(AssertionError):
                width(t, "main", True, "1")
        with self.assertRaises(AssertionError):
            width(("a", "b", (1,), 1, -1), "plain", True)

    def test_unturned_identity(self):
        from itertools import product

        # Check both partitions of the original signs against the condition
        # that the last sign of the emitted tuple is negative.
        for s in product((-1, 0, 1), repeat=4):
            self.assertEqual(s[0] < 0, (s[1:] + s[:1])[-1] < 0)
            self.assertEqual(s[3] < 0, s[-1] < 0)

        def nested(t):
            if type(t) == str:
                return 0
            return (
                sum(isinstance(d, tuple) and len(d) == 1 for d in t[2:])
                + nested(t[0])
                + nested(t[1])
            )

        count = sum(
            nested(ts[0][i])
            for row in self.data[1]
            for h, ts in row
            if h.split(".")[0] not in ("small", "base") and type(ts[0]) == tuple
            for i in (0, 1)
        )
        self.assertGreater(count, 0)

    def test_invalid_completion(self):
        for bad in ([-3, 0], [-2, 1], [0, 4], [True, 0], [0, -1], [0, True]):
            raw = json.loads(v.schedule.read_bytes())
            raw["continuations"][0][0] = {"1": {"40": bad}}
            with self.assertRaises(AssertionError):
                validate(raw)

    def test_bad_slot_or_class(self):
        raw = json.loads(v.schedule.read_bytes())
        for change in (
            {"1": {"80": [len(raw["routes"][0][0]), 0]}},
            {"1": {"81": [0, 0]}},
            {"2": {"0": [0, 0]}},
        ):
            raw["continuations"][0][0] = change
            with self.assertRaises(AssertionError):
                validate(raw)

    def test_short_enclosures(self):
        raw = json.loads(v.schedule.read_bytes())
        stages = raw["routes"]
        raw["routes"] = [stages[0], stages[len(stages) // 2], stages[-1]]
        raw["depth"] = 3
        data = list(self.data)
        data[3] = 3
        num = int(v.scaled)
        doc = json.loads(v.decimal.BASE.read_bytes())
        counts = v.decimal.cells.check(doc)

        def interval(rules):
            return [
                w.weight(data, raw["routes"], num, upper, overrides=rules)
                for upper in [False, True]
            ]

        with localcontext() as ctx:
            ctx.prec = 80
            ctx.rounding = ROUND_FLOOR
            args = (doc, raw, counts, Decimal(v.rate))
            actual = w.calculate(*args)
            lo, hi = interval(raw["continuations"])
            self.assertLessEqual(lo, Fraction(actual) * v.integer.SCALE)
            self.assertGreaterEqual(hi, Fraction(actual) * v.integer.SCALE)
            raw["continuations"] = [[{} for entry in row] for row in raw["tables"]]
            original = v.weights.calculate(*args)
            self.assertEqual(w.calculate(*args), original)
            self.assertNotEqual(actual, original)
            self.assertEqual(
                interval(raw["continuations"]),
                [
                    v.weights.weight(data, raw["routes"], num, upper)
                    for upper in (False, True)
                ],
            )

    def test_exchange_cells(self):
        from decimal_surge import cells
        from reduced import EXITS

        C = self.data[-1]
        self.assertEqual(C.exchanged, set(projection.ADDITIONS))
        forbidden = cells.box(C.iso | EXITS)
        for old, new in projection.ADDITIONS:
            self.assertFalse(cells.cells(new).isdisjoint(cells.cells(old)))
            self.assertTrue(cells.cells(new).isdisjoint(forbidden))

    def test_direct_pairs(self):
        from itertools import combinations
        from decimal_surge import cells
        from reduced import EXITS

        C = self.data[-1]
        C.revised()
        raw = [(w, pair) for node, w in C.original for pair in C.doc["public"][node]]
        rebuilt = [
            (w, pair) for node, w in C.doc["rows"][1] for pair in C.doc["public"][node]
        ]
        self.assertEqual(rebuilt, C.expanded)
        self.assertEqual(len(C.expanded), len(raw))
        self.assertEqual(len(C.used), 9)
        self.assertTrue(all(change[-1] == 0 for change in C.used))
        occupied = {}
        for (w, pair), (v, original) in zip(C.expanded, raw, strict=True):
            self.assertEqual(w, v)
            for i, j in zip(pair, original, strict=True):
                if min(i, j) < 0:
                    self.assertEqual(i, j)
                    continue
                occupied.setdefault(i, cells.box(C.leaves[i]))
                self.assertEqual(len(C.leaves[i]), len(C.leaves[j]))
                if i != j:
                    seen = set()
                    for x in C.leaves[i]:
                        cell = cells.cells(x)
                        self.assertTrue(seen.isdisjoint(cell))
                        seen.update(cell)
                    for x in set(C.leaves[i]) - set(C.leaves[j]):
                        self.assertTrue(
                            cells.cells(x).isdisjoint(cells.box(C.iso | EXITS))
                        )
        for (a, p), (b, q) in combinations(C.expanded, 2):
            if any(x + y in projection.old.full for x, y in zip(a, b)):
                continue
            self.assertTrue(
                any(
                    min(i, j) >= 0 and occupied[i].isdisjoint(occupied[j])
                    for i, j in zip(p, q, strict=True)
                )
            )

    def test_sliced_cells(self):
        from decimal_surge import cells
        from reduced import EXITS
        from itertools import combinations
        from tiles import choices, alternatives

        C = self.data[-1]
        occupied = {}
        blocked = cells.box(EXITS)
        for branch in range(23, 42):
            alt = C.alternate(branch)
            terms = alt.tiles()
            if branch <= 25:
                base = branch
                self.assertEqual(len(terms), {23: 71, 24: 73, 25: 83}[branch])
            else:
                parent = branch if branch < 37 else (28, 33, 36, 26, 31)[branch - 37]
                base, style, free = alternatives[parent - 26]
                if branch >= 37:
                    changed = [
                        sum(len(a) * len(b) for w, (a, b) in terms if w == label)
                        for label in ("KV", "JH")
                    ]
                    self.assertEqual(changed, [29, 29])
                cells_free = sum(len(a) * len(b) for w, (a, b) in terms if w == "**")
                self.assertEqual(cells_free, 92 if free else 0)
            for q, kind, words in choices(C, base):
                self.assertEqual(
                    len(words), {"a": [174, 204], "d": [199, 218]}[kind][q]
                )
            for w, pair in terms:
                self.assertEqual(len(w), 2)
                for a in pair:
                    if a is None or a in occupied:
                        continue
                    seen = set()
                    for x in a:
                        area = cells.cells(x)
                        self.assertTrue(seen.isdisjoint(area))
                        seen.update(area)
                    self.assertTrue(seen.isdisjoint(blocked))
                    occupied[a] = seen
            for (w, p), (u, q) in combinations(terms, 2):
                if not any(a + b in projection.old.full for a, b in zip(w, u)):
                    self.assertTrue(
                        any(
                            a is not None
                            and b is not None
                            and occupied[a].isdisjoint(occupied[b])
                            for a, b in zip(p, q)
                        )
                    )
            self.assertEqual(
                alt.plan(2, "base.0", None)[-1], C.plan(2, "base.0", None)[-1]
            )

    def test_prefix_cells(self):
        for idx, counts in enumerate(
            [
                (35, 11),
                (40, 11),
                (39, 11),
                (32, 9),
                (30, 9),
                (34, 9),
                (35, 9),
                (37, 9),
                (35, 10),
                (37, 10),
                (32, 10),
                (34, 10),
            ],
            49,
        ):
            self.check_prefix_cells(idx, counts)

        for idx, counts in enumerate(
            [
                (35, 10),
                (36, 9),
                (36, 9),
                (33, 10),
                (33, 10),
                (34, 9),
                (34, 9),
                (35, 10),
                (35, 10),
                (36, 9),
                (36, 9),
                (37, 10),
                (38, 9),
                (38, 9),
                (35, 10),
                (35, 10),
                (36, 9),
                (36, 9),
                (37, 10),
                (37, 10),
                (38, 9),
                (38, 9),
                (32, 10),
                (33, 9),
                (33, 9),
                (34, 10),
                (35, 9),
                (35, 9),
            ],
            176,
        ):
            self.check_prefix_cells(idx, counts)

        for idx, counts in enumerate(
            [
                (40, 7),
                (42, 7),
                (37, 7),
                (39, 7),
                (38, 7),
                (40, 7),
                (35, 7),
                (37, 7),
                (41, 6),
                (43, 6),
                (38, 6),
                (40, 6),
                (39, 6),
                (41, 6),
                (36, 6),
                (38, 6),
                (38, 8),
                (40, 8),
                (35, 8),
                (37, 8),
                (35, 10),
                (37, 10),
                (32, 10),
                (34, 10),
                (38, 9),
                (40, 9),
                (35, 9),
                (37, 9),
            ],
            204,
        ):
            self.check_prefix_cells(idx, counts)

        for idx, counts in enumerate(
            [
                (36, 7),
                (41, 5),
                (38, 6),
                (38, 7),
                (43, 5),
                (40, 6),
                (38, 7),
                (43, 5),
                (40, 7),
                (45, 5),
                (33, 7),
            ],
            232,
        ):
            self.check_prefix_cells(idx, counts)

        for idx, counts in enumerate(
            [
                (34, 7),
                (36, 7),
                (34, 7),
                (39, 5),
                (41, 5),
                (39, 5),
                (36, 6),
                (38, 6),
                (36, 6),
                (36, 7),
                (36, 7),
                (41, 5),
                (41, 5),
                (38, 6),
                (38, 6),
                (36, 7),
                (38, 7),
                (36, 7),
                (41, 5),
                (43, 5),
                (41, 5),
                (38, 7),
                (38, 7),
                (43, 5),
                (43, 5),
                (38, 7),
                (38, 7),
                (40, 7),
                (40, 7),
                (36, 7),
                (36, 7),
                (38, 7),
                (38, 7),
                (39, 6),
                (39, 6),
                (41, 6),
                (41, 6),
                (37, 6),
                (37, 6),
                (39, 6),
                (39, 6),
            ],
            310,
        ):
            self.check_prefix_cells(idx, counts)

        for idx, counts in enumerate(
            [
                (34, 7),
                (37, 7),
                (38, 5),
                (39, 5),
                (38, 5),
                (40, 5),
                (40, 5),
                (40, 5),
                (42, 5),
                (38, 5),
                (38, 5),
                (37, 5),
                (36, 6),
                (39, 5),
                (37, 7),
                (39, 6),
                (37, 5),
                (36, 7),
                (40, 5),
                (41, 5),
                (40, 5),
                (40, 5),
                (40, 5),
                (39, 5),
                (38, 6),
                (39, 5),
                (36, 7),
                (38, 7),
                (40, 7),
                (39, 7),
                (40, 5),
                (41, 5),
                (41, 5),
                (40, 5),
                (43, 5),
                (42, 5),
                (43, 5),
                (42, 5),
                (42, 5),
                (45, 5),
                (44, 5),
                (40, 5),
                (41, 5),
                (40, 5),
                (38, 7),
                (40, 7),
                (42, 5),
                (43, 5),
                (43, 5),
                (42, 5),
                (45, 5),
                (42, 5),
                (43, 5),
                (42, 5),
                (38, 7),
                (40, 7),
                (36, 7),
                (38, 7),
                (39, 6),
                (41, 6),
                (37, 6),
                (39, 6),
                (40, 5),
                (40, 5),
                (39, 5),
                (42, 5),
                (42, 5),
                (41, 5),
                (40, 7),
                (42, 5),
                (43, 5),
                (42, 5),
                (45, 5),
                (42, 7),
                (44, 5),
                (45, 5),
                (44, 5),
                (47, 5),
            ],
            351,
        ):
            self.check_prefix_cells(idx, counts)

        for idx,counts in enumerate([(39, 7), (40, 5), (40, 5), (42, 5), (42, 5), (43, 5), (42, 5), (42, 5), (42, 5), (44, 5)],443):
            self.check_prefix_cells(idx,counts)

        from prefix import CAPE
        from prefix import ISLAND_POINTS
        self.assertEqual(set(ISLAND_POINTS), set(self.data[-1].iso))
        self.assertEqual(len(ISLAND_POINTS), 30)
        from prefix import FJORD
        for idx, (_, _, _, counts) in enumerate(FJORD, 649):
            self.check_prefix_cells(idx, counts)
        for idx, (_, _, counts) in enumerate(CAPE, 513):
            self.check_prefix_cells(idx, counts)

    def check_prefix_cells(self, idx, counts):
        from decimal_surge import cells
        from reduced import EXITS
        from itertools import combinations

        C = self.data[-1].alternate(idx)
        rows, links = C.prefix_table()
        self.assertEqual((len(rows), len(links)), counts)
        occupied = {}
        from custom_graph import align

        seed = set(map(align, C.doc["seed"]["N"]))
        for w, i in rows:
            self.assertNotIn(w, occupied)
            seen = set()
            for x in C.leaves[i]:
                area = cells.cells(x)
                self.assertTrue(seen.isdisjoint(area))
                seen.update(area)
            self.assertTrue(seen.isdisjoint(cells.box(EXITS)))
            occupied[w] = seen
            for lab, u in links:
                if not any(a + b in projection.old.full for a, b in zip(w, u)):
                    self.assertIn(lab, "qs")
                    self.assertTrue(set(C.leaves[i]) <= seed)
        for w, u in combinations(occupied, 2):
            if not any(a + b in projection.old.full for a, b in zip(w, u)):
                self.assertTrue(occupied[w].isdisjoint(occupied[u]))
        for (a, w), (b, u) in combinations(links, 2):
            if not any(x + y in projection.old.full for x, y in zip(w, u)):
                self.assertIn(a + b, {"pq", "qp", "rs", "sr"})
        if idx >= 649:
            from prefix import FJORD
            base, before, after, _ = FJORD[idx - 649]
            source = self.data[-1].alternate(base)
            prior, calls = source.prefix_table()
            self.assertEqual(calls, before)
            self.assertEqual(links, after)
            self.assertEqual({(x,w) for w,i in prior for x in source.leaves[i]},
                             {(x,w) for w,i in rows for x in C.leaves[i]})
            return
        if idx >= 513:
            from prefix import CAPE
            base, edits, _ = CAPE[idx - 513]
            source = self.data[-1].alternate(base)
            prior, calls = source.prefix_table()
            expected = {(x, w) for w, i in prior for x in source.leaves[i]}
            self.assertEqual(links, calls)
            for x, before, after in edits:
                self.assertCountEqual([w for u,w in expected if u == x], before.split())
                expected.difference_update((x,w) for w in before.split())
                expected.update((x,w) for w in after.split())
            self.assertEqual(expected, {(x,w) for w, i in rows for x in C.leaves[i]})
            return
        if idx >= 351:
            from prefix import CORAL, TRADES, SHOAL

            base, mode = SHOAL[idx-443] if idx>=443 else CORAL[idx - 351]
            source = self.data[-1].alternate(base)
            prior, calls = source.prefix_table()
            public = {w: set(source.leaves[i]) for w, i in prior}
            call = {w: a for a, w in calls}
            drop, moves = TRADES[mode]
            removed = set(drop.split())
            expected = {w: v.copy() for w, v in public.items() if w not in removed}
            targets = [(a, w) for a, w in calls if w not in removed]
            for item in moves.split():
                src, dst = item.split(":")
                if src in call:
                    targets.append((call[src], dst))
                else:
                    expected.setdefault(dst, set()).update(public[src])
            self.assertCountEqual(links, targets)
            self.assertEqual(expected, {w: set(C.leaves[i]) for w, i in rows})
            return
        if idx >= 310:
            from prefix import SIX

            base, mode = SIX[idx - 310]
            self.assertTrue(204 <= base < 220 or 232 <= base <= 241)
            if mode == 0:
                self.assertTrue({"IVB", "THK", "VKZ", "VRZ"} <= occupied.keys())
                self.assertFalse({"TVI", "TVT", "THG"} & occupied.keys())
            elif mode == 1:
                self.assertTrue({"VRW", "VLK", "HIK", "VZZ", "HYZ"} <= occupied.keys())
                self.assertFalse({"VKZ", "VLZ", "VXR"} & occupied.keys())
            else:
                self.assertEqual(mode, 2)
                self.assertTrue({"IVB", "VRZ", "TRZ", "THR"} <= occupied.keys())
                self.assertFalse({"THG", "TVI", "TVT", "VKZ"} & occupied.keys())
            return
        if idx >= 232:
            from prefix import JOINT

            base, swap, merge, free = JOINT[idx]
            self.assertEqual("VVV" in occupied, bool(swap))
            self.assertEqual("HVV" in occupied, not swap)
            self.assertEqual("VGK" in occupied, not merge)
            self.assertEqual("VLR" in occupied, merge == 2)
            self.assertEqual(("*", "IXV") in links, not free)
            self.assertEqual(("*", "GLH") in links, free not in (1, 2))
            self.assertFalse(any(a in "rs" for a, _ in links))
            self.assertEqual(occupied["IHR"], occupied["IVJ"])
            if swap:
                self.assertEqual(occupied["VVV"], occupied["VKZ"])
            return
        if idx >= 204:
            mode = (idx - 204) // 4
            self.assertEqual(("*", "IXV") in links, mode not in (4, 6))
            self.assertEqual(("*", "GLH") in links, mode not in (2, 3, 4))
            self.assertEqual(sum(a in "rs" for a, _ in links), 0 if mode < 4 else 3)
            if mode < 4:
                self.assertEqual(occupied["IVB"], occupied["VKZ"])
                if mode % 2:
                    self.assertEqual(occupied["IHR"], occupied["IVJ"])
                    self.assertEqual(occupied["IHR"], occupied["TXH"] | occupied["VIH"])
                    self.assertEqual(occupied["VGK"], occupied["VTK"])
                else:
                    self.assertEqual(occupied["IVI"], occupied["VIH"])
                    self.assertEqual(occupied["VGR"], occupied["VTK"])
            return
        if idx >= 176:
            from prefix import VARIANTS

            _, turn, free, shift = VARIANTS[idx]
            self.assertEqual(("*", "GLH") in links, not free)
            self.assertEqual("GJH" in occupied, bool(free))
            self.assertEqual("VRR" in occupied, bool(shift))
            self.assertEqual("VLR" in occupied, bool(shift))
            self.assertEqual("THR" in occupied, bool(turn))
            self.assertEqual("VRZ" in occupied, turn == 2)
            return
        if idx >= 57:
            self.assertTrue({("*", "GLH"), ("p", "GKH"), ("q", "GKV")} <= set(links))
            self.assertTrue({("p", "GXH"), ("q", "GXV")}.isdisjoint(links))
            idx = {57: 55, 58: 56, 59: 52, 60: 54}[idx]
        if idx >= 52:
            if idx in (52, 54, 55, 56):
                for v in (15910, 12277):
                    self.assertTrue(
                        all(v in C.leaves[dict(rows)[w]] for w in ("VTK", "VLZ", "TXV"))
                    )
            if idx in (55, 56):
                by_word = dict(rows)
                for v in (15910, 12277):
                    for triple in ("TVT", "TVI"):
                        self.assertIn(v, C.leaves[by_word[triple]])
                    self.assertFalse(
                        any(v in C.leaves[i] for w, i in rows if w == "TVJ")
                    )
                for v in (15953, 14328):
                    self.assertIn(v, C.leaves[by_word["THG"]])
                    self.assertFalse(
                        any(v in C.leaves[i] for w, i in rows if w == "THK")
                    )
            if idx in (53, 54, 56):
                for v in (13158, 14733):
                    self.assertIn(v, C.leaves[dict(rows)["TLZ"]])
            return
        for x in (15910, 12277):
            self.assertTrue(all(x in C.leaves[dict(rows)[w]] for w in ("THT", "TLH")))
        for x in (15953, 14328):
            self.assertTrue(all(x in C.leaves[dict(rows)[w]] for w in ("THI", "TVG")))
            self.assertFalse(
                any(x in C.leaves[i] for w, i in rows if w in {"THJ", "TVK", "TLV"})
            )

    def test_prefix_descriptors(self):
        C = self.data[-1].alternate(49)
        for a in (0, (0,)):
            for b in (0, (0,)):
                self.assertEqual(len(C.plan(1, "p", ("b", "a", a, b, -1))), 46)
        for t in [
            ("a", "a", 0, 0, -1),
            ("b", "a", 0, -1, -1),
            ("b", "a", -1, 0, -1),
            ("b", "a", 0, 0, 0),
            ("b", "a", (0, 0), 0, -1),
        ]:
            with self.assertRaises(AssertionError):
                C.plan(1, "p", t)
        for k, h in [(1, "base.0"), (2, "p"), (1, "0")]:
            with self.assertRaises(AssertionError):
                C.plan(k, h, ("b", "a", 0, 0, -1))

    def test_two_block_prefix(self):
        from decimal_surge import cells
        from custom_graph import align
        from reduced import EXITS
        from itertools import combinations
        from functools import cache

        C = self.data[-1]
        E = set(map(align, C.doc["seed"]["N"]))
        O = set(map(align, C.doc["seed"]["A"] + C.doc["seed"]["D"]))
        escape = cells.box(EXITS)

        @cache
        def box(vs):
            area = set()
            for v in vs:
                word = cells.cells(v)
                self.assertTrue(area.isdisjoint(word))
                area.update(word)
            self.assertTrue(area.isdisjoint(escape))
            return area

        def apart(a, b):
            if isinstance(a, str):
                if isinstance(b, str):
                    return a + b in ("pq", "qp", "rs", "sr")
                return a in "qs" and b <= E
            if isinstance(b, str):
                return apart(b, a)
            return box(a).isdisjoint(box(b))

        def sep(w, u):
            return any(a + b in projection.old.full for a, b in zip(w, u))

        for code, n in (
            list(
                enumerate(
                    [
                        102,
                        103,
                        109,
                        107,
                        102,
                        103,
                        110,
                        108,
                        123,
                        121,
                        121,
                        119,
                        119,
                        117,
                        114,
                        112,
                    ],
                    61,
                )
            )
            + list(enumerate([126, 123, 126, 117, 127, 127, 127], 243))
            + list(enumerate([122, 122, 116, 125, 125, 126, 126, 126, 126], 301)) + list(enumerate([121,122,121,122,115,116],429)) + [(453,125),(454,125),] + list(enumerate([129,129,130,131,120,132,132,127,126,125,126],654))
            + list(enumerate([126,127,122,116,123,121,130,131,120,132,132,127,126,125,126],713))
            + list(enumerate([126,127,122,116,123,121,130,131,120,132,132,127,126,125,126]*3,816))
        ):
            alt = C.alternate(code)
            rs, outer = alt.rect_table()
            outer_count=10 if code in (453,454) else 11
            self.assertEqual((len(rs), len(outer)), (n, outer_count))
            if 816<=code<=860:
                from rectangles import KEEL_PAIRS,NARROWS
                mode,idx=divmod(code-816,15)
                before,calls=C.alternate(KEEL_PAIRS[idx]).rect_table()
                self.assertEqual(calls,outer)
                swaps={}
                for (u,a,b),(w,x,y) in zip(before,rs,strict=True):
                    self.assertEqual((u,a,len(b)),(w,x,len(y)))
                    if b!=y:
                        self.assertEqual(w,"THJ")
                        self.assertIn(a,("q","s"))
                        for s,t in NARROWS[mode]:
                            if s in b-y:
                                self.assertIn(t,y-b)
                                self.assertNotIn(s,swaps)
                                swaps[s]=t
                self.assertEqual(swaps,dict(NARROWS[mode]))
            if 713 <= code <= 727:
                from rectangles import KEEL_PAIRS
                before,calls = C.alternate(KEEL_PAIRS[code-713]).rect_table()
                self.assertEqual(calls,outer)
                diff = [(x,y) for x,y in zip(before,rs,strict=True) if x!=y]
                self.assertEqual(len(diff),1)
                (u,a,b),(w,c,d) = diff[0]
                self.assertEqual((u,a,w,c),("THJ","q","THJ","q"))
                self.assertEqual((len(b),len(d)),(19,19))
                self.assertEqual(b-d,{16388,8601,1321})
                self.assertEqual(d-b,{16046,6494,15685})
            if 654 <= code <= 664:
                source = (245, 245, 245, 249, 303, 654, 655, 244, 301, 429, 430)[code - 654]
                base, calls = C.alternate(source).rect_table()
                self.assertEqual(outer, calls)
                U, V = {15910, 12277}, {15953, 14328}
                S = {y for y in set(C.leaves[3]) & set(C.leaves[5]) if C.sign(y) == 1}
                self.assertEqual(len(S), 204)
                def unchanged(rows):
                    return [(w, a, b) for w, a, b in rows if isinstance(a, str)]
                self.assertEqual(unchanged(base), unchanged(rs))
                def lines(rows):
                    result = {}
                    for w, a, b in rows:
                        if isinstance(a, str):
                            continue
                        for x in a:
                            key = (w, x)
                            result[key] = result[key] | b if key in result else b
                    return result
                before, after = lines(base), lines(rs)
                def delta(left, right):
                    changes = {}
                    for key, t in left.items():
                        if t == right.get(key):
                            continue
                        cut = t - right.get(key, frozenset())
                        if cut:
                            changes[key] = cut
                    return changes
                removed = {(w, x): S for x in V for w in ("HGX", "HTG", "VVV")}
                extra = ("HGT", "HLG", "HRG", "HVV") if code == 654 else ("HLG", "HRL", "HRR", "HVV")
                added = {(w, x): S for x in V for w in extra}
                if code == 655:
                    removed.update({("VTT", x): S for x in U})
                    added.update({("VLT", x): S for x in U})
                if code >= 656:
                    T = (set(C.leaves[3]) & set(C.leaves[5])) - S
                    self.assertEqual(len(T), 114)
                    removed = {(w, x): T for x in V for w in ("THJ", "TLV", "VVV")}
                    added = {(w, x): T for x in U for w in ("THJ", "TLH")}
                    added.update({("HVV", x): T for x in V})
                self.assertEqual(delta(before, after), removed)
                self.assertEqual(delta(after, before), added)
            if code in (453,454):
                self.assertIn(("IXH","*"),outer)
                self.assertTrue({"IKH","ILH"}.isdisjoint(w for w,a in outer))
            for w, a, b in rs:
                self.assertTrue(box(b))
                if not isinstance(a, str):
                    self.assertTrue(box(a))
                for u, sym in outer:
                    if not sep(w, u):
                        self.assertIn(sym, "QS")
                        self.assertFalse(isinstance(a, str))
                        self.assertTrue((a <= E and b <= E) or (a <= O and b <= O))
            for (w, a, b), (u, c, d) in combinations(rs, 2):
                self.assertTrue(sep(w, u) or apart(a, c) or apart(b, d))
            for (w, a), (u, b) in combinations(outer, 2):
                self.assertTrue(sep(w, u) or a + b in ("PQ", "QP", "RS", "SR"))
            t = (("b", "b", 0, (0,), -1), "a", (0,), 0, -1)
            self.assertEqual(len(alt.plan(2, "p", t)), n + outer_count)
            for bad in [
                (("a", "b", 0, 0, -1), "a", 0, 0, -1),
                (t[0], "a", 0, -1, -1),
                (t[0], "a", 0, (0, 1), -1),
            ]:
                with self.assertRaises(AssertionError):
                    alt.plan(2, "p", bad)
            with self.assertRaises(AssertionError):
                alt.plan(1, "p", t)

    def product_comparisons(self):
        from decimal_surge import cells
        from custom_graph import align
        from reduced import EXITS
        from itertools import combinations
        from functools import cache
        import cuboids

        C = self.data[-1]
        E = set(map(align, C.doc["seed"]["N"]))
        O = set(map(align, C.doc["seed"]["A"] + C.doc["seed"]["D"]))
        escape = cells.box(EXITS)

        @cache
        def area(group):
            used = set()
            for v in group:
                q = cells.cells(v)
                self.assertTrue(used.isdisjoint(q))
                used.update(q)
            self.assertTrue(used and used.isdisjoint(escape))
            return used

        @cache
        def disjoint(a, b):
            return area(a).isdisjoint(area(b))

        @cache
        def parity(factors):
            possible = {0}
            for vs in factors:
                choices = [s for s, L in enumerate((E, O)) if vs <= L]
                possible = {s ^ t for s in choices for t in possible}
            return 0 in possible

        def separates(a, b):
            if len(a) > len(b):
                return separates(b, a)
            d = len(b) - len(a)
            if any(disjoint(a[i], b[i + d]) for i in range(1, len(a))):
                return True
            if isinstance(b[0], str):
                if d:
                    return False
                if isinstance(a[0], str):
                    return a[0] + b[0] in ("pq", "qp", "rs", "sr")
                return b[0] in ("q", "s") and a[0] <= E
            if isinstance(a[0], str):
                return a[0] in ("q", "s") and parity(b[: d + 1])
            return not d and disjoint(a[0], b[0])

        return area, separates

    def test_three_public_direct(self):
        from itertools import combinations
        import direct

        C = self.data[-1]
        area, separates = self.product_comparisons()
        for switch in (False, True):
            t = (("a", "b", 0, (0,), -1), "b", 0, (0, 1) if switch else 0, -1)
            for code, n in enumerate([138, 133, 131, 128], 83):
                alt = C.alternate(code)
                rows = direct.table(alt, code, switch)
                self.assertEqual(len(rows), n)
                if switch:
                    self.assertEqual(
                        len(
                            {
                                b[1]
                                for w, b in rows
                                if len(b) == 2 and b[0] in ("r", "s")
                            }
                        ),
                        1,
                    )
                for w, b in rows:
                    self.assertEqual(w[0], "*")
                    for a in b:
                        if not isinstance(a, str):
                            area(a)
                for (w, b), (u, d) in combinations(rows, 2):
                    if not any(x + y in projection.old.full for x, y in zip(w, u)):
                        self.assertTrue(separates(b, d))
                self.assertEqual(len(alt.plan(3, "0", t)), n)
                self.assertEqual(len(alt.plan(3, "0.0", t)), n + 1)
                for bad in [
                    (t[0], "b", 0, -1, -1),
                    (t[0], "a", 0, 0, -1),
                    (t[0], "b", (0, 0), 0, -1),
                    (("a", "b", 0, (0, 1), -1), "b", 0, 0, -1),
                ]:
                    with self.assertRaises(AssertionError):
                        alt.plan(3, "0", bad)
                with self.assertRaises(AssertionError):
                    alt.plan(3, "p", t)
                with self.assertRaises(AssertionError):
                    alt.plan(2, "0", t)

    def test_four_public_direct(self):
        from itertools import combinations
        import direct

        C = self.data[-1]
        area, separates = self.product_comparisons()
        for switch in (False, True):
            ab = ("a", "b", 0, (0,), -1)
            abb = (ab, "b", (0,), 0, -1)
            t = (abb, "b", 0, (0, 1) if switch else 0, -1)
            for code, n in enumerate([316, 307, 305, 299] * 2, 87):
                alt = C.alternate(code)
                rows = direct.table(alt, code, switch)
                self.assertEqual(len(rows), n)
                if switch:
                    self.assertEqual(
                        len(
                            {
                                b[1]
                                for w, b in rows
                                if len(b) == 2 and b[0] in ("r", "s")
                            }
                        ),
                        1,
                    )
                for w, b in rows:
                    self.assertEqual(w[0], "*")
                    for a in b:
                        if not isinstance(a, str):
                            area(a)
                for (w, b), (u, d) in combinations(rows, 2):
                    if not any(x + y in projection.old.full for x, y in zip(w, u)):
                        self.assertTrue(separates(b, d))
                self.assertEqual(len(alt.plan(4, "0", t)), n)
                self.assertEqual(len(alt.plan(4, "0.0", t)), n + 1)
                for bad in [
                    (ab, "b", 0, 0, -1),
                    (abb, "a", 0, 0, -1),
                    ((ab, "b", 0, (0, 1), -1), "b", 0, 0, -1),
                ]:
                    with self.assertRaises(AssertionError):
                        alt.plan(4, "0", bad)
                with self.assertRaises(AssertionError):
                    alt.plan(4, "1", t)
                with self.assertRaises(AssertionError):
                    alt.plan(3, "0", t)

    def test_public_path(self):
        from itertools import combinations
        import direct

        C = self.data[-1]
        area, separates = self.product_comparisons()
        for switch in (False, True):
            for code, n in enumerate(
                [201, 201, 194, 194] + [428, 428, 417, 417] * 2, 95
            ):
                k = 3 if code < 99 else 4
                t = ("a", "b", (0,), 0, -1)
                if k == 4:
                    t = (t, "b", 0, 0, -1)
                t = (t, "b", 0, (0, 1) if switch else 0, -1)
                alt = C.alternate(code)
                rows = direct.table(alt, code, switch)
                self.assertEqual(len(rows), n)
                if switch:
                    self.assertEqual(
                        len(
                            {
                                b[1]
                                for w, b in rows
                                if len(b) == 2 and b[0] in ("r", "s")
                            }
                        ),
                        1,
                    )
                for w, b in rows:
                    self.assertEqual(w[0], "*")
                    for a in b:
                        if not isinstance(a, str):
                            area(a)
                for (w, b), (u, d) in combinations(rows, 2):
                    if not any(x + y in projection.old.full for x, y in zip(w, u)):
                        self.assertTrue(separates(b, d))
                self.assertEqual(len(alt.plan(k, "0", t)), n)
                self.assertEqual(len(alt.plan(k, "0.0", t)), n + 1)
                with self.assertRaises(AssertionError):
                    alt.plan(k, "1", t)
                with self.assertRaises(AssertionError):
                    alt.plan(7 - k, "0", t)

    def audit_mast(self,C,only_ocean=False):
        import balanced
        from functools import cache
        from collections import Counter
        from itertools import product
        area,_=self.product_comparisons()

        @cache
        def explicit(x,y):
            return area(x).isdisjoint(area(y))

        @cache
        def expand(i):
            op,args=C.nodes[i]
            if op=="sum":
                return tuple(q for j in args for q in expand(j))
            if op=="product":
                return tuple(x+y for x,y in product(*map(expand,args)))
            if op=="filter":
                return tuple((("filter",args[1],q),) for q in expand(args[0]))
            return ((i,),)

        def forms(rows):
            return Counter((w,q) for w,node in rows for q in expand(node))

        for opt,(k,base,switch,second) in enumerate(balanced.LIGHTHOUSE,1033):
            alt=C.alternate(opt)
            final,steps=balanced.layered(alt,k,switch,second,base,opt)
            for before,after,swaps in steps:
                if before!=after:
                    self.assertTrue(balanced.final_cover(alt,k,before,after,area,explicit,swaps))
                if switch:
                    width=k-1 if 134<=base<150 else balanced.boundary_at(k)
                    for (_,b),(_,d) in zip(before,after,strict=True):
                        if b[0] in ("r"+str(width),"s"+str(width)):
                            self.assertEqual(b,d)
            self.assertEqual(steps[-1][1],final)
            t=balanced.shape(k,switch,second)
            for h in ("0","1.0"):
                self.assertEqual(forms(alt.plan(k,h,t)),forms(balanced.plan(alt,k,h,t,packed=False)))
            expand.cache_clear()
        if only_ocean:
            return
        for opt in range(869,1033):
            k,base,switch,second=balanced.LIGHTHOUSE[(opt-869)%41]
            alt=C.alternate(opt)
            before,final,swaps=balanced.narrows(alt,k,switch,second,base,opt)
            if before!=final:
                self.assertTrue(balanced.final_cover(alt,k,before,final,area,explicit,swaps))
            t=balanced.shape(k,switch,second)
            for h in ("0","1.0"):
                self.assertEqual(forms(alt.plan(k,h,t)),forms(balanced.plan(alt,k,h,t,packed=False)))
            expand.cache_clear()
        for opt,(k,base) in enumerate(balanced.RELAY,801):
            alt=C.alternate(opt)
            t=balanced.relay_shape(k)
            before=balanced.relay(alt,k,base)
            final=balanced.processed(alt,k,base,1)
            self.assertEqual(len(before),{5:226,6:598,7:1594}[k])
            self.assertTrue(balanced.final_cover(alt,k,before,final,area,explicit))
            for (_,b),(_,d) in zip(before,final,strict=True):
                self.assertEqual(b[0],d[0])
                if k>5 and b[1] in ("r"+str(k-3),"s"+str(k-3)):
                    self.assertEqual(b,d)
            for h in ("d","d.0"):
                restored=balanced.relay_plan(alt,k,h,t,base,0)
                self.assertEqual(forms(C.alternate(base).plan(k,h,t)),forms(restored))
                self.assertEqual(forms(alt.plan(k,h,t)),forms(balanced.relay_plan(alt,k,h,t,base,1)))
            expand.cache_clear()

        for opt,(k,base,switch,second) in enumerate(balanced.MAST,804):
            alt=C.alternate(opt)
            t=balanced.shape(k,switch,second)
            before=(balanced.table(alt,k,switch,second,base) if k==8
                    else balanced.generate(alt,k,switch,second))
            final=balanced.widened(alt,k,switch,second,base,opt)
            self.assertTrue(balanced.final_cover(alt,k,before,final,area,explicit))
            if switch:
                prefix=str(balanced.boundary_at(k))
                for (_,b),(_,d) in zip(before,final,strict=True):
                    if b[0] in ("r"+prefix,"s"+prefix):
                        self.assertEqual(b,d)
            if k>=9:
                original=C.alternate(7 if switch else 0)
                self.assertEqual(forms(original.plan(k,"0",t)),forms(balanced.plan(alt,k,"0",t,True)))
            for h in ("0","1.0"):
                self.assertEqual(forms(alt.plan(k,h,t)),forms(balanced.plan(alt,k,h,t,packed=False)))
                expand.cache_clear()

    def test_balanced(self):
        self.audit_mast(self.data[-1])
        import balanced
        from custom_graph import align
        from collections import Counter
        from functools import cache
        from itertools import product

        C = self.data[-1]
        area, _ = self.product_comparisons()
        E = set(map(align, C.doc["seed"]["N"]))
        O = set(map(align, C.doc["seed"]["A"] + C.doc["seed"]["D"]))

        @cache
        def explicit(a, b):
            return area(a).isdisjoint(area(b))

        @cache
        def possible(b):
            parity = {0}
            for a in b:
                parity = {u ^ v for u in parity for v, L in enumerate((E, O)) if a <= L}
            return 0 in parity

        def apart(b, d):
            i = 0
            for y in d:
                if type(y) == str:
                    j = i + int(y[1:])
                    if y[0] in ("q", "s") and possible(b[i:j]):
                        return True
                    i = j
                else:
                    if explicit(b[i], y):
                        return True
                    i += 1
            return False

        @cache
        def expand(i):
            op, args = C.nodes[i]
            if op == "sum":
                return tuple(q for j in args for q in expand(j))
            if op == "product":
                return tuple(x + y for x, y in product(*map(expand, args)))
            if op == "filter":
                return tuple((("filter", args[1], q),) for q in expand(args[0]))
            return ((i,),)

        def forms(rows):
            return Counter((w, q) for w, i in rows for q in expand(i))

        from math import prod

        def volumes(rows):
            totals = Counter()
            for w, b in rows:
                if any(isinstance(x, str) for x in b):
                    totals[(w, b)] += 1
                else:
                    totals[w] += prod(map(len, b))
            return totals

        @cache
        def expanded(row):
            return tuple(z for x in row for z in ([x] + ([None]*(int(x[1:])-1) if type(x)==str else [])))

        @cache
        def fixed_even(seq):
            return all(type(y)==frozenset for y in seq) and possible(seq)

        def cells_separate(b,d):
            left,right=expanded(b),expanded(d)
            for i,(a,c) in enumerate(zip(left,right,strict=True)):
                if type(a)==frozenset and type(c)==frozenset and explicit(a,c):
                    return True
                if type(a)==str and type(c)==str and a[1:]==c[1:] and {a[0],c[0]} in ({"p","q"},{"r","s"}):
                    return True
                if type(a)==str and a[0] in "qs" and fixed_even(right[i:i+int(a[1:])]):
                    return True
                if type(c)==str and c[0] in "qs" and fixed_even(left[i:i+int(c[1:])]):
                    return True
            return False

        for option,(n,base,switch,second) in enumerate(balanced.LIGHTHOUSE,760):
            alt=C.alternate(option)
            before=(balanced.table(alt,n,switch,second,base) if n==3 else
                    balanced.redirected(alt,n,switch,second,base,option-41))
            final=balanced.illuminated(alt,n,switch,second,base,option)
            substitutions={16388:16046,8601:6494,1321:15685}
            switch_width=n-1 if 134<=base<150 else balanced.boundary_at(n)
            changed=0
            for (w,b),(v,d) in zip(before,final,strict=True):
                self.assertEqual(w,v)
                if b==d:
                    continue
                changed+=1
                self.assertTrue(any(isinstance(y,str) for y in d))
                self.assertEqual(len(expanded(d)),n)
                if switch:
                    self.assertNotIn(d[0],("r"+str(switch_width),"s"+str(switch_width)))
                for x,y in zip(b,d,strict=True):
                    if isinstance(x,str) or isinstance(y,str):
                        self.assertEqual(x,y)
                        continue
                    self.assertEqual(len(x),len(y))
                    self.assertTrue(area(y))
                    self.assertTrue((x-y)<=substitutions.keys())
                    self.assertEqual({substitutions[z] for z in x-y},y-x)
                self.assertEqual(final.count((v,d)),1)
                for u,f in final:
                    if (v,d)!=(u,f) and not any(x+y in projection.old.full for x,y in zip(u,v,strict=True)):
                        self.assertTrue(cells_separate(d,f))
            self.assertGreater(changed,0)
            t=balanced.shape(n,switch,second)
            for h in ("0","1.0"):
                self.assertEqual(forms(alt.plan(n,h,t)),forms(balanced.plan(alt,n,h,t,packed=False)))

        for option,(n,base,switch,second) in enumerate(balanced.KEEL,728):
            alt = C.alternate(option)
            before = balanced.table(alt,n,switch,second,base)
            final = balanced.redirected(alt,n,switch,second,base,option)
            self.assertEqual(volumes(before),volumes(final))
            mapping = {16388:16046,8601:6494,1321:15685}
            changed = 0
            for (w,b),(v,d) in zip(before,final,strict=True):
                self.assertEqual(w,v)
                if b==d:
                    continue
                changed += 1
                self.assertTrue(all(type(y)==frozenset for y in d))
                for a,c in zip(b,d,strict=True):
                    self.assertEqual(len(a),len(c))
                    self.assertTrue(area(c))
                    self.assertTrue((a-c)<=mapping.keys())
                    self.assertEqual({mapping[x] for x in a-c},c-a)
                for u,f in final:
                    if (v,d)!=(u,f) and not balanced.separate(v,u):
                        self.assertTrue(apart(d,f))
            self.assertGreater(changed,0)
            t = balanced.shape(n,switch,second)
            for h in ("0","1.0"):
                self.assertEqual(forms(alt.plan(n,h,t)),forms(balanced.plan(alt,n,h,t,packed=False)))

        for option, (key, mode, size, count) in enumerate(balanced.INLET, 686):
            n, base, switch, second = key
            alt = C.alternate(option)
            boxes, prior = balanced.edited(alt, n, switch, second, base)
            final, added = balanced.inset(alt, n, base, switch, second, option)
            self.assertEqual((len(final), len(added)), (size, count))
            if 134 <= base < 150:
                axes = sum((x == "b") != (i == 0) for i,x in enumerate(second))
            else:
                axes = n if base in (130,132) else n-1
            volume = axes * 2 * (318**(n-1) - 204**(n-1))
            expected = volumes(boxes)
            if mode & 1:
                expected["JZ"] -= volume
                expected["IZ"] += volume
                expected["LZ"] += volume
            if mode & 2:
                expected["LV"] -= volume
                expected["LH"] += volume
            self.assertEqual(volumes(final), expected)
            counts = Counter(final)
            self.assertTrue(all(counts[t] == 1 for t in (*added,*prior)))
            W = set(C.leaves[3]) & set(C.leaves[5])
            S = {x for x in W if C.sign(x) == 1}
            for w,b in added:
                self.assertIn(w, ("VV","IZ","LZ","LH"))
                self.assertEqual(sum(a == W-S for a in b), 1)
                if w == "VV":
                    self.assertIn(frozenset((13158,14733)), b)
                for x in b:
                    area(x)
                for u,d in final:
                    if (w,b) != (u,d):
                        self.assertTrue(balanced.separate(w,u) or apart(b,d))
            t=balanced.shape(n,switch,second)
            for h in ("0","1.0"):
                self.assertEqual(forms(alt.plan(n,h,t)),forms(balanced.plan(alt,n,h,t,packed=False)))
            expand.cache_clear()

        for option, (key, mode, size, count) in enumerate(balanced.BAY, 499):
            n, base, switch, second = key
            alt = C.alternate(option)
            boxes, prior = balanced.edited(alt, n, switch, second, base)
            final, added = balanced.extend(alt, n, base, switch, second, option)
            self.assertEqual((len(final), len(added)), (size, count))
            self.assertFalse(Counter(prior) - Counter(added))
            expected = volumes(boxes)
            per_axis = 2 * (318 ** (n - 1) - 204 ** (n - 1))
            if option >= 505:
                total = 3 * 6 * 2 * 318**2
                expected["KH"] -= total
                expected["LH"] -= total
                expected["XH"] += total
            for i in range(n if mode>=0 else 0):
                for word in "VK KK KZ LK IK JZ VV".split():
                    expected[word] -= per_axis
                for word in "VR VV XW".split():
                    expected[word] += per_axis
                pair = mode == 1 or (mode == 2 and i == n - 1)
                for word in (("IK", "IZ") if pair else ("IW",)):
                    expected[word] += per_axis
            self.assertEqual(volumes(final), expected)
            for w,b in added:
                self.assertEqual(len(w),2)
                self.assertTrue(set(w)<=set("*BHVTIGXLJRKYZW"))
                for x in b:area(x)
                for u,d in final:
                    if (w,b)==(u,d):continue
                    self.assertTrue(balanced.separate(w,u) or apart(b,d))
            t=balanced.shape(n,switch,second)
            for h in ("0","1.0"):
                self.assertEqual(forms(alt.plan(n,h,t)),forms(balanced.plan(alt,n,h,t,packed=False)))
            expand.cache_clear()

        for option,(key,changes) in (
            list(enumerate(balanced.COVE,455)) + list(enumerate(balanced.HARBOR,665))
        ):
            n,base,switch,second=key
            alt=C.alternate(option)
            boxes,prior=balanced.edited(alt,n,switch,second,base)
            final,added=balanced.revised(alt,n,switch,second,base,option)
            self.assertEqual(Counter(final)-Counter(added),Counter(boxes)-Counter(prior))
            counts = Counter(final)
            self.assertTrue(all(counts[t] == 1 for t in added))
            for w,b in added:
                self.assertEqual(len(w),2)
                self.assertTrue(set(w)<=set("*BHVTIGXLJRKYZW"))
                for x in b:area(x)
                for u,d in final:
                    if (w,b)==(u,d):continue
                    self.assertTrue(balanced.separate(w,u) or apart(b,d))
            t=balanced.shape(n,switch,second)
            for h in ("0","1.0"):
                self.assertEqual(forms(alt.plan(n,h,t)),forms(balanced.plan(alt,n,h,t,packed=False)))
            expand.cache_clear()

        for n in (3, 4):
            for word in map("".join, product("ab", repeat=n)):
                for switch in (False, True):
                    t = balanced.shape(n, switch, word)
                    for j in [0, 8] if switch else [0]:
                        comp = C.alternate(134 + j)
                        old = C.alternate(7 if j else 0)
                        for h in ("0", "1.0"):
                            self.assertEqual(
                                forms(old.plan(n, h, t)),
                                forms(balanced.plan(comp, n, h, t, True)),
                            )
                        expand.cache_clear()
                    F = (word[0] == "b") + word[1:].count("a")
                    for mode in range(8):
                        alt = C.alternate(134 + mode)
                        boxes = balanced.table(alt, n, switch, word, 134 + mode)
                        fresh = balanced.edited(C, n, switch, word, 134 + mode)[1]
                        self.assertEqual(
                            len(fresh),
                            (10 if mode < 6 else 11) * F
                            + [0, 4, 5, 11, 11, 11, 4, 11][mode] * (n - F),
                        )
                        for w, b in boxes:
                            for a in b:
                                if type(a) != str:
                                    area(a)
                        for w, b in fresh:
                            self.assertEqual(boxes.count((w, b)), 1)
                            for u, d in boxes:
                                if (w, b) != (u, d) and not any(
                                    x + y in projection.old.full for x, y in zip(w, u)
                                ):
                                    self.assertTrue(apart(b, d))
                        self.assertTrue(alt.plan(n, "1.0", t))
                        if switch:
                            self.assertTrue(C.alternate(142 + mode).plan(n, "0", t))
                        with self.assertRaises(AssertionError):
                            alt.plan(n, "p", t)
                        with self.assertRaises(AssertionError):
                            alt.plan(n, "0", (t[0], t[1], t[2], -1, -1))

        for name, start in (("stub", 160), ("join", 168)):
            t = balanced.shape(4, False, name)
            for code in range(start, start + 8):
                comp = C.alternate(code)
                for h in ("0", "1.0"):
                    self.assertEqual(
                        forms(C.plan(4, h, t)),
                        forms(balanced.plan(comp, 4, h, t, True)),
                    )
                    expand.cache_clear()
                boxes = balanced.table(comp, 4, False, name, code)
                inserted = balanced.edited(C, 4, False, name, code)[1]
                self.assertEqual(
                    len(inserted), [10, 22, 25, 43, 43, 43, 23, 44][code % 8]
                )
                for w, b in boxes:
                    for a in b:
                        if type(a) != str:
                            area(a)
                for w, b in inserted:
                    self.assertEqual(boxes.count((w, b)), 1)
                    for u, d in boxes:
                        if (w, b) != (u, d) and not any(
                            x + y in projection.old.full for x, y in zip(w, u)
                        ):
                            self.assertTrue(apart(b, d))
                self.assertTrue(comp.plan(4, "1.0", t))
                with self.assertRaises(AssertionError):
                    comp.plan(
                        4,
                        "0",
                        balanced.shape(4, False, "join" if name == "stub" else "stub"),
                    )
                with self.assertRaises(AssertionError):
                    comp.plan(4, "p", t)
        for n, counts in [
            (4, []),
            (9, []),
            (10, []),
            (7, [[4931, 4910]]),
            (8, [[14093, 14065]]),
            (5, [[745, 735, 733, 726], [829, 824, 825, 821]]),
            (6, [[1955, 1940, 1939, 1928], [2293, 2287, 2289, 2284]]),
        ]:
            for switch, second in [
                (sw, sec) for size, sw, sec in balanced.first_shapes if n == size
            ] + (
                []
                if n == 4
                else [(True, "a"), (True, "b"), (False, "b")]
                if n == 9
                else [(False, "b")]
                if n == 10
                else [
                    (True, True),
                    (False, True),
                    (False, False),
                    (False, 2),
                ]
            ):
                mixed = second == 2
                if mixed and n == 8:
                    continue
                if n >= 7 and not second:
                    continue
                t = balanced.shape(n, switch, second)
                leading = (n, switch, second) in balanced.first_shapes
                compiler = (
                    C.alternate(130) if leading else C.alternate(113) if mixed else C
                )
                for h in ("0", "1.0"):
                    old = C.alternate(7 if switch else 0)
                    self.assertEqual(
                        forms(old.plan(n, h, t)),
                        forms(balanced.plan(compiler, n, h, t, True)),
                    )
                expand.cache_clear()
                if leading:
                    nums = {
                        (4, "chain"): [364, 355, 476, 476],
                        (4, "split"): [328, 319, 440, 440],
                        (5, "partial"): [868, 854, 1043, 1043],
                        (5, "full"): [762, 748, 937, 937],
                        (6, "full"): [1976, 1956, 2228, 2228],
                        (7, "full"): [4954, 4927, 5297, 5297],
                    }
                    checks = list(enumerate(nums[n, second], 130))
                elif n >= 9:
                    checks = [
                        (119, 92719 if n == 10 else 35870 if second == "a" else 35847)
                    ]
                else:
                    checks = list(
                        enumerate(
                            {5: [851, 841], 6: [2099, 2084], 7: [5171, 5150]}[n]
                            if mixed
                            else counts[int(not second)],
                            113 if mixed else 111 if n >= 7 else 107,
                        )
                    )
                    if second:
                        count = (
                            {5: 991, 6: 2309, 7: 5465}[n]
                            if mixed
                            else {5: 885, 6: 2165, 7: 5225, 8: 14485}[n]
                        )
                        checks.extend(
                            (code, count)
                            for code in ((117, 118) if mixed else (115, 116))
                        )
                        extra = {
                            (5, False): [743, 799, 789, 939, 939],
                            (5, True): [849, 905, 895, 1045, 1045],
                            (6, False): [1940, 2020, 2005, 2230, 2230],
                            (6, True): [2084, 2164, 2149, 2374, 2374],
                            (7, False): [4899, 5007, 4986, 5301, 5301],
                            (7, True): [5139, 5247, 5226, 5541, 5541],
                            (8, False): [14040, 14180, 14152, 14572, 14572],
                        }
                        checks.extend(enumerate(extra[n, mixed], 125 if mixed else 120))
                        checks.extend(
                            enumerate(
                                [v + 1 for v in extra[n, mixed]], 155 if mixed else 150
                            )
                        )
                if n in (5, 6, 7) and not leading and second:
                    first = 260 if mixed else 256
                    checks.extend(
                        (first + i, extra[n, mixed][1] + (i % 2)) for i in range(4)
                    )
                if leading:
                    a, _, b, _ = nums[n, second]
                    checks.extend(enumerate((a + n, a + n, b), 264))
                elif 5 <= n <= 7 and second:
                    for start in [273] if mixed else [267, 270]:
                        a, b = extra[n, mixed][1], extra[n, mixed][3]
                        shift = int(start == 270)
                        checks.extend(
                            enumerate(
                                (a + n - 1 + shift, a + n - 1 + shift, b + shift), start
                            )
                        )
                for code, count in checks:
                    alt = C.alternate(code)
                    boxes = balanced.table(alt, n, switch, second, code)
                    self.assertEqual(len(boxes), count)
                    fresh = balanced.edited(C, n, switch, second, code)[1]
                    self.assertEqual(
                        len(fresh),
                        (5 if code % 3 != 2 else 11) * (n if leading else n - 1)
                        + (0 if leading else 11 if 270 <= code <= 272 else 10)
                        if code >= 264
                        else 10 + code % 2 + 4 * (n - 1)
                        if code >= 256
                        else (4 if code < 132 else 11) * n
                        if leading
                        else (11 if code >= 150 else 10)
                        + [0, 4, 4, 11, 11][code % 5] * (n - 1)
                        if code >= 120
                        else (11 if 115 <= code <= 118 else 4)
                        * (n if second == "a" else n - 1 if second else 2),
                    )
                    for w, b in boxes:
                        for a in b:
                            if type(a) != str:
                                area(a)
                    for w, b in fresh:
                        self.assertEqual(boxes.count((w, b)), 1)
                        for u, d in boxes:
                            if (w, b) == (u, d):
                                continue
                            if not any(
                                x + y in projection.old.full for x, y in zip(w, u)
                            ):
                                self.assertTrue(apart(b, d))
                    self.assertTrue(alt.plan(n, "1.0", t))
                    if n >= 7:
                        self.assertEqual(
                            forms(alt.plan(n, "1.0", t)),
                            forms(balanced.plan(alt, n, "1.0", t, packed=False)),
                        )
                        expand.cache_clear()
                    with self.assertRaises(AssertionError):
                        alt.plan(n, "p", t)
                    with self.assertRaises(AssertionError):
                        alt.plan(n, "0", (t[0], "a", 0, 0, -1))
                    with self.assertRaises(AssertionError):
                        alt.plan(11 - n, "0", t)

    def test_wider_prefix(self):
        from itertools import combinations
        import cuboids
        from functools import cache

        @cache
        def private(w, v):
            return any(x + y in projection.old.full for x, y in zip(w, v))

        expected = {
            3: [322, 348, 323, 322, 348, 324, 324, 321, 347, 322, 321, 347, 314],
            4: [812, 894, 815, 812, 894, 816, 816, 811, 893, 814, 811, 893, 798],
            5: [
                2195,
                2442,
                2201,
                2195,
                2442,
                2202,
                2202,
                2194,
                2441,
                2200,
                2194,
                2441,
                2174,
            ],
        }

        C = self.data[-1]
        area, separates = self.product_comparisons()
        for k, counts in [
            (3, [293, 288, 316, 311, 289, 285]),
            (4, [768, 759, 803, 794, 761, 754]),
            (5, [2134, 2120, 2183, 2169, 2124, 2113]),
        ]:
            t = "b"
            for _ in range(k - 1):
                t = (t, "b", (0,), 0, -1)
            extra = (
                [323, 324, 322, 314, 313, 323]
                if k == 3
                else [815, 816, 814, 798, 797, 815]
            )
            if k == 5:
                extra = [2201, 2202, 2200, 2174, 2173, 2201]
            for code, n in (
                list(enumerate(counts, 276 if k == 5 else 77))
                + list(enumerate(extra, 282 if k == 5 else 250))
                + list(enumerate(expected[k], 288))
                + list(enumerate({3:[390,323,323,388],4:[1017,815,815,1015],5:[2810,2201,2201,2808]}[k],435))
                + [(i, size) for start in (705,861) for i,(width,_,size,_) in enumerate(cuboids.JETTY,start) if width==k]
                + list(enumerate({3: (347, 410, 359, 369), 4: (893, 1071, 929, 949), 5: (2441, 2951, 2556, 2584)}[k],439))
            ):
                alt = C.alternate(code)
                boxes = cuboids.checked(alt, k, code)
                self.assertEqual(len(boxes), n)
                if code >= 705:
                    if code>=861:
                        width,_,_,_=cuboids.JETTY[code-861]
                        parent=705+code-861
                        count=(36,36,36,122,122,400,400,1356)[code-861]
                    else:
                        width, parent, _, count = cuboids.JETTY[code-705]
                    self.assertEqual(width,k)
                    before = cuboids.checked(C.alternate(parent),k,parent)
                    mapping = {14328:12277,15953:15910} if code>=861 else {16388:16046, 8601:6494, 1321:15685}
                    moved = 0
                    for (u,x),(w,y) in zip(before,boxes,strict=True):
                        self.assertEqual(u,w)
                        for a,b in zip(x,y,strict=True):
                            if a == b:
                                continue
                            self.assertIsInstance(a,frozenset)
                            self.assertIsInstance(b,frozenset)
                            self.assertEqual(len(a),len(b))
                            self.assertTrue((a-b) <= mapping.keys())
                            self.assertEqual({mapping[v] for v in a-b}, b-a)
                            moved += len(a-b)
                    self.assertEqual(moved,count)
                for w, b in boxes:
                    for group in b:
                        if not isinstance(group, str):
                            area(group)
                for (w, b), (v, d) in combinations(boxes, 2):
                    if not private(w, v):
                        self.assertTrue(separates(b, d))
                self.assertEqual(len(alt.plan(k, "p", (t, "a", 0, (0,), -1))), n)
                for bad in [
                    (t, "a", 0, -1, -1),
                    (t, "a", 0, (0, 0), -1),
                    (t, "a", 0, 0, 0),
                    ("b", "a", 0, 0, -1),
                ]:
                    with self.assertRaises(AssertionError):
                        alt.plan(k, "p", bad)
                with self.assertRaises(AssertionError):
                    alt.plan(k, "base.0", (t, "a", 0, 0, -1))

    def test_short_projection(self):
        from itertools import combinations

        C = self.data[-1]
        expected = [
            "IHB",
            "IXH",
            "BIH",
            "BBB",
            "GVB",
            "THK",
            "VVV",
            "HXR",
            "HKZ",
            "TVJ",
            "VBY",
            "VIR",
            "VJZ",
            "XXV",
        ]
        self.assertEqual(len(C.doc["inner"][0]), 18)
        for code in range(42, 49):
            alt = C.alternate(code)
            self.assertEqual(alt.doc["inner"][0], expected)
            for u, vv in combinations(expected, 2):
                self.assertTrue(
                    any(a + b in projection.old.full for a, b in zip(u, vv))
                )
            with self.assertRaises(AssertionError):
                alt.plan(1, "small.0", None)
            with self.assertRaises(AssertionError):
                alt.plan(2, "p", None)
            for tag, ts in self.data[1][0]:
                if tag == "p":
                    self.assertTrue(alt.plan(1, tag, ts[0]))
                    break
        self.assertEqual(len(C.doc["inner"][0]), 18)

    def test_bad_slice(self):
        raw = json.loads(v.schedule.read_bytes())
        j = next(
            i for i, (h, _) in enumerate(raw["tables"][1]) if h.startswith("base.")
        )
        for val in [True, 0, 22, 42, "24"]:
            raw["continuations"][1][j]["branch"] = val
            with self.assertRaises(AssertionError):
                validate(raw)
        for k, h in [(1, "base.0"), (2, "base"), (2, "small.0"), (3, "base.0")]:
            with self.assertRaises(AssertionError):
                self.data[-1].alternate(23).plan(k, h, None)

    def test_repacked_cells(self):
        from decimal_surge import cells
        from reduced import EXITS
        from itertools import combinations

        C = self.data[-1]
        for branch in range(14, 23):
            alt = C.alternate(branch)
            rows = alt.repacked()
            self.assertEqual(rows[-1], ("**", C.idiso))
            self.assertEqual(
                alt.plan(1, "small.0", None), [(w, alt.atom(i)) for w, i in rows]
            )
            boxes = {}
            for w, i in rows:
                self.assertNotIn(w, boxes)
                occupied = set()
                for vtx in C.leaves[i]:
                    area = cells.cells(vtx)
                    self.assertTrue(area.isdisjoint(occupied))
                    occupied.update(area)
                self.assertTrue(occupied.isdisjoint(cells.box(EXITS)))
                boxes[w] = occupied
            for w, u in combinations(boxes, 2):
                if not any(a + b in projection.old.full for a, b in zip(w, u)):
                    self.assertTrue(boxes[w].isdisjoint(boxes[u]))
            for vtx, (_, after) in projection.replacements(branch).items():
                self.assertEqual({w for w, i in rows if vtx in C.leaves[i]}, set(after))

    def test_invalid_repack(self):
        raw = json.loads(v.schedule.read_bytes())
        pos = next(i for i, (h, _) in enumerate(raw["tables"][0]) if h == "small.0")
        for bad in [True, 0, 13, 23, "15"]:
            raw["continuations"][0][pos]["branch"] = bad
            with self.assertRaises(AssertionError):
                validate(raw)
        for k, h in [(2, "small.0"), (1, "small"), (1, "base.0")]:
            with self.assertRaises(AssertionError):
                self.data[-1].alternate(14).plan(k, h, None)

    def test_branch_index(self):
        raw = json.loads(v.schedule.read_bytes())
        idx = next(
            (k, j)
            for k, row in enumerate(raw["tables"])
            for j, (tag, _) in enumerate(row)
            if tag.split(".")[0] not in ("base", "small")
        )
        k, j = idx
        for bad in (True, -1, "1", 14, 1.0, 1074):
            raw["continuations"][k][j]["branch"] = bad
            with self.assertRaises(AssertionError):
                validate(raw)

    def test_shared_suffix(self):
        C = self.data[-1]
        policy = json.loads(v.schedule.read_bytes())["continuations"]
        changed = 0
        for k, (row, selection) in enumerate(zip(self.data[1], policy, strict=True), 1):
            for (h, ts), r in zip(row, selection, strict=True):
                branch = r.get("branch", 0)
                if not 7 <= branch < 14:
                    continue
                before = C.alternate(branch - 7).plan(k, h, ts[0])
                after = C.alternate(branch).plan(k, h, ts[0])
                changed += before != after
        self.assertGreater(changed, 0)
        by_child = {}
        for op, args in C.nodes:
            if op != "filter":
                continue
            child, flag = args
            self.assertIn(flag, (0, 1, 2, 3))
            if flag >= 2:
                by_child.setdefault(child, set()).add(flag)
        self.assertTrue(by_child)
        for flags in by_child.values():
            self.assertEqual(flags, {2, 3})

    def test_assembly(self):
        C = self.data[-1]
        policy = json.loads(v.schedule.read_bytes())["continuations"]
        counts = set()
        changed = 0
        for k, (row, selection) in enumerate(zip(self.data[1], policy, strict=True), 1):
            for (h, ts), r in zip(row, selection, strict=True):
                branch = r.get("branch", 0)
                if 0 < branch < 14:
                    alt = C.alternate(branch)
                    counts.add(branch)
                    self.assertIs(alt.nodes, C.nodes)
                    self.assertIs(alt.leaves, C.leaves)
                    before = C.plan(k, h, ts[0])
                    after = alt.plan(k, h, ts[0])
                    self.assertEqual([w for w, i in before], [w for w, i in after])
                    changed += before != after
        self.assertTrue(counts)
        self.assertGreater(changed, 0)

    def test_transfers(self):
        from decimal_surge import cells
        from two_columns import first
        from reduced import EXITS
        from itertools import combinations

        C = self.data[-1]
        rows = C.doc["inner"][0]
        self.assertEqual(rows[10], "TVK")
        before = set(C.leaves[first[10]])
        after = set(C.leaves[C.first[10]])
        self.assertEqual(before - after, {14328, 15953})
        self.assertEqual(after - before, {12277, 15910})
        blocked = cells.box(C.iso | EXITS)
        for x in after - before:
            self.assertTrue(cells.cells(x).isdisjoint(blocked))
            self.assertTrue(cells.cells(x).isdisjoint(cells.box(after - {x})))
        boxes = [cells.box(C.leaves[i]) for i in C.first]
        required = set()
        for j, i in combinations(range(len(rows)), 2):
            a, b, c = rows[i]
            x, y, z = rows[j]
            if c + z in projection.old.full or boxes[i].isdisjoint(boxes[j]):
                continue
            self.assertIn(b + y, projection.old.full)
            if a + x in projection.old.full:
                required.add((i, j))
        self.assertEqual(required, {(10, 6), (10, 8)})
        self.assertEqual(required, C.transferred)

    def test_every_sign_code(self):
        from itertools import product

        for i, x in enumerate(product((-1, 0, 1), repeat=4)):
            self.assertEqual(i, sum((u + 1) * 3 ** (3 - j) for j, u in enumerate(x)))
            for q in range(4):
                self.assertEqual(x[q:] + x[:q], tuple(x[(r + q) % 4] for r in range(4)))


if __name__ == "__main__":
    run(here if len(sys.argv) == 2 else Path(sys.argv[2]), sys.argv[1])
