"""Relay projections and guarded substitutions in the two-block direct table."""
from functools import cache
from itertools import combinations, product
from custom_graph import old, size, rules, EXTRA, atom_ids, SPECIAL
from completion import Graph as Original
from reduced import EXITS, decode
from two_columns import first

ADDITIONS = ((8601, 6494), (1321, 15685))


class Relay(Original):
    def __init__(self, doc, short, sign):
        super().__init__(doc, short, sign)
        self.exchanged = set()
        self.project = prepare(doc, self)
        self.first = list(first)
        public = self.leaves
        changed = set(public[first[10]])
        for y, x in ((14328, 12277), (15953, 15910)):
            assert y in changed and old.hood(x) & changed == {y}
            assert old.hood(x).isdisjoint(self.iso | EXITS)
            changed.remove(y)
            changed.add(x)
        assert len(changed) == len(public[first[10]])
        assert all(old.hood(x) & changed == {x} for x in changed)
        self.first[10] = len(public)
        public.append(frozenset(changed))
        added = set()
        for i, w in enumerate(doc["inner"][0]):
            for j, v in enumerate(doc["inner"][0][:i]):
                if w[2] + v[2] in old.full:
                    continue
                left = public[self.first[i]]
                right = public[self.first[j]]
                if any(not old.hood(x).isdisjoint(right) for x in left):
                    assert w[1] + v[1] in old.full
                    if w[0] + v[0] in old.full:
                        added.add((i, j))
        assert added == {(10, 6), (10, 8)}
        self.transferred = frozenset(added)
        self.second = prepare(
            dict(doc, inner=[[y + x + z for x, y, z in doc["inner"][0]]]),
            self,
            self.transferred,
        )

    @cache
    def plan(self, k, h, t):
        kind, j = decode(h)
        if kind != "d":
            return super().plan(k, h, t)
        assert k == 1 + size(t)
        rows = [
            ("**" + w[2], self.combine(self.atom(a), node))
            for a, w, ((_, _, node),) in zip(
                self.first, self.doc["inner"][0], self.second(t, False), strict=True
            )
        ]
        if j is None:
            return rows
        isolated = self.atom(self.idiso)
        prior = self.union(self.put("unturned", (k - 1, j, b)) for b in (0, 1))
        return [(w, self.trim(i)) for w, i in rows] + [
            ("***", self.combine(prior, isolated))
        ]


def prepare(doc, compiler, transferred=frozenset(), branch=0):
    suffix, branch = divmod(branch, 7)
    atom, union, combine = compiler.atom, compiler.union, compiler.combine
    words = doc["inner"][0]
    nodes = compiler.leaves
    # Ordered by the incoming word. A replacement is local to one vertex.
    exchanges = (
        (3660, 6110),
        (13016, 13358),
        (11283, 13677),
        (16388, 16046),
    ) + ADDITIONS
    known = {}

    @cache
    def improve(u, guards):
        data = set().union(*(nodes[i] for i in u))
        result = data.copy()
        for y, x in exchanges:
            if (
                y in result
                and old.hood(x) & result == {y}
                and all(old.hood(x).isdisjoint(nodes[j]) for j in guards)
            ):
                if (y, x) in ADDITIONS:
                    assert x not in result
                    assert old.hood(x).isdisjoint(compiler.iso | EXITS)
                    compiler.exchanged.add((y, x))
                result.remove(y)
                result.add(x)
        if result == data:
            return u
        key = frozenset(result)
        assert len(key) == sum(len(nodes[i]) for i in u)
        if key not in known:
            assert all(old.hood(x) & key == {x} for x in key)
            known[key] = len(nodes)
            nodes.append(key)
        return (known[key],)

    @cache
    def apart(i, j):
        return all(old.hood(x).isdisjoint(nodes[j]) for x in nodes[i])

    def leaf(ids):
        assert all(apart(i, j) for i, j in combinations(ids, 2))
        return union(atom(i) for i in ids)

    def special(t, a):
        if a == "*":
            if hasattr(compiler, "free_span"):
                return compiler.free_span(size(t[0]))
            return compiler.wild
        pos = "pqrsuv".index(a)
        k = size(t[0])
        j = t[2 + pos // 2]
        if isinstance(j, tuple):
            if len(j) == 1:
                return compiler.put("unturned", (k, j[0], pos % 2))
            j = j[0]
        assert j >= 0
        return compiler.put("call", (k, j, pos % 2))

    def walk(t, vertices, edges, prefix=False):
        # Vertices are (role, frozen). Frozen descendants realize exactly
        # the ordinary parity reference, including its public coordinates.
        need = [set() for _ in vertices]
        for i, j in edges:
            need[i].add(vertices[j][0])
            need[j].add(vertices[i][0])
        if isinstance(t, str):
            ids = []
            for (a, fixed), ns in zip(vertices, need):
                u = atom_ids(t, a, ns, fixed)
                assert sum(len(nodes[i]) for i in u) == sum(
                    len(nodes[i]) for i in atom_ids(t, a, ns, True)
                )
                ids.append(u)
            adj = [set() for _ in ids]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            for i, (a, fixed) in enumerate(vertices):
                if not fixed:
                    ids[i] = improve(
                        ids[i], frozenset(v for j in adj[i] for v in ids[j])
                    )
            for i, j in edges:
                assert all(apart(x, y) for x, y in product(ids[i], ids[j])), (
                    t,
                    vertices[i],
                    vertices[j],
                    ids[i],
                    ids[j],
                )
            return [leaf(u) for u in ids]
        d = dict(
            rules(tuple(isinstance(i, tuple) or i >= 0 for i in t[2:])),
            **{a: old.std[a] for a in "NAD"}
        )
        terms = []
        groups = []
        for a, fixed in vertices:
            groups.append(list(range(len(terms), len(terms) + len(d[a]))))
            for u, v in d[a]:
                if fixed:
                    assert u not in SPECIAL
                terms.append((u, v.translate(old.promote), fixed))
        comparisons = [pair for g in groups for pair in combinations(g, 2)]
        for i, j in edges:
            comparisons.extend(product(groups[i], groups[j]))
        le = []
        re = []
        fixed = {i for i, (_, _, f) in enumerate(terms) if f}
        for i, j in comparisons:
            a, b, _ = terms[i]
            x, y, _ = terms[j]
            left = a + x in old.full | old.plain | EXTRA
            right = b + y in old.full
            assert left or right
            if right and (
                not left
                or (branch != 4 and "N" in (a, x))
                or (branch == 5 and not isinstance(t[1], str))
                or (branch == 6 and size(t[0]) >= 3)
                or branch == 3
                or (branch == 1 and "H" in (a, x))
                or (branch == 2 and "V" in (a, x))
            ):
                re.append((i, j))
            elif a in SPECIAL or x in SPECIAL:
                assert a + x in EXTRA
                if a == "N":
                    fixed.add(i)
                if x == "N":
                    fixed.add(j)
            else:
                le.append((i, j))

        switch = len(t) == 5 and isinstance(t[3], tuple) and len(t[3]) == 2

        def descend(side, es):
            # Merge equal roles with identical neighbor roles to keep the
            # proof small. Carry all edges into the quotient.
            neighbors = [set() for _ in terms]
            for i, j in es:
                neighbors[i].add(terms[j][side])
                neighbors[j].add(terms[i][side])
            ids = {}
            index = {}
            for i, u in enumerate(terms):
                a = u[side]
                if a in SPECIAL:
                    continue
                key = (a, i in fixed if not side else u[2], frozenset(neighbors[i]))
                # Coupled rI and sI must use the very same separated I list.
                if side and switch and u[0] in "rs":
                    assert a == "I" and not u[2]
                    key = (a, False, None)
                index[i] = ids.setdefault(key, len(ids))
            children = [(a, f) for a, f, _ in ids]
            graph = {tuple(sorted((index[i], index[j]))) for i, j in es}
            assert all(i != j for i, j in graph)
            stats = walk(t[side], children, graph)
            return [
                stats[index[i]] if i in index else special(t, terms[i][0])
                for i in range(len(terms))
            ]

        assert not (prefix and switch)
        l = descend(0, le)
        if prefix:
            # The right child is an unchanged main tree, so its edges above
            # follow directly from the full relation.
            return [tuple((terms[i][0], terms[i][1], l[i]) for i in g) for g in groups]
        r = descend(1, re)
        if switch:
            assert len({r[i] for i, u in enumerate(terms) if u[0] in "rs"}) <= 1
        # Distinct suffixes separate on the right. Equal suffixes
        # select the same call pair, so r and s still separate.
        def expression(i):
            a = terms[i][0]
            if not switch or a not in "rs":
                return combine(l[i], r[i])
            alt = compiler.put("unturned", (size(t[0]), t[3][1], int(a == "s")))
            return union(
                [
                    combine(left, compiler.put("filter", (r[i], flag + 2 * suffix)))
                    for flag, left in enumerate((l[i], alt))
                ]
            )

        return [union(expression(i) for i in g) for g in groups]

    @cache
    def project(t, prefix):
        edges = {
            (i, j)
            for i, w in enumerate(words)
            for j, v in enumerate(words[:i])
            if not any(a + b in old.full for a, b in zip(w[1:], v[1:]))
        }
        edges.update(transferred)
        assert all(words[i][0] + words[j][0] in old.full for i, j in edges)
        result = walk(t, [(w[0], False) for w in words], edges, prefix)
        return result if prefix else [((w[0], "*", x),) for w, x in zip(words, result)]

    return project


SWAPS = ((3660, 6110), (13016, 13358), (11283, 13677), (14328, 12277), (15953, 15910))


REPACK = {
    15910: (("VJ", "XV"), ("VT", "VI", "XV")),
    15953: (("HK",), ("HG",)),
}


def replacements(branch):
    assert branch in range(14, 23)
    changes = dict(REPACK)
    if branch >= 15:
        changes[12277] = changes[15910]
        changes[14328] = changes[15953]
    if branch in (16, 18):
        for v in (15910, 12277):
            before, after = changes[v]
            changes[v] = (before, after + ("IH",))
        for v in (16204, 10219):
            changes[v] = (("BB", "IH"), ("BB",))
    if branch >= 19:
        for v in (15910, 12277):
            changes[v] = (
                ("VJ", "XV"),
                ("HY", "VW", "TV", "IV") if branch <= 20 else ("VB", "*V"),
            )
        for v in (15953, 14328):
            changes[v] = (("HK",), ("GH",) if branch <= 20 else ())
        for v in (16204, 10219):
            changes[v] = (("BB", "IH"), ("BB",))
    if branch in (17, 18, 20, 22):
        for v in (14733, 13158):
            changes[v] = (("KZ", "XR"), ("XW",))
        for v in (2385, 12864):
            changes[v] = (("BY", "VV", "IR", "JZ"), ("BY", "VV", "IW"))
    return changes


class Graph(Relay):
    @cache
    def rect_table(self):
        from rectangles import expand

        return expand(self, self.rect_code)

    @cache
    def rect_atom(self, vs):
        i = len(self.leaves)
        self.leaves.append(vs)
        return self.atom(i)

    @cache
    def prefix_table(self):
        from prefix import table

        return table(self)

    @cache
    def tiles(self):
        from tiles import expanded

        return expanded(self, self.placement)

    @cache
    def tile_rows(self):
        from collections import defaultdict

        @cache
        def atom(group):
            if group is None:
                return self.wild
            i = len(self.leaves)
            self.leaves.append(group)
            return self.atom(i)

        rows = defaultdict(list)
        for w, (a, b) in self.tiles():
            rows[w].append(self.combine(atom(a), atom(b)))
        return [(w, self.trim(self.union(products))) for w, products in rows.items()]

    @cache
    def repacked(self):
        from collections import defaultdict

        active = defaultdict(set)
        for i, w in self.short:
            assert i >= 0 and type(self.doc["public"][i][0]) == int
            for v in self.leaves[i]:
                if v not in self.iso:
                    assert w not in active[v]
                    active[v].add(w)
        for v, (before, after) in replacements(self.placement).items():
            assert active[v] == set(before)
            assert len(set(after)) == len(after)
            active[v] = set(after)
        by_label = defaultdict(set)
        for v, labels in active.items():
            assert old.hood(v).isdisjoint(self.iso | EXITS)
            for w in labels:
                assert len(w) == 2 and set(w) <= set("*BHVTIGXLJRKYZW")
                by_label[w].add(v)
        assert len(active) == 680
        for w, words in by_label.items():
            assert all(old.hood(v) & words == {v} for v in words)
        for w, u in combinations(by_label, 2):
            if not any(a + b in old.full for a, b in zip(w, u)):
                assert all(old.hood(v).isdisjoint(by_label[u]) for v in by_label[w])
        rows = []
        for w, words in sorted(by_label.items()):
            i = len(self.leaves)
            self.leaves.append(frozenset(words))
            rows.append((w, i))
        rows.append(("**", self.idiso))
        return tuple(rows)

    @cache
    def plan(self, k, h, t):
        if getattr(self,"relay_code",False):
            from balanced import RELAY, relay_plan
            n,base = RELAY[self.relay_code-801]
            assert k==n and decode(h)[0]=="d"
            return relay_plan(self,k,h,t,base,1)
        if getattr(self, "balanced_code", False):
            from balanced import plan

            if self.balanced_code >= 264:
                assert (4 if self.balanced_code < 267 else 5) <= k <= 7
            elif self.balanced_code >= 256:
                assert k in (5, 6, 7)
            elif self.balanced_code >= 160:
                assert k == 4
            elif self.balanced_code >= 150:
                assert k in (5, 6, 7) or (k == 8 and self.balanced_code < 155)
            elif self.balanced_code >= 134:
                assert k in (3, 4)
            elif self.balanced_code >= 130:
                assert 4 <= k <= 7
            elif self.balanced_code >= 120:
                assert k in (5, 6, 7) or (k == 8 and self.balanced_code < 125)
            elif self.balanced_code == 119:
                assert k in (9, 10)
            elif self.balanced_code in (115, 116):
                assert k in (5, 6, 7, 8)
            elif self.balanced_code >= 113:
                assert k in (5, 6, 7)
            else:
                assert (self.balanced_code >= 111) == (k >= 7)
            return plan(self, k, h, t)
        if getattr(self, "direct_code", False):
            from direct import plan

            assert k == (3 if (self.direct_code - 83) % 12 < 4 else 4)
            return plan(self, h, t)
        if getattr(self, "cube_code", False):
            from cuboids import plan

            assert h == "p"
            if self.cube_code >= 288:
                assert k in (3, 4, 5)
            else:
                assert k == 5 if self.cube_code >= 276 else k in (3, 4)
            return plan(self, k, t)
        if getattr(self, "rect_code", False):
            from rectangles import plan

            assert (k, h) == (2, "p")
            return plan(self, t)
        if getattr(self, "prefix_swap", False):
            from prefix import plan

            assert (k, h) == (1, "p")
            return plan(self, t)
        if getattr(self, "shorter", False):
            assert (k, h) == (1, "p")
        if getattr(self, "placement", 0) >= 23:
            assert k == 2 and h.startswith("base.")
            return self.tile_rows() + [super().plan(k, h, t)[-1]]
        if getattr(self, "placement", False):
            assert (k, h) == (1, "small.0")
            return [(w, self.atom(i)) for w, i in self.repacked()]
        return super().plan(k, h, t)

    def __init__(self, doc, short, sign):
        # The checking code passes a fresh reduced document. Replace its two
        # top-level arrays without editing any lists shared with the seed.
        self.doc = doc
        self.original = list(doc["rows"][1])
        self.leaves = list(doc["public"])
        self.sign = sign
        alphabet = set().union(*(set(u) for u in self.leaves if type(u[0]) == int))
        self.iso = frozenset(x for x in alphabet if old.hood(x) & alphabet == {x})
        initial = self.iso
        start = len(self.leaves)
        expanded = self.revised()
        for i in range(start, len(self.leaves)):
            assert self.leaves[i] <= alphabet
            self.leaves[i] = sorted(self.leaves[i])
        grouped = []
        cursor = 0
        for idx, w in self.original:
            end = cursor + len(doc["public"][idx])
            assert all(label == w for label, pair in expanded[cursor:end])
            grouped.append([len(self.leaves), w])
            self.leaves.append([pair for label, pair in expanded[cursor:end]])
            cursor = end
        assert cursor == len(expanded)
        doc["public"] = self.leaves
        doc["rows"] = [doc["rows"][0], grouped, *doc["rows"][2:]]
        super().__init__(doc, short, sign)
        assert initial == self.iso

    @cache
    def revised(self):
        terms = [
            (w, list(pair))
            for node, w in self.original
            for pair in self.doc["public"][node]
        ]
        assert len(terms) == 61
        nodes = self.leaves

        @cache
        def apart(a, b):
            return min(a, b) >= 0 and all(
                old.hood(x).isdisjoint(nodes[b]) for x in nodes[a]
            )

        edges = [
            (i, j)
            for i, (w, _) in enumerate(terms)
            for j, (v, _) in enumerate(terms[:i])
            if not any(a + b in old.full for a, b in zip(w, v))
        ]

        def check():
            for i, j in edges:
                assert any(apart(u, v) for u, v in zip(terms[i][1], terms[j][1]))

        check()
        self.used = []
        adj = [set() for _ in terms]
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        for i, (w, idx) in enumerate(terms):
            for c in range(2):
                a, b = idx[c], idx[1 - c]
                if min(a, b) < 0:
                    continue
                need = [
                    terms[j][1][c] for j in adj[i] if not apart(b, terms[j][1][1 - c])
                ]
                data = set(nodes[a])
                for y, x in SWAPS:
                    if y not in data or old.hood(x) & data != {y}:
                        continue
                    if not all(
                        j >= 0 and old.hood(x).isdisjoint(nodes[j]) for j in need
                    ):
                        continue
                    score = sum(
                        int(self.sign(x) * self.sign(z) == -1)
                        - int(self.sign(y) * self.sign(z) == -1)
                        for z in nodes[b]
                    )
                    if score < 0:
                        continue
                    assert y not in self.iso and old.hood(x).isdisjoint(
                        self.iso | EXITS
                    )
                    self.used.append((i, c, y, x, score))
                    data.remove(y)
                    data.add(x)
                if data != set(nodes[a]):
                    assert len(data) == len(nodes[a])
                    assert all(old.hood(x) & data == {x} for x in data)
                    idx[c] = len(nodes)
                    nodes.append(frozenset(data))
        check()
        self.expanded = terms
        return terms

    @cache
    def alternate(self, branch):
        # Share only the expression store, leaves and reduced-list dictionary.
        # Different compiler identities give each allocation its own plan cache.
        from copy import copy

        assert type(branch) == int and 0 <= branch <= 1073
        if branch == 0:
            return self
        alt = copy(self)
        if branch >= 1033:
            from balanced import LIGHTHOUSE
            alt.ocean_code=branch
            alt.balanced_code=LIGHTHOUSE[branch-1033][1]
            return alt
        if branch >= 869:
            from balanced import LIGHTHOUSE
            alt.narrows_code=branch
            alt.balanced_code=LIGHTHOUSE[(branch-869)%41][1]
            return alt
        if branch >= 861:
            alt.cube_code=branch
            return alt
        if branch >= 816:
            alt.rect_code=branch
            return alt
        if branch >= 804:
            from balanced import MAST
            alt.balanced_code = MAST[branch-804][1]
            alt.mast_code = branch
            return alt
        if branch >= 801:
            alt.relay_code = branch
            return alt
        if branch >= 760:
            from balanced import LIGHTHOUSE
            alt.balanced_code = LIGHTHOUSE[branch-760][1]
            alt.lighthouse_code = branch
            return alt
        if branch >= 728:
            from balanced import KEEL
            alt.balanced_code = KEEL[branch-728][1]
            alt.keel_code = branch
            return alt
        if branch >= 713:
            alt.rect_code = branch
            return alt
        if branch >= 705:
            alt.cube_code = branch
            return alt
        if branch >= 686:
            from balanced import INLET
            alt.inlet_code = branch
            alt.balanced_code = INLET[branch - 686][0][1]
            return alt
        if branch >= 665:
            from balanced import HARBOR
            alt.cove_code = branch
            alt.balanced_code = HARBOR[branch - 665][0][1]
            return alt
        if branch >= 654:
            alt.rect_code = branch
            return alt
        if branch >= 513:
            alt.prefix_swap = branch
            return alt
        if branch>=499:
            from balanced import BAY
            alt.bay_code=branch
            alt.balanced_code=BAY[branch-499][0][1]
            return alt
        if branch>=455:
            from balanced import COVE
            alt.cove_code=branch
            alt.balanced_code=COVE[branch-455][0][1]
            return alt
        if branch>=453:
            alt.rect_code=branch
            return alt
        if branch>=443:
            alt.prefix_swap=branch
            return alt
        if branch >= 435:
            alt.cube_code = branch
            return alt
        if branch >= 429:
            alt.rect_code = branch
            return alt
        if branch >= 310:
            alt.prefix_swap = branch
            return alt
        if branch >= 301:
            alt.rect_code = branch
            return alt
        if branch >= 276:
            alt.cube_code = branch
            return alt
        if branch >= 256:
            alt.balanced_code = branch
            return alt
        if branch >= 250:
            alt.cube_code = branch
            return alt
        if branch >= 243:
            alt.rect_code = branch
            return alt
        if branch >= 176:
            alt.prefix_swap = branch
            return alt
        if branch >= 107:
            alt.balanced_code = branch
            return alt
        if branch >= 83:
            alt.direct_code = branch
            return alt
        if branch >= 77:
            alt.cube_code = branch
            return alt
        if branch >= 61:
            alt.rect_code = branch
            return alt
        if branch >= 49:
            alt.prefix_swap = branch
            return alt
        if branch >= 42:
            table = ["GBITVTHX"[i] + w for i, w in self.short]
            assert len(table) == 14
            assert all(
                any(a + b in old.full for a, b in zip(w, v, strict=True))
                for w, v in combinations(table, 2)
            )
            alt.doc = dict(self.doc, inner=[table])
            alt.project = prepare(alt.doc, alt, branch=branch - 42)
            alt.shorter = True
            return alt
        if branch >= 14:
            alt.placement = branch
            return alt
        alt.project = prepare(self.doc, alt, branch=branch)
        alt.second = prepare(
            dict(self.doc, inner=[[y + x + z for x, y, z in self.doc["inner"][0]]]),
            alt,
            self.transferred,
            branch,
        )
        return alt
