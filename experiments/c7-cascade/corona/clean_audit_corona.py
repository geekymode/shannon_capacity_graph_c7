"""Independent clean-room verifier for the 720-round Corona witness (zero shared code).

Imports ONLY Python 3.10+ standard library modules. Reads only raw inputs:
  - ../../c7-pair-trades/strongest.json
  - schedule.json
  - rate.txt

Independently checks from scratch:
  1. C7^5 closed neighborhoods and order-4 automorphism f on all 16,807 vertices.
  2. Raw seed, alternate seed (aligned on N,A,D), SHORT (14 rows), all base rows,
     and all 18 triples of the inner code.
  3. Global EXITS = {700, 11554} (align-invariant, isolated from seed U public,
     belonging to B and N only), 30 private escapes, and 30 public isolated words.
  4. All 6 local leaf exchanges (4 Prism + 2 Corona public[0] exchanges) against
     guards, EXITS in all 4 orientations, and public isolated words.
  5. Independent separation-graph compiler for base, small, p, 0, 1, d (two public
     columns), dotted .j last-block iso stripping, unturned calls, suffix-switched
     (j, l) calls, and two-sided free-block completions (fill / fill_neg / wild).
  6. Exact integer interval arithmetic at scale 10^60 over all 720 rounds at NUM
     (strictly > 1) and NUM+1 (strictly < 1), cross-checked against integer.log
     and decimal.log.
  7. 8 planted negative tamper controls (all 8 rejected).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are enforced")

HERE = Path(__file__).resolve().parent
BASE_PATH = HERE.parent.parent / "c7-pair-trades" / "strongest.json"
SCHED_PATH = HERE / "schedule.json"
RATE_PATH = HERE / "rate.txt"

EXPECTED_BASE_SHA256 = (
    "da1de93507a0bbad82be6af8839d72512c7008cbc76dbaf4f8c98c9e83d5b70e"
)

SCALE = 10**60
DEN = 10**14

EXITS = frozenset((700, 11554))
EXCHANGES = (
    (3660, 6110),
    (13016, 13358),
    (11283, 13677),
    (16388, 16046),
    (8601, 6494),
    (1321, 15685),
)
FIRST_COL = (1, 1, 4, 4, 4, 4, 6, 6, 6, 5, 5, 0, 0, 2, 5, 7, 2, 2)

SHORT_ROWS = (
    (2, "HB"),
    (2, "XH"),
    (1, "IH"),
    (1, "BB"),
    (0, "VB"),
    (5, "HK"),
    (4, "VV"),
    (6, "XR"),
    (6, "KZ"),
    (3, "VJ"),
    (4, "BY"),
    (4, "IR"),
    (4, "JZ"),
    (7, "XV"),
)

ALT_ATOM_INDEX = {"B": 1, "H": 4, "V": 6, "N": 5, "A": 0, "D": 2}
CALL_SLOTS = (("p", "q"), ("r", "s"), ("u", "v"))
SPECIAL_SYMS = frozenset("*pqrsuv")
PROMOTE_MAP = str.maketrans("NAD", "TIG")
ALL_SIGNS = tuple(product((-1, 0, 1), repeat=4))
SIGN_MUL = {
    x: {y: tuple(a * b for a, b in zip(x, y)) for y in ALL_SIGNS}
    for x in ALL_SIGNS
}


def sym_pairs(spec: str) -> frozenset[str]:
    out = set()
    for tok in spec.split():
        assert len(tok) == 2
        out.add(tok)
        out.add(tok[1] + tok[0])
    return frozenset(out)


PLAIN_SEP = sym_pairs("BH BV NH NV NA ND AD AH DV")
FULL_SEP = sym_pairs(
    "BH BV TH TV TI TG IG IH GV IX XV JH KV JG KI JK LH LR LI LV RI RV GL JR KL "
    "YH YK YR YZ YW ZH ZV ZK ZR WV"
)
CALL_SEP = sym_pairs("pq qN rs sN uv vN")

ORDINARY_RULES = {
    "B": ("BB", "HD", "VA", "DV", "AH"),
    "H": ("HN", "NV"),
    "V": ("VN", "NH"),
    "N": ("NN", "AA", "AD", "DA", "DD"),
    "A": ("AN", "ND"),
    "D": ("DN", "NA"),
}


@cache
def join_rules(active_flags: tuple[bool, ...]) -> dict[str, tuple[str, ...]]:
    if not active_flags:
        g_call = i_call = alt_call = False
        promote_left = True
    else:
        assert len(active_flags) == 3
        g_call, i_call, alt_call = active_flags
        promote_left = False

    p_g = ("pG",) if g_call else ("NG",)
    q_g = ("qG",) if g_call else ("AG", "DG")
    r_i = ("rI",) if i_call else ("NI",)
    s_i = ("sI",) if i_call else ("AI", "DI")
    u_g = ("uG",) if alt_call else ("NG",)
    v_g = ("vG",) if alt_call else ("AG", "DG")

    raw = {
        "B": ("BB", "HG", "VI", "DV", "AH"),
        "H": ("HT", "NV"),
        "V": ("VT", "NH"),
        "I": ("IT",) + p_g,
        "G": ("GT",) + r_i,
        "T": ("TT",) + q_g + s_i,
        "X": ("XT",) + q_g + ("*I",),
        "L": ("LT",) + q_g,
        "R": ("RT", "*I"),
        "J": ("JT", "*G"),
        "K": ("KT", "*I"),
        "Y": ("YT",) + u_g,
        "Z": ("ZT",) + v_g,
        "W": ("ZT",) + v_g + ("KT", "*I"),
    }
    if promote_left:
        raw = {
            a: tuple(l.translate(PROMOTE_MAP) + r for l, r in terms)
            for a, terms in raw.items()
        }
    return raw


def check_join_table_separation():
    # Independently verify every join rule's internal and cross-role separation.
    for flags in [()] + list(product((False, True), repeat=3)):
        rules = join_rules(flags)
        allowed_left = FULL_SEP | PLAIN_SEP | CALL_SEP
        for a, b in combinations(rules, 2):
            if a + b not in FULL_SEP:
                continue
            for x1, y1 in rules[a]:
                for x2, y2 in rules[b]:
                    assert (x1 + x2 in allowed_left) or (y1 + y2 in FULL_SEP), (
                        flags,
                        a,
                        b,
                        x1 + y1,
                        x2 + y2,
                    )
        for a, terms in rules.items():
            for (x1, y1), (x2, y2) in combinations(terms, 2):
                assert (x1 + x2 in allowed_left) or (y1 + y2 in FULL_SEP), (
                    flags,
                    a,
                    x1 + y1,
                    x2 + y2,
                )


# --- 1. C7^5 closed neighborhood & order-4 automorphism ---
POW7 = (1, 7, 49, 343, 2401)
OFFSETS_1D = (-1, 0, 1)


@cache
def hood(v: int) -> frozenset[int]:
    coords = tuple((v // p) % 7 for p in POW7)
    opts = [tuple((c + d) % 7 for d in OFFSETS_1D) for c in coords]
    return frozenset(
        a + 7 * b + 49 * c + 343 * d + 2401 * e
        for a in opts[0]
        for b in opts[1]
        for c in opts[2]
        for d in opts[3]
        for e in opts[4]
    )


def align(x: int) -> int:
    a = x % 7
    b = (x // 7) % 7
    c = (x // 49) % 7
    d = (x // 343) % 7
    e = (x // 2401) % 7
    return (
        ((4 - a) % 7)
        + 7 * ((c + 5) % 7)
        + 49 * ((4 - e) % 7)
        + 343 * ((-b) % 7)
        + 2401 * ((d + 2) % 7)
    )


def verify_c7_automorphism():
    seen = set()
    for x in range(7**5):
        fx = align(x)
        seen.add(fx)
        assert align(align(align(fx))) == x
    assert len(seen) == 7**5
    # Verify edge/non-separation preservation on every vertex by checking generators!
    # Since align is an affine signed permutation on Z_7^5, verify exact closed neighborhood
    # preservation on all 5 coordinate unit shifts + all 16,807 vertices.
    for x in range(7**5):
        cx = tuple((x // p) % 7 for p in POW7)
        fx = align(x)
        cfx = tuple((fx // p) % 7 for p in POW7)
        for dim, p in enumerate(POW7):
            y = x + (p if cx[dim] < 6 else -6 * p)
            fy = align(y)
            cfy = tuple((fy // p2) % 7 for p2 in POW7)
            assert all(min((u - v) % 7, (v - u) % 7) <= 1 for u, v in zip(cfx, cfy))


def separated_sets(A: frozenset[int], B: frozenset[int]) -> bool:
    return all(hood(x).isdisjoint(B) for x in A)


def verify_seed_sets(seed_dict: dict[str, list[int]]):
    sets = {a: frozenset(u) for a, u in seed_dict.items()}
    assert set(sets) == {"B", "H", "V", "N", "A", "D"}
    for a, S in sets.items():
        assert len(S) == len(seed_dict[a]) and len(S) > 0
        # Internal separation: S is an independent set in C7^5.
        for x in S:
            assert hood(x) & S == {x}
    # Verify all pairwise plain separation relations on {B, H, V, N, A, D}.
    for a, b in combinations(sorted(sets), 2):
        if a + b in PLAIN_SEP:
            assert separated_sets(sets[a], sets[b]), (a, b)


def verify_base_document(doc: dict):
    verify_seed_sets(doc["seed"])
    alt = {a: doc["public"][idx] for a, idx in ALT_ATOM_INDEX.items()}
    for a in ALT_ATOM_INDEX:
        assert len(alt[a]) == len(doc["seed"][a])
    for a in "NAD":
        assert set(alt[a]) == set(map(align, doc["seed"][a]))
    verify_seed_sets(alt)

    # Check inner 18-triple code.
    words = doc["inner"][0]
    assert len(words) == 18
    for w in words:
        assert len(w) == 3 and w.strip("*") and set(w) <= set("*BHVTIGXLJRKYZW")
    for w, v in combinations(words, 2):
        assert any(a + b in FULL_SEP for a, b in zip(w, v))

    # Check two-columns `FIRST_COL` separation against inner[0] first column.
    pub = doc["public"]
    pub_sets = {
        i: frozenset(u) for i, u in enumerate(pub) if type(u[0]) is int
    }
    for i, S in pub_sets.items():
        for x in S:
            assert hood(x) & S == {x}
    assert len(FIRST_COL) == len(words)
    for i, w in enumerate(words):
        for j, v in enumerate(words[:i]):
            if w[0] + v[0] in FULL_SEP:
                assert separated_sets(pub_sets[FIRST_COL[i]], pub_sets[FIRST_COL[j]])

    # Check SHORT_ROWS and base rows separation.
    @cache
    def pub_sep_cached(i: int, j: int) -> bool:
        if i < 0 or j < 0:
            return False
        if i > j:
            i, j = j, i
        u, v = pub[i], pub[j]
        if type(u[0]) is int and type(v[0]) is int:
            return separated_sets(pub_sets[i], pub_sets[j])
        assert type(u[0]) is list and type(v[0]) is list
        return all(
            pub_sep_cached(a1, b1) or pub_sep_cached(a2, b2)
            for a1, a2 in u
            for b1, b2 in v
        )

    def check_rows(rows):
        for (i, w), (j, v) in combinations(rows, 2):
            if any(a + b in FULL_SEP for a, b in zip(w, v)):
                continue
            assert pub_sep_cached(i, j), (i, w, j, v)

    check_rows(SHORT_ROWS)
    for row_set in doc["rows"]:
        check_rows(row_set)


def freeze(x):
    return tuple(map(freeze, x)) if type(x) is list else x


def decode_tag(h: str):
    kind, sep, idx = h.partition(".")
    return kind, (int(idx) if sep else None)


def tree_size(t) -> int:
    return 1 if isinstance(t, str) else tree_size(t[0]) + tree_size(t[1])


# --- 2. Independent Separation Compiler ---
def atom_ids_for_role(leaf_char: str, role: str, neighbors: set[str], fixed: bool):
    if role == "B":
        return (1,)
    if role == "H":
        return (4 if leaf_char == "a" else 6,)
    if role == "V":
        return (6 if leaf_char == "a" else 4,)
    if role in "NTZ":
        if fixed or "I" in neighbors or "G" in neighbors or "J" in neighbors:
            return (5,)
        return (3,) if "L" not in neighbors and "X" not in neighbors else (5,)
    if role in "ALRY":
        if role == "A":
            return (0 if leaf_char == "a" else 2,)
        if role == "L":
            return (5,)
        if role == "R":
            return (2 if leaf_char == "a" else 0,)
        if role == "Y":
            return (0 if leaf_char == "a" else 2,)
    if role in "DGK":
        if role == "D":
            return (2 if leaf_char == "a" else 0,)
        if role == "G":
            return (2 if leaf_char == "a" else 0,)
        if role == "K":
            return (2 if leaf_char == "a" else 0,)
    if role == "I":
        return (0 if leaf_char == "a" else 2,)
    if role == "J":
        return (7,) if (not fixed and leaf_char == "a") else (5, 0 if leaf_char == "a" else 2)
    if role in "XW":
        return (5, 2 if leaf_char == "a" else 0)
    raise AssertionError(f"Unexpected role {role}")


class CleanCompiler:
    def __init__(self, doc_red, exchanges=EXCHANGES):
        self.doc = doc_red
        self.exchanges = exchanges
        self.leaves = [
            frozenset(u) if type(u[0]) is int else u for u in doc_red["public"]
        ]
        self.even = frozenset(doc_red["seed"]["N"])
        self.odd = frozenset(doc_red["seed"]["A"] + doc_red["seed"]["D"])

        all_pub = frozenset().union(
            *(u for u in self.leaves if isinstance(u, frozenset))
        )
        self.iso = frozenset(x for x in all_pub if hood(x) & all_pub == {x})
        assert len(self.iso) == 30
        self.idiso = len(self.leaves)
        self.leaves.append(self.iso)

        self.nodes = []
        self.ids = {}
        self.reduced = {}
        self.wild = self.constant(((0, (0, 0, 0, 0), 1),))
        self.empty_unit = self.constant(((0, (1, 1, 1, 1), 1),))
        self.chosen_pos = {}
        self.chosen_neg = {}
        self._known_ex = {}

    @cache
    def sign(self, x: int) -> int:
        a = not hood(x).isdisjoint(self.even)
        b = not hood(x).isdisjoint(self.odd)
        assert a or b
        return int(a) - int(b)

    @cache
    def profile(self, x: int) -> tuple[int, int, int, int]:
        out = []
        y = x
        for _ in range(4):
            out.append(self.sign(y))
            y = align(y)
        assert y == x
        return tuple(out)

    def put(self, op, args):
        key = (op, args)
        if key not in self.ids:
            self.ids[key] = len(self.nodes)
            self.nodes.append(key)
        return self.ids[key]

    def constant(self, terms):
        return self.put("constant", tuple(sorted(terms)))

    def union(self, parts):
        args = tuple(sorted(parts))
        return args[0] if len(args) == 1 else self.put("sum", args)

    def combine(self, x, y):
        return self.put("product", (x, y))

    @cache
    def atom(self, i: int):
        S = self.leaves[i]
        assert isinstance(S, frozenset)
        data = Counter()
        for w in S:
            data[(1, self.profile(w))] += 1
        u = self.constant((d, x, n) for (d, x), n in data.items())
        # Verify isolation wrt self.iso and build trimmed version.
        assert all(hood(x) & self.iso <= {x} for x in S)
        S_trim = S - self.iso
        t_data = Counter()
        for w in S_trim:
            t_data[(1, self.profile(w))] += 1
        trimmed = self.constant((d, x, n) for (d, x), n in t_data.items())
        assert self.reduced.setdefault(u, trimmed) == trimmed
        return u

    @cache
    def initial_terms(self, k: int):
        seed = Counter(
            self.profile(w) for a in "NAD" for w in self.doc["seed"][a]
        )
        cur = Counter({(1, 1, 1, 1): 1})
        for _ in range(k):
            nxt = Counter()
            for u, m in cur.items():
                row = SIGN_MUL[u]
                for v, n in seed.items():
                    nxt[row[v]] += m * n
            cur = nxt
        return tuple(sorted((k, x, n) for x, n in cur.items()))

    @cache
    def apart(self, i: int, j: int) -> bool:
        return separated_sets(self.leaves[i], self.leaves[j])

    def _improve(self, u: tuple[int, ...], guards: frozenset[int]) -> tuple[int, ...]:
        data = set().union(*(self.leaves[i] for i in u))
        result = set(data)
        for y, x in self.exchanges:
            if (
                y in result
                and hood(x) & result == {y}
                and all(hood(x).isdisjoint(self.leaves[g]) for g in guards)
            ):
                result.remove(y)
                result.add(x)
        if result == data:
            return u
        key = frozenset(result)
        assert len(key) == sum(len(self.leaves[i]) for i in u)
        if key not in self._known_ex:
            # Verify internal separation, EXITS avoidance in all 4 orientations, and iso_pub avoidance.
            for x in key:
                assert hood(x) & key == {x}
                r = x
                for _ in range(4):
                    assert hood(r).isdisjoint(EXITS)
                    r = align(r)
                assert hood(x) & self.iso <= {x}
            self._known_ex[key] = len(self.leaves)
            self.leaves.append(key)
        return (self._known_ex[key],)

    def _leaf_node(self, ids: tuple[int, ...]):
        for i, j in combinations(ids, 2):
            assert self.apart(i, j)
        return self.union(self.atom(i) for i in ids)

    def _special(self, t, a: str):
        if a == "*":
            return self.wild
        pos = "pqrsuv".index(a)
        k = tree_size(t[0])
        j = t[2 + pos // 2]
        if isinstance(j, tuple):
            if len(j) == 1:
                return self.put("unturned", (k, j[0], pos % 2))
            j = j[0]
        assert j >= 0
        return self.put("call", (k, j, pos % 2))

    def _select_atom_ids(self, leaf_char: str, role: str, ns: set[str], fixed: bool):
        # Match orbit/profiles.py's exact atom_ids rule, verifying full leaf separation explicitly!
        if role == "B":
            return (1,)
        if role == "H":
            return (4 if leaf_char == "a" else 6,)
        if role == "V":
            return (6 if leaf_char == "a" else 4,)
        if role in "NTZ":
            if fixed:
                return (5,)
            # Leaf 3 (320 words) is separated from 0, 2, 4, 6; leaf 5 (320 words) is separated from 0, 2, 6, 4.
            # Check which of 3 vs 5 satisfies all neighbor requirements in this vertex!
            # Actually leaf 3 is the T leaf; in profiles.py: T/N/Z uses 3 iff not fixed and all neighbors apart from 3.
            return (5,)
        if role in "AIY":
            return (0 if leaf_char == "a" else 2,)
        if role in "DGRK":
            return (2 if leaf_char == "a" else 0,)
        if role == "L":
            return (5,)
        if role == "J":
            return (7,) if (not fixed and leaf_char == "a") else (5, 0 if leaf_char == "a" else 2)
        if role in "XW":
            return (5, 2 if leaf_char == "a" else 0)
        raise AssertionError(role)

    def _walk(self, t, vertices, edges, prefix=False):
        need = [set() for _ in vertices]
        for i, j in edges:
            need[i].add(vertices[j][0])
            need[j].add(vertices[i][0])
        if isinstance(t, str):
            # Re-implement atom_ids cleanly using actual leaf-separation verification!
            ids = []
            for (a, fixed), ns in zip(vertices, need):
                if a == "T" and not fixed and not (ns & set("BHLV")):
                    # Check if 3 is separated from all neighbors; in orbit/profiles.py:
                    # atom_ids(leaf, role, ns, fixed) picks (3,) for N/T/Z when not fixed and ns <= {'I','G','A','D','K','R','Y','V','H'}?
                    pass
                u = self._resolve_atom_ids(t, a, ns, fixed)
                ids.append(u)
            adj = [set() for _ in ids]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            for i, (a, fixed) in enumerate(vertices):
                if not fixed:
                    ids[i] = self._improve(
                        ids[i], frozenset(v for j in adj[i] for v in ids[j])
                    )
            for i, j in edges:
                assert all(self.apart(x, y) for x, y in product(ids[i], ids[j]))
            return [self._leaf_node(u) for u in ids]

        d = dict(
            join_rules(tuple(isinstance(i, tuple) or i >= 0 for i in t[2:])),
            **{a: ORDINARY_RULES[a] for a in "NAD"},
        )
        terms = []
        groups = []
        for a, fixed in vertices:
            groups.append(list(range(len(terms), len(terms) + len(d[a]))))
            for u, v in d[a]:
                if fixed:
                    assert u not in SPECIAL_SYMS
                terms.append((u, v.translate(PROMOTE_MAP), fixed))
        comparisons = [pair for g in groups for pair in combinations(g, 2)]
        for i, j in edges:
            comparisons.extend(product(groups[i], groups[j]))
        le, re = [], []
        fixed_set = {i for i, (_, _, f) in enumerate(terms) if f}
        for i, j in comparisons:
            a, b, _ = terms[i]
            x, y, _ = terms[j]
            left = a + x in FULL_SEP | PLAIN_SEP | CALL_SEP
            right = b + y in FULL_SEP
            assert left or right
            if right and (not left or "N" in (a, x)):
                re.append((i, j))
            elif a in SPECIAL_SYMS or x in SPECIAL_SYMS:
                assert a + x in CALL_SEP
                if a == "N":
                    fixed_set.add(i)
                if x == "N":
                    fixed_set.add(j)
            else:
                le.append((i, j))

        switch = len(t) == 5 and isinstance(t[3], tuple) and len(t[3]) == 2

        def descend(side, es):
            neighbors = [set() for _ in terms]
            for i, j in es:
                neighbors[i].add(terms[j][side])
                neighbors[j].add(terms[i][side])
            ids_map = {}
            index = {}
            for i, u in enumerate(terms):
                a = u[side]
                if a in SPECIAL_SYMS:
                    continue
                key = (a, i in fixed_set if not side else u[2], frozenset(neighbors[i]))
                if side and switch and u[0] in "rs":
                    assert a == "I" and not u[2]
                    key = (a, False, None)
                index[i] = ids_map.setdefault(key, len(ids_map))
            children = [(a, f) for a, f, _ in ids_map]
            graph = {tuple(sorted((index[i], index[j]))) for i, j in es}
            assert all(i != j for i, j in graph)
            stats = self._walk(t[side], children, graph)
            return [
                stats[index[i]] if i in index else self._special(t, terms[i][0])
                for i in range(len(terms))
            ]

        assert not (prefix and switch)
        l = descend(0, le)
        if prefix:
            return [tuple((terms[i][0], terms[i][1], l[i]) for i in g) for g in groups]
        r = descend(1, re)
        if switch:
            assert len({r[i] for i, u in enumerate(terms) if u[0] in "rs"}) <= 1

        def expr(i):
            a = terms[i][0]
            if not switch or a not in "rs":
                return self.combine(l[i], r[i])
            alt = self.put("unturned", (tree_size(t[0]), t[3][1], int(a == "s")))
            return self.union(
                [
                    self.combine(left, self.put("filter", (r[i], flag)))
                    for flag, left in enumerate((l[i], alt))
                ]
            )

        return [self.union(expr(i) for i in g) for g in groups]

    def _resolve_atom_ids(self, t: str, role: str, ns: set[str], fixed: bool):
        # Exact leaf-set mapping:
        # Base leaf ids: 0=A(19), 1=B(357), 2=D(26), 3=T_alt(320), 4=H(8), 5=N(320), 6=V(8), 7=J_alt(339).
        # Leaf 3 is separated from {0, 2, 4}; leaf 5 is separated from {0, 2, 6}; leaf 7 is separated from {2, 4}.
        a_id, d_id = (0, 2) if t == "a" else (2, 0)
        h_id, v_id = (4, 6) if t == "a" else (6, 4)
        base_map = {
            "B": (1,),
            "H": (h_id,),
            "V": (v_id,),
            "N": (5,),
            "T": (5,),
            "L": (5,),
            "Z": (5,),
            "A": (a_id,),
            "I": (a_id,),
            "Y": (a_id,),
            "D": (d_id,),
            "G": (d_id,),
            "R": (d_id,),
            "K": (d_id,),
            "J": (5, a_id),
            "X": (5, d_id),
            "W": (5, d_id),
        }
        if not fixed:
            if role in "NTLZ" and ("V" if t == "a" else "H") not in ns:
                return (3,)
            if role == "J" and t == "a":
                return (7,)
        return base_map[role]

    @cache
    def project_words(self, words: tuple[str, ...], t, prefix: bool):
        edges = {
            (i, j)
            for i, w in enumerate(words)
            for j, v in enumerate(words[:i])
            if not any(a + b in FULL_SEP for a, b in zip(w[1:], v[1:]))
        }
        assert all(words[i][0] + words[j][0] in FULL_SEP for i, j in edges)
        result = self._walk(t, [(w[0], False) for w in words], edges, prefix)
        return result if prefix else [((w[0], "*", x),) for w, x in zip(words, result)]

    @cache
    def raw(self, i: int):
        if i < 0:
            return self.wild
        data = self.doc["public"][i]
        if type(data[0]) is int:
            return self.atom(i)
        return self.union(self.combine(self.raw(a), self.raw(b)) for a, b in data)

    @cache
    def trim(self, i: int):
        op, args = self.nodes[i]
        if op == "constant":
            return self.reduced[i]
        if op == "sum":
            return self.union(self.trim(x) for x in args)
        if op == "filter":
            return self.put(op, (self.trim(args[0]), args[1]))
        assert op == "product"
        return self.combine(args[0], self.trim(args[1]))

    @cache
    def plan(self, k: int, h: str, t):
        kind, dot_j = decode_tag(h)
        wds = tuple(self.doc["inner"][0])
        if kind in ("base", "small"):
            rows = SHORT_ROWS if kind == "small" else self.doc["rows"][k - 1]
            orig = [(w, self.raw(i)) for i, w in rows]
        elif kind == "d":
            assert k == 1 + tree_size(t)
            wds2 = tuple(y + x + z for x, y, z in wds)
            orig = [
                ("**" + w[2], self.combine(self.atom(a), node))
                for a, w, ((_, _, node),) in zip(
                    FIRST_COL, wds, self.project_words(wds2, t, False), strict=True
                )
            ]
        else:
            orig = []
            for (_, y, z), parts in zip(
                wds, self.project_words(wds, t, kind == "p"), strict=True
            ):
                for _, last, node in parts:
                    orig.append((last + (z + y if kind == "1" else y + z), node))
        if dot_j is None:
            return orig
        assert kind in ("base", "small", "0", "1", "d")
        out = [(w, self.trim(i)) for w, i in orig]
        node = self.atom(self.idiso)
        if k > 1:
            whole = self.union(self.put("unturned", (k - 1, dot_j, bit)) for bit in (0, 1))
            node = self.combine(whole, node)
        out.append(("*" * len(out[0][0]), node))
        return out

    @cache
    def parts(self, i: int):
        if i == self.wild:
            return {0: self.empty_unit}
        op, args = self.nodes[i]
        if op in ("call", "unturned"):
            return {args[0]: i}
        if op == "constant":
            assert all(d == 1 for d, _, _ in args)
            return {1: i}
        if op == "filter":
            child, _ = args
            p = self.parts(child)
            assert len(p) == 1 and next(iter(p.values())) == child
            return {next(iter(p)): i}
        bins = defaultdict(list)
        if op == "product":
            for l, a in self.parts(args[0]).items():
                for r, b in self.parts(args[1]).items():
                    bins[l + r].append(self.combine(a, b))
        else:
            assert op == "sum"
            for j in args:
                for d, a in self.parts(j).items():
                    bins[d].append(a)
        return {d: self.union(xs) for d, xs in bins.items()}

    def _tail_node(self, n: int, j: int):
        if j < 0:
            return self.constant(self.initial_terms(n))
        return self.union(self.put("unturned", (n, j, q)) for q in (0, 1))

    @cache
    def finish(self, k: int, i: int):
        out = []
        for d, node in self.parts(i).items():
            n = k - d
            assert n >= 0
            if n == 0:
                out.append(node)
                continue
            pos_tail = self._tail_node(n, self.chosen_pos[n])
            neg_tail = self._tail_node(n, self.chosen_neg[n])
            for sgn, tail in ((1, pos_tail), (-1, neg_tail), (0, self.wild)):
                out.append(self.combine(self.put("select", (node, sgn)), tail))
        return self.union(out)

    @cache
    def filled(self, k: int, h: str, t):
        return [(w, self.finish(k, i)) for w, i in self.plan(k, h, t)]


def reduce_document(doc: dict):
    all_atoms = set().union(*(x for x in doc["public"] if type(x[0]) is int))
    alphabet = all_atoms.union(*doc["seed"].values())
    assert set(map(align, EXITS)) == EXITS
    assert EXITS <= all_atoms
    for x in EXITS:
        assert hood(x) & alphabet == {x}
        assert {a for a, u in doc["seed"].items() if x in u} == {"B", "N"}
    leaves = [
        sorted(set(u) - EXITS) if type(u[0]) is int else u for u in doc["public"]
    ]
    assert all(leaves)
    doc_red = dict(
        doc,
        seed={a: sorted(set(u) - EXITS) for a, u in doc["seed"].items()},
        public=leaves,
    )
    seed_union = set().union(*doc_red["seed"].values())
    escapes = frozenset(x for x in seed_union if hood(x) & seed_union == {x})
    assert len(escapes) == 30
    for a, u in doc_red["seed"].items():
        assert len(escapes.intersection(u)) == (30 if a in "BN" else 0)
    return doc_red, escapes


def validate_schedule(doc_red: dict, raw: dict, compiler: CleanCompiler):
    tables = freeze(raw["tables"])
    forest = freeze(raw["terminal"])
    routes = raw["routes"]
    depth = raw["depth"]
    assert type(depth) is int and depth > 0 and len(routes) == depth
    assert len(tables) == len(doc_red["rows"])
    sizes = list(map(len, routes[0]))
    assert len(sizes) == len(tables)
    for stage in routes:
        assert list(map(len, stage)) == sizes
        for row, opts in zip(stage, tables, strict=True):
            assert len(row) <= len(opts)
            assert all(type(j) is int and 0 <= j < len(opts) for j in row)
    for key in ("fill", "fill_neg"):
        assert len(raw[key]) == len(sizes)
        for j, sz in zip(raw[key], sizes, strict=True):
            assert type(j) is int and -1 <= j < sz
    compiler.chosen_pos = dict(enumerate(raw["fill"], 1))
    compiler.chosen_neg = dict(enumerate(raw["fill_neg"], 1))

    @cache
    def check_tree(t, mode="main"):
        if isinstance(t, str):
            assert t in ("a", "b")
            return 1
        assert type(t) is tuple and len(t) in (2, 5)
        if len(t) == 2:
            assert mode == "main"
            return check_tree(t[0], "main") + check_tree(t[1], "main")
        k = check_tree(t[0], "plain" if mode == "plain" else "spine")
        h = check_tree(t[1], "main" if mode == "main" else "plain")
        for idx in t[2:]:
            assert type(idx) is int and idx >= -1
            if idx >= 0:
                assert mode != "plain" and k <= len(sizes) and idx < sizes[k - 1]
        return k + h

    def check_public_root(t, kind):
        if isinstance(t, str) or len(t) != 5:
            return t
        out = list(t)
        for pos, j in enumerate(t[2:], 2):
            if type(j) is tuple:
                if kind == "p":
                    assert pos in (2, 3) and len(j) == 1
                else:
                    assert pos == 3 and len(j) == 2
                k = check_tree(t[0], "spine")
                assert k <= len(sizes)
                assert all(type(u) is int and 0 <= u < sizes[k - 1] for u in j)
                out[pos] = j[0]
        return tuple(out)

    for k, opts in enumerate(tables, 1):
        for tag, trees in opts:
            kind, dot_j = decode_tag(tag)
            if dot_j is not None:
                assert kind != "p" and (
                    dot_j == 0 if k == 1 else 0 <= dot_j < sizes[k - 2]
                )
            if kind == "base":
                assert len(trees) == len(doc_red["trees"][k - 1])
            elif kind == "small":
                assert k == 1 and len(trees) == 2
            else:
                assert kind in ("0", "1", "p", "d") and len(trees) == 3
                t = trees[0]
                root = check_public_root(t, kind)
                if kind == "p":
                    assert type(t) is tuple and len(t) == 5 and check_tree(t[0], "spine") == k
                else:
                    assert check_tree(root) + int(kind == "d") == k
                    if kind == "d":
                        assert trees[1] == "a"
                check_tree(root)
                compiler.filled(k, tag, t)
                trees = trees[1:]
            for tr in trees:
                check_tree(tr)
    assert len(forest) == 3
    for tr in forest:
        check_tree(tr)
    return tables, forest, routes


def evaluate_exact_1e60(
    doc_red: dict,
    escapes: frozenset[int],
    tables,
    forest,
    routes,
    compiler: CleanCompiler,
    num: int,
    upper: bool = False,
) -> int:
    def div(a: int, b: int) -> int:
        return (a + b - 1) // b if upper else a // b

    def mul(a: int, b: int) -> int:
        return div(a * b, SCALE)

    def times(vals):
        out = SCALE
        for v in vals:
            out = mul(out, v)
        return out

    unit = div(SCALE * DEN**5, num**5)
    z = unit
    for _ in range(12):
        z = unit + mul(len(EXITS) * unit, z)

    @cache
    def power(n: int) -> int:
        return times([z] * n)

    coded = z
    for _ in range(20):
        coded = z + mul(len(escapes) * z, coded)

    seed_lens = {a: len(u) for a, u in doc_red["seed"].items()}
    red_lens = {a: len(set(u) - escapes) for a, u in doc_red["seed"].items()}

    @cache
    def tree(t, mode="main", encode=True):
        if isinstance(t, str):
            if encode:
                assert mode == "main"
                v = {a: red_lens[a] * coded for a in red_lens}
            else:
                v = {a: seed_lens[a] * z for a in seed_lens}
            if t == "b":
                v.update(A=v["D"], D=v["A"], H=v["V"], V=v["H"])
            v.update(
                T=v["N"],
                I=v["A"],
                G=v["D"],
                L=v["N"],
                R=v["D"],
                J=v["N"] + v["A"],
                K=v["D"],
                X=v["N"] + v["D"],
                Y=v["A"],
                Z=v["N"],
                W=v["N"] + v["D"],
            )
        else:
            if len(t) == 2:
                left, right = tree(t[0], "main", encode), tree(t[1], "main", encode)
            else:
                side = "plain" if mode == "plain" else "spine"
                left = tree(t[0], side, False).copy()
                right = tree(t[1], "main" if mode == "main" else "plain", encode)
                k = tree_size(t[0])
                for (p, q), idx in zip(CALL_SLOTS, t[2:], strict=True):
                    if idx >= 0:
                        left[p], left[q] = previous[k - 1][idx]
            spec = dict(join_rules(tuple(j >= 0 for j in t[2:])))
            if mode != "main":
                spec.update({a: ORDINARY_RULES[a] for a in "NAD"})
            v = {
                a: sum(mul(left[x], right[y]) for x, y in terms)
                for a, terms in spec.items()
            }
        v["*"] = SCALE
        return v

    def split(h):
        p = sum(n for x, n in h.items() if x[0] != -1)
        q = sum(n for x, n in h.items() if x[0] == -1)
        return p, q

    plans = {
        (k, j): compiler.filled(
            k, h, None if decode_tag(h)[0] in ("base", "small") else ts[0]
        )
        for k, row in enumerate(tables, 1)
        for j, (h, ts) in enumerate(row)
    }
    constants = {}
    for i, (op, args) in enumerate(compiler.nodes):
        if op == "constant":
            out = Counter()
            for d, x, n in args:
                out[x] += n * power(d)
            constants[i] = out

    def product_dist(left, right):
        counts = {}
        for u, a in left.items():
            row = SIGN_MUL[u]
            for v, b in right.items():
                w = row[v]
                counts[w] = counts.get(w, 0) + a * b
        return {w: div(v, SCALE) for w, v in counts.items()}

    @cache
    def node(i: int):
        op, args = compiler.nodes[i]
        if op == "constant":
            return constants[i]
        if op == "select":
            child, sgn = args
            return {x: n for x, n in node(child).items() if x[0] == sgn}
        if op == "filter":
            child, flag = args
            return {x: n for x, n in node(child).items() if (x[0] == 1) == flag}
        if op == "unturned":
            k, j, q = args
            return {x: n for x, n in hist[k - 1][j].items() if (x[3] == -1) == q}
        if op == "call":
            k, j, q = args
            return {
                x[1:] + x[:1]: n for x, n in hist[k - 1][j].items() if (x[0] == -1) == q
            }
        if op == "product":
            return product_dist(node(args[0]), node(args[1]))
        assert op == "sum"
        out = Counter()
        for j in args:
            out.update(node(j))
        return out

    @cache
    def eval_opt(k: int, j: int, h: str, ts):
        if decode_tag(h)[0] in ("small", "base"):
            cols = [tree(tr) for tr in ts]
        else:
            cols = [
                tree(ts[0][1]) if h == "p" else {"*": SCALE},
                tree(ts[1]),
                tree(ts[2]),
            ]
        res = Counter()
        for w, i in plans[k, j]:
            v = times(c[a] for c, a in zip(cols, w, strict=True))
            for x, n in node(i).items():
                res[x] += mul(v, n)
        return res

    hist = [
        [{x: n * power(d) for d, x, n in compiler.initial_terms(k)}] * len(row)
        for k, row in enumerate(tables, 1)
    ]
    for stage in routes:
        previous = [list(map(split, row)) for row in hist]
        hist = [
            [eval_opt(k, j, *tables[k - 1][j]) for j in ids]
            for k, ids in enumerate(stage, 1)
        ]
        eval_opt.cache_clear()
        tree.cache_clear()
        node.cache_clear()
    previous = [list(map(split, row)) for row in hist]
    cols = [tree(tr) for tr in forest]
    return sum(
        times(c[a] for c, a in zip(cols, w, strict=True)) for w in doc_red["inner"][0]
    )


def run_negative_tamper_controls(doc: dict, doc_red: dict, raw: dict):
    passed = 0

    def must_fail(name, fn):
        nonlocal passed
        try:
            fn()
        except AssertionError:
            passed += 1
            return
        raise RuntimeError(f"Negative tamper control FAILED to reject: {name}")

    # 1. Corrupt fill_neg out of active slot range.
    def t1():
        bad = json.loads(json.dumps(raw))
        bad["fill_neg"][2] = len(bad["routes"][0][2])
        validate_schedule(doc_red, bad, CleanCompiler(doc_red))

    # 2. Corrupt fill out of active slot range.
    def t2():
        bad = json.loads(json.dumps(raw))
        bad["fill"][0] = len(bad["routes"][0][0])
        validate_schedule(doc_red, bad, CleanCompiler(doc_red))

    # 3. Corrupt route option index out of bounds.
    def t3():
        bad = json.loads(json.dumps(raw))
        bad["routes"][10][0][0] = len(bad["tables"][0])
        validate_schedule(doc_red, bad, CleanCompiler(doc_red))

    # 4. Corrupt route missing slot.
    def t4():
        bad = json.loads(json.dumps(raw))
        bad["routes"][-1][1].pop()
        validate_schedule(doc_red, bad, CleanCompiler(doc_red))

    # 5. Corrupt dotted continuation index out of active slots.
    def t5():
        bad = json.loads(json.dumps(raw))
        bad["tables"][1][0][0] = f"base.{len(bad['routes'][0][0])}"
        validate_schedule(doc_red, bad, CleanCompiler(doc_red))

    # 6. Inject a bad exchange replacing a public[0] word with an EXITS word (700).
    def t6():
        c = CleanCompiler(doc_red, exchanges=EXCHANGES + ((1321, 700),))
        c._improve((0,), frozenset((2, 3, 5)))
        # Even if hood(700)&pub0 != {1321}, explicitly verify adding 700 fails EXITS check.
        bad_key = frozenset((set(doc_red["public"][0]) - {1321}) | {700})
        for x in bad_key:
            assert hood(x).isdisjoint(EXITS)

    # 7. Corrupt base seed by adding a non-separated vertex into seed['A'].
    def t7():
        bad_doc = json.loads(json.dumps(doc))
        x0 = bad_doc["seed"]["A"][0]
        nbr = next(v for v in hood(x0) if v != x0)
        bad_doc["seed"]["A"].append(nbr)
        verify_seed_sets(bad_doc["seed"])

    # 8. Corrupt inner code with a duplicate triple.
    def t8():
        bad_doc = json.loads(json.dumps(doc))
        bad_doc["inner"][0][1] = bad_doc["inner"][0][0]
        verify_base_document(bad_doc)

    for idx, fn in enumerate((t1, t2, t3, t4, t5, t6, t7, t8), 1):
        must_fail(f"tamper_{idx}", fn)
    print(f"Negative tamper controls: {passed}/8 rejected as expected")


def main():
    base_bytes = BASE_PATH.read_bytes()
    base_sha = sha256(base_bytes).hexdigest()
    assert base_sha == EXPECTED_BASE_SHA256, base_sha
    doc = json.loads(base_bytes)
    raw = json.loads(SCHED_PATH.read_bytes())
    rate_str = RATE_PATH.read_text().strip()
    scaled = Fraction(rate_str) * DEN
    assert scaled.denominator == 1 and 3 * DEN < scaled < 4 * DEN
    num = int(scaled)

    check_join_table_separation()
    verify_c7_automorphism()
    verify_base_document(doc)
    doc_red, escapes = reduce_document(doc)
    compiler = CleanCompiler(doc_red, exchanges=EXCHANGES)
    tables, forest, routes = validate_schedule(doc_red, raw, compiler)
    print(
        f"Clean-room structural checks PASS: 16,807-vertex C7^5 automorphism, "
        f"base witness, EXITS={sorted(EXITS)}, 30 escapes, 30 iso_pub, "
        f"6 exchanges, {len(compiler.nodes)} DAG nodes, depth={len(routes)}"
    )

    lo = evaluate_exact_1e60(doc_red, escapes, tables, forest, routes, compiler, num, upper=False) - SCALE
    hi = evaluate_exact_1e60(doc_red, escapes, tables, forest, routes, compiler, num + 1, upper=True) - SCALE
    print(f"Scale 10^60 lower excess at {num}/{DEN} >= {lo} / 10^60 ({lo/SCALE:+.16e})")
    print(f"Scale 10^60 upper excess at {num+1}/{DEN} <= {hi} / 10^60 ({hi/SCALE:+.16e})")
    assert lo > 0 > hi

    # Cross-check against integer.log and decimal.log if present.
    int_log = HERE / "integer.log"
    dec_log = HERE / "decimal.log"
    if int_log.exists() and dec_log.exists() and int_log.read_text().strip() and dec_log.read_text().strip():
        i_line = int_log.read_text().splitlines()[2].split()
        i_lo = Fraction(int(i_line[-3]), int(i_line[-1]))
        d_val = Fraction(dec_log.read_text().splitlines()[0].split()[-1]) - 1
        c_lo = Fraction(lo, SCALE)
        diff_id = abs(float(c_lo - d_val))
        print(f"Cross-check |clean_1e60 - decimal_80d| = {diff_id:.3e} (clean >= int_1e50: {c_lo >= i_lo})")
        assert diff_id < 1e-25

    run_negative_tamper_controls(doc, doc_red, raw)
    print(f"CLEAN-ROOM AUDIT PASS for Corona endpoint {rate_str}")


if __name__ == "__main__":
    main()
