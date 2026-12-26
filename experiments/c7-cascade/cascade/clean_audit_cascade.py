"""Independent clean-room verifier for the 85-round c7-cascade certificate.

Zero imports from cascade/graph.py, cascade/check_cascade.py,
cascade/decimal_cascade.py, orbit/profiles.py, multilist/verify.py, or
c7-pair-trades/iterated/iter_check.py. Re-derives C7^5 separation, the order-4
automorphism f on all 16,807 vertices, all 4,210 public nodes, all 208 base +
14 short rows, all join rules, the 4-sign histogram separation-graph compiler
with calls in both public branches, direct word-set leaf checks, exact integer
interval arithmetic at scale 10^60, and 8 planted negative tamper controls
using only Python 3.10+ standard library and the raw JSON/text inputs.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are enforced")

HERE = Path(__file__).resolve().parent
CASCADE_ROOT = HERE.parent
BASE_PATH = CASCADE_ROOT.parent / "c7-pair-trades" / "strongest.json"
SCHED_PATH = HERE / "schedule.json"
RATE_PATH = HERE / "rate.txt"

EXPECTED_SHA256 = {
    BASE_PATH: "da1de93507a0bbad82be6af8839d72512c7008cbc76dbaf4f8c98c9e83d5b70e",
    SCHED_PATH: "a4df79f532a7ebf5a3cdbb4cceefb11537c89dcc6be78f14349fa1f085bd3e69",
}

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
        return {k: tuple(t.translate(PROMOTE_MAP) for t in v) for k, v in raw.items()}
    return raw


def decode5(x: int) -> tuple[int, int, int, int, int]:
    assert isinstance(x, int) and 0 <= x < 16807
    return (
        x % 7,
        (x // 7) % 7,
        (x // 49) % 7,
        (x // 343) % 7,
        (x // 2401) % 7,
    )


def encode5(c: tuple[int, int, int, int, int]) -> int:
    return c[0] + 7 * c[1] + 49 * c[2] + 343 * c[3] + 2401 * c[4]


def words_separated(x: int, y: int) -> bool:
    for shift in (1, 7, 49, 343, 2401):
        if ((x // shift) - (y // shift)) % 7 in (2, 3, 4, 5):
            return True
    return False


def is_independent_c7_5(word_list: list[int]) -> bool:
    if not word_list or len(set(word_list)) != len(word_list):
        return False
    return all(words_separated(a, b) for a, b in combinations(word_list, 2))


def sets_separated_c7_5(xs: list[int], ys: list[int]) -> bool:
    return all(words_separated(a, b) for a in xs for b in ys)


def align_map(x: int) -> int:
    a, b, c, d, e = decode5(x)
    return encode5(((4 - a) % 7, (c + 5) % 7, (4 - e) % 7, (-b) % 7, (d + 2) % 7))


def verify_order4_automorphism(fn) -> None:
    """Prove fn is a genuine order-4 automorphism of C7^{strong 5} on all 16,807 vertices."""
    images = [fn(x) for x in range(16807)]
    assert len(set(images)) == 16807, "Not a bijection on Z_7^5"
    for x in range(16807):
        # Verify order 4: f^4(x) == x
        y = images[images[images[images[x]]]]
        assert y == x, f"f^4({x}) = {y} != {x}"
        # Verify exact preservation of single-coordinate +-1 steps
        cx = decode5(x)
        fx = decode5(images[x])
        for coord in range(5):
            for step in (1, -1):
                ny = list(cx)
                ny[coord] = (ny[coord] + step) % 7
                fy = decode5(images[encode5(tuple(ny))])
                diffs = [((fy[j] - fx[j]) % 7) for j in range(5)]
                nz = [d for d in diffs if d != 0]
                assert len(nz) == 1 and nz[0] in (1, 6), (
                    f"Non-automorphism at x={x}, coord={coord}, step={step}"
                )


def verify_all_join_rules() -> None:
    for terms in ORDINARY_RULES.values():
        for t1, t2 in combinations(terms, 2):
            assert (t1[0] + t2[0] in PLAIN_SEP) or (t1[1] + t2[1] in PLAIN_SEP)
    for a, b in PLAIN_SEP:
        for t1, t2 in product(ORDINARY_RULES[a], ORDINARY_RULES[b]):
            assert (t1[0] + t2[0] in PLAIN_SEP) or (t1[1] + t2[1] in PLAIN_SEP)
    for a, b in product("NAD", repeat=2):
        owners = [k for k in "NAD" if a + b in ORDINARY_RULES[k]]
        assert len(owners) == 1 and (owners[0] == "N") == ((a == "N") == (b == "N"))

    for flags in [(), *product((False, True), repeat=3)]:
        d = join_rules(flags)
        assert set(d.keys()) == set("BHVTIGXLJRKYZW")
        left_rel = (FULL_SEP | PLAIN_SEP | CALL_SEP) if flags else FULL_SEP
        for terms in d.values():
            for t1, t2 in combinations(terms, 2):
                assert (t1[0] + t2[0] in left_rel) or (t1[1] + t2[1] in FULL_SEP)
        for a, b in FULL_SEP:
            for t1, t2 in product(d[a], d[b]):
                assert (t1[0] + t2[0] in left_rel) or (t1[1] + t2[1] in FULL_SEP)

    plain_join = join_rules((False, False, False))
    for k in "BHVNAD":
        expected = sorted(t.translate(PROMOTE_MAP) for t in ORDINARY_RULES[k])
        actual = sorted(t.translate(PROMOTE_MAP) for t in plain_join[k.translate(PROMOTE_MAP)])
        assert actual == expected


def verify_seed_table(seed_dict: dict[str, list[int]]) -> None:
    assert set(seed_dict.keys()) == set("BHVNAD")
    for words in seed_dict.values():
        assert is_independent_c7_5(words)
    for flip in (False, True):
        r = {k: list(v) for k, v in seed_dict.items()}
        if flip:
            r["A"], r["D"] = r["D"], r["A"]
            r["H"], r["V"] = r["V"], r["H"]
        r.update(
            T=r["N"], I=r["A"], G=r["D"], L=r["N"], R=r["D"], K=r["D"], Y=r["A"], Z=r["N"],
            X=list(set(r["N"]) | set(r["D"])),
            J=list(set(r["N"]) | set(r["A"])),
            W=list(set(r["N"]) | set(r["D"])),
        )
        for a, b in PLAIN_SEP | FULL_SEP:
            assert sets_separated_c7_5(r[a], r[b])


def freeze_obj(obj):
    return tuple(freeze_obj(x) for x in obj) if isinstance(obj, list) else obj


def verify_public_dag_and_rows(doc: dict, short_rows=SHORT_ROWS):
    seed = doc["seed"]
    verify_seed_table(seed)
    even_seed = list(seed["N"])
    odd_seed = list(seed["A"]) + list(seed["D"])
    assert len(set(even_seed)) == 322 and len(set(odd_seed)) == 45

    @cache
    def single_sign(w: int) -> int:
        ce = any(not words_separated(w, s) for s in even_seed)
        co = any(not words_separated(w, s) for s in odd_seed)
        assert ce or co
        return int(ce) - int(co)

    @cache
    def orbit4_sign(w: int) -> tuple[int, int, int, int]:
        x = w
        out = []
        for _ in range(4):
            out.append(single_sign(x))
            x = align_map(x)
        assert x == w
        return tuple(out)

    public = doc["public"]
    widths = {}
    leaf_words = {}
    pub_hists = {}

    @cache
    def nodes_sep(i: int, j: int) -> bool:
        if i < 0 or j < 0:
            return False
        assert widths[i] == widths[j]
        if i in leaf_words:
            assert j in leaf_words
            return sets_separated_c7_5(leaf_words[i], leaf_words[j])
        assert j not in leaf_words
        return all(
            nodes_sep(a, c) or nodes_sep(b, d)
            for a, b in public[i]
            for c, d in public[j]
        )

    def span_of(idx: int) -> int:
        return -idx if idx < 0 else widths[idx]

    def hist_of(idx: int) -> Counter:
        return Counter({(0, (0, 0, 0, 0)): 1}) if idx < 0 else pub_hists[idx]

    for idx, node in enumerate(public):
        assert len(node) > 0
        h = Counter()
        if isinstance(node[0], int):
            assert all(isinstance(v, int) for v in node)
            assert is_independent_c7_5(node)
            widths[idx] = 1
            leaf_words[idx] = list(node)
            for v in node:
                h[(1, orbit4_sign(v))] += 1
        else:
            assert all(
                isinstance(pair, list) and len(pair) == 2 and all(isinstance(x, int) and x < idx for x in pair)
                for pair in node
            )
            shapes = {(span_of(a), span_of(b)) for a, b in node}
            assert len(shapes) == 1
            lw, rw = next(iter(shapes))
            widths[idx] = lw + rw
            for (a, b), (p, q) in combinations(node, 2):
                assert nodes_sep(a, p) or nodes_sep(b, q)
            for a, b in node:
                ha, hb = hist_of(a), hist_of(b)
                for (da, sa), ca in ha.items():
                    row = SIGN_MUL[sa]
                    for (db, sb), cb in hb.items():
                        h[(da + db, row[sb])] += ca * cb
        pub_hists[idx] = h

    # Verify alternate seed & automorphism image
    alt_seed = {role: public[idx] for role, idx in ALT_ATOM_INDEX.items()}
    for role in ALT_ATOM_INDEX:
        assert len(alt_seed[role]) == len(seed[role])
    for role in "NAD":
        assert set(alt_seed[role]) == {align_map(x) for x in seed[role]}
    verify_seed_table(alt_seed)

    def check_rows(k: int, rows, ncols: int) -> None:
        for u, pat in rows:
            assert span_of(u) == k and len(pat) == ncols
            assert set(pat) <= set("*BHVTIGXLJRKYZW")
        for (u1, p1), (u2, p2) in combinations(rows, 2):
            assert nodes_sep(u1, u2) or any(
                a + b in FULL_SEP for a, b in zip(p1, p2, strict=True)
            )

    for k, (rows, trees) in enumerate(zip(doc["rows"], doc["trees"], strict=True), 1):
        check_rows(k, rows, len(trees))
    check_rows(1, short_rows, 2)

    seed_hist1 = Counter((1, orbit4_sign(w)) for a in "NAD" for w in seed[a])
    return pub_hists, leaf_words, seed_hist1


class CleanCompiler:
    """Independent expression-DAG & separation-graph compiler for Cascade."""

    def __init__(self, doc: dict, pub_hists: dict, leaf_words: dict, seed_hist1: Counter, force_unsafe_T: bool = False):
        self.doc = doc
        self.pub_hists = pub_hists
        self.leaf_words = leaf_words
        self.seed_hist1 = seed_hist1
        self.force_unsafe_T = force_unsafe_T
        self.nodes: list[tuple] = []
        self.id_map: dict[tuple, int] = {}
        self.wild_id = self.add_const(Counter({(0, (0, 0, 0, 0)): 1}))
        self.triples = doc["inner"][0]
        assert len(self.triples) == 18
        for w in self.triples:
            assert len(w) == 3 and w.strip("*") and set(w) <= set("*BHVTIGXLJRKYZW")
        for w1, w2 in combinations(self.triples, 2):
            assert any(a + b in FULL_SEP for a, b in zip(w1, w2, strict=True))

    def intern(self, op: str, args) -> int:
        key = (op, args)
        if key not in self.id_map:
            self.id_map[key] = len(self.nodes)
            self.nodes.append(key)
        return self.id_map[key]

    def add_const(self, hist: Counter) -> int:
        items = tuple(sorted((d, s, n) for (d, s), n in hist.items()))
        return self.intern("const", items)

    def add_sum(self, ids) -> int:
        args = tuple(sorted(ids))
        return args[0] if len(args) == 1 else self.intern("sum", args)

    def add_mul(self, a: int, b: int) -> int:
        return self.intern("mul", (a, b) if a <= b else (b, a))

    @cache
    def initial_hist(self, k: int) -> Counter:
        if k == 1:
            return self.seed_hist1
        prev = self.initial_hist(k - 1)
        out = Counter()
        for (d1, s1), c1 in prev.items():
            row = SIGN_MUL[s1]
            for (d2, s2), c2 in self.seed_hist1.items():
                out[(d1 + d2, row[s2])] += c1 * c2
        return out

    @cache
    def leaf_sep(self, i: int, j: int) -> bool:
        return sets_separated_c7_5(self.leaf_words[i], self.leaf_words[j])

    @cache
    def tree_span(self, t) -> int:
        return 1 if isinstance(t, str) else self.tree_span(t[0]) + self.tree_span(t[1])

    def choose_leaf(self, orient: str, role: str, req_nbrs: frozenset[str], is_frozen: bool) -> tuple[int, ...]:
        assert orient in ("a", "b")
        h_i, v_i, i_i, g_i = (4, 6, 0, 2) if orient == "a" else (6, 4, 2, 0)
        if not is_frozen:
            if self.force_unsafe_T and role == "T":
                return (3,)
            if role in "NTLZ" and ("V" if orient == "a" else "H") not in req_nbrs:
                return (3,)
            if role == "J" and orient == "a":
                return (7,)
        return {
            "B": (1,), "H": (h_i,), "V": (v_i,), "N": (5,), "A": (i_i,), "D": (g_i,),
            "T": (5,), "I": (i_i,), "G": (g_i,), "L": (5,), "Y": (i_i,), "Z": (5,),
            "R": (g_i,), "K": (g_i,), "X": (5, g_i), "J": (5, i_i), "W": (5, g_i),
        }[role]

    def leaf_node(self, atom_ids: tuple[int, ...]) -> int:
        for u, v in combinations(atom_ids, 2):
            assert self.leaf_sep(u, v)
        return self.add_sum(self.add_const(self.pub_hists[i]) for i in atom_ids)

    def special_node(self, tree, sym: str) -> int:
        if sym == "*":
            return self.wild_id
        pos = "pqrsuv".index(sym)
        kw = self.tree_span(tree[0])
        opt_idx = tree[2 + pos // 2]
        assert opt_idx >= 0
        return self.intern("call", (kw, opt_idx, pos % 2))

    def walk(self, tree, verts: list[tuple[str, bool]], req_edges: set[tuple[int, int]], is_prefix: bool = False):
        nbrs = [set() for _ in verts]
        for u, v in req_edges:
            assert u != v
            nbrs[u].add(verts[v][0])
            nbrs[v].add(verts[u][0])

        if isinstance(tree, str):
            chosen = []
            for (role, frz), ns in zip(verts, nbrs, strict=True):
                req_f = frozenset(ns)
                atoms = self.choose_leaf(tree, role, req_f, frz)
                std_atoms = self.choose_leaf(tree, role, req_f, True)
                actual_words = [w for idx in atoms for w in self.leaf_words[idx]]
                std_words = [w for idx in std_atoms for w in self.leaf_words[idx]]
                assert len(actual_words) == len(std_words)
                assert is_independent_c7_5(actual_words)
                chosen.append(atoms)
            for u, v in req_edges:
                for i1 in chosen[u]:
                    for i2 in chosen[v]:
                        assert self.leaf_sep(i1, i2), (
                            f"Leaf separation failed on {tree}: {verts[u]}({chosen[u]}) vs {verts[v]}({chosen[v]})"
                        )
            return [self.leaf_node(a) for a in chosen]

        flags = tuple(x >= 0 for x in tree[2:])
        if not flags:
            # 2-entry main join: no N,A,D roles should be active here
            assert all(role not in "NAD" for role, _ in verts)
        rmap = dict(join_rules(flags))
        for k in "NAD":
            rmap[k] = ORDINARY_RULES[k]

        expanded = []
        groups = []
        for role, frz in verts:
            start = len(expanded)
            for term in rmap[role]:
                if frz:
                    assert term[0] not in SPECIAL_SYMS
                expanded.append((term[0], term[1].translate(PROMOTE_MAP), frz))
            groups.append(list(range(start, len(expanded))))

        obligations = []
        for g in groups:
            obligations.extend(combinations(g, 2))
        for u, v in req_edges:
            obligations.extend(product(groups[u], groups[v]))

        left_edges = []
        right_edges = []
        left_frozen = {idx for idx, (_, _, frz) in enumerate(expanded) if frz}
        left_allowed = FULL_SEP | PLAIN_SEP | CALL_SEP

        for i, j in obligations:
            la, ra, _ = expanded[i]
            lb, rb, _ = expanded[j]
            can_l = (la + lb) in left_allowed
            can_r = (ra + rb) in FULL_SEP
            assert can_l or can_r
            if can_r and (not can_l or "N" in (la, lb)):
                right_edges.append((i, j))
            elif la in SPECIAL_SYMS or lb in SPECIAL_SYMS:
                assert (la + lb) in CALL_SEP
                if la == "N":
                    left_frozen.add(i)
                if lb == "N":
                    left_frozen.add(j)
            else:
                left_edges.append((i, j))

        def recurse_side(side: int, elist: list[tuple[int, int]]):
            side_nbrs = [set() for _ in expanded]
            for i, j in elist:
                side_nbrs[i].add(expanded[j][side])
                side_nbrs[j].add(expanded[i][side])
            key_map = {}
            term_vid = {}
            for i, (la, ra, frz) in enumerate(expanded):
                sym = la if side == 0 else ra
                if sym in SPECIAL_SYMS:
                    assert side == 0, f"Unexpected special symbol {sym} on right child"
                    continue
                is_frz = (i in left_frozen) if side == 0 else frz
                key = (sym, is_frz, frozenset(side_nbrs[i]))
                if key not in key_map:
                    key_map[key] = len(key_map)
                term_vid[i] = key_map[key]
            c_verts = [(sym, frz) for sym, frz, _ in key_map]
            c_edges = set()
            for i, j in elist:
                vi, vj = term_vid[i], term_vid[j]
                assert vi != vj
                c_edges.add((vi, vj) if vi < vj else (vj, vi))
            c_nodes = self.walk(tree[side], c_verts, c_edges, False)
            return [
                c_nodes[term_vid[i]] if i in term_vid else self.special_node(tree, expanded[i][0])
                for i in range(len(expanded))
            ]

        l_nodes = recurse_side(0, left_edges)
        if is_prefix:
            return [tuple((expanded[i][0], expanded[i][1], l_nodes[i]) for i in g) for g in groups]
        r_nodes = recurse_side(1, right_edges)
        return [self.add_sum(self.add_mul(l_nodes[i], r_nodes[i]) for i in g) for g in groups]

    @cache
    def compile_plan(self, k: int, key: str, t):
        if key in ("base", "small"):
            rows = SHORT_ROWS if key == "small" else self.doc["rows"][k - 1]
            return [(pat, self.add_const(self.pub_hists[u])) for u, pat in rows]
        init_edges = {
            (j, i)
            for i in range(len(self.triples))
            for j in range(i)
            if not any(a + b in FULL_SEP for a, b in zip(self.triples[i][1:], self.triples[j][1:], strict=True))
        }
        for j, i in init_edges:
            assert (self.triples[i][0] + self.triples[j][0]) in FULL_SEP
        is_p = (key == "p")
        res = self.walk(t, [(w[0], False) for w in self.triples], init_edges, is_p)
        if not is_p:
            res = [((w[0], "*", node_id),) for w, node_id in zip(self.triples, res, strict=True)]
        out = []
        for (_, y, z), parts in zip(self.triples, res, strict=True):
            tail_yz = (z + y) if key == "1" else (y + z)
            for _, last_sym, node_id in parts:
                out.append((last_sym + tail_yz, node_id))
        return out


def validate_and_evaluate(
    doc: dict,
    pub_hists: dict,
    leaf_words: dict,
    seed_hist1: Counter,
    sched: dict,
    num: int,
    den: int,
    upper: bool = False,
    force_unsafe_T: bool = False,
):
    tables = freeze_obj(sched["tables"])
    forest = freeze_obj(sched["terminal"])
    depth = sched["depth"]
    assert isinstance(depth, int) and depth > 0
    assert len(tables) == len(doc["rows"]) == 11
    assert len(forest) == 3

    @cache
    def tree_width(tree, mode: str = "main") -> int:
        if isinstance(tree, str):
            assert tree in ("a", "b")
            return 1
        assert isinstance(tree, tuple) and len(tree) in (2, 5)
        if len(tree) == 2:
            assert mode == "main"
            return tree_width(tree[0], "main") + tree_width(tree[1], "main")
        left_mode = "plain" if mode == "plain" else "spine"
        right_mode = "main" if mode == "main" else "plain"
        kw = tree_width(tree[0], left_mode)
        hw = tree_width(tree[1], right_mode)
        for idx in tree[2:]:
            assert isinstance(idx, int) and idx >= -1
            if idx >= 0:
                assert mode != "plain" and 1 <= kw <= len(tables) and idx < len(tables[kw - 1])
        return kw + hw

    compiler = CleanCompiler(doc, pub_hists, leaf_words, seed_hist1, force_unsafe_T=force_unsafe_T)
    kinds = Counter()
    plans = {}
    for k, opts in enumerate(tables, 1):
        for opt_idx, (key, trees) in enumerate(opts):
            kinds[key] += 1
            if key == "base":
                assert len(trees) == len(doc["trees"][k - 1])
                plans[(k, opt_idx)] = compiler.compile_plan(k, key, None)
            elif key == "small":
                assert k == 1 and len(trees) == 2
                plans[(k, opt_idx)] = compiler.compile_plan(k, key, None)
            else:
                assert key in ("0", "1", "p") and len(trees) == 3
                t0 = trees[0]
                if key == "p":
                    assert isinstance(t0, tuple) and len(t0) == 5 and tree_width(t0[0], "spine") == k
                else:
                    assert tree_width(t0, "main") == k
                tree_width(t0, "main")
                plans[(k, opt_idx)] = compiler.compile_plan(k, key, t0)
            for t in trees:
                tree_width(t, "main")

    twidths = [tree_width(t, "main") for t in forest]

    # Exact directed integer arithmetic at independent scale 10^60
    SCALE = 10**60

    def div_dir(a: int, b: int) -> int:
        return (a + b - 1) // b if upper else a // b

    def mul_dir(a: int, b: int) -> int:
        return div_dir(a * b, SCALE)

    def prod_dir(vals) -> int:
        acc = SCALE
        for x in vals:
            acc = mul_dir(acc, x)
        return acc

    z5 = div_dir(SCALE * (den**5), num**5)

    @cache
    def z5_pow(e: int) -> int:
        return prod_dir([z5] * e)

    const_eval = {}
    for nid, (op, args) in enumerate(compiler.nodes):
        if op == "const":
            c = {}
            for d, s, cnt in args:
                c[s] = c.get(s, 0) + cnt * z5_pow(d)
            const_eval[nid] = c

    def split_pq(h: dict) -> tuple[int, int]:
        p_tot = q_tot = 0
        for s, val in h.items():
            if s[0] == -1:
                q_tot += val
            else:
                p_tot += val
        return p_tot, q_tot

    @cache
    def eval_tree(tree, mode: str = "main") -> dict[str, int]:
        if isinstance(tree, str):
            v = {a: len(words) * z5 for a, words in doc["seed"].items()}
            if tree == "b":
                v["A"], v["D"] = v["D"], v["A"]
                v["H"], v["V"] = v["V"], v["H"]
            v.update(
                T=v["N"], I=v["A"], G=v["D"], L=v["N"], R=v["D"], K=v["D"],
                Y=v["A"], Z=v["N"], J=v["N"] + v["A"], X=v["N"] + v["D"], W=v["N"] + v["D"],
            )
            v["*"] = SCALE
            return v
        if len(tree) == 2:
            lv = eval_tree(tree[0], "main")
            rv = eval_tree(tree[1], "main")
            flags = ()
        else:
            lm = "plain" if mode == "plain" else "spine"
            rm = "main" if mode == "main" else "plain"
            lv = eval_tree(tree[0], lm).copy()
            rv = eval_tree(tree[1], rm)
            kw = tree_width(tree[0], lm)
            for (ps, qs), idx in zip(CALL_SLOTS, tree[2:], strict=True):
                if idx >= 0:
                    lv[ps], lv[qs] = prev_pq[kw - 1][idx]
            flags = tuple(idx >= 0 for idx in tree[2:])
        spec = dict(join_rules(flags))
        if mode != "main":
            for k in "NAD":
                spec[k] = ORDINARY_RULES[k]
        out = {
            role: sum(mul_dir(lv[t[0]], rv[t[1]]) for t in terms)
            for role, terms in spec.items()
        }
        out["*"] = SCALE
        return out

    hist = [
        [
            {s: cnt * z5_pow(d) for (d, s), cnt in compiler.initial_hist(k).items()}
        ] * len(opts)
        for k, opts in enumerate(tables, 1)
    ]

    for _ in range(depth):
        prev_pq = [[split_pq(h) for h in row] for row in hist]
        # Forward-evaluate DAG nodes in topological order (all children have smaller IDs)
        dag_val = [None] * len(compiler.nodes)
        for nid, (op, args) in enumerate(compiler.nodes):
            if op == "const":
                dag_val[nid] = const_eval[nid]
            elif op == "call":
                kw, opt_idx, want_q = args
                dag_val[nid] = {
                    s[1:] + s[:1]: val
                    for s, val in hist[kw - 1][opt_idx].items()
                    if (s[0] == -1) == bool(want_q)
                }
            elif op == "sum":
                acc = {}
                for cid in args:
                    for s, val in dag_val[cid].items():
                        acc[s] = acc.get(s, 0) + val
                dag_val[nid] = acc
            else:
                assert op == "mul"
                la, rb = dag_val[args[0]], dag_val[args[1]]
                acc = {}
                for s1, v1 in la.items():
                    row = SIGN_MUL[s1]
                    for s2, v2 in rb.items():
                        s_out = row[s2]
                        acc[s_out] = acc.get(s_out, 0) + v1 * v2
                dag_val[nid] = {s: div_dir(v, SCALE) for s, v in acc.items()}

        next_hist = []
        for k, opts in enumerate(tables, 1):
            row_out = []
            for opt_idx, (key, trees) in enumerate(opts):
                if key in ("base", "small"):
                    cols = [eval_tree(t, "main") for t in trees]
                else:
                    cols = [
                        eval_tree(trees[0][1], "main") if key == "p" else {"*": SCALE},
                        eval_tree(trees[1], "main"),
                        eval_tree(trees[2], "main"),
                    ]
                out = {}
                for pat, nid in plans[(k, opt_idx)]:
                    fac = prod_dir(col[ch] for col, ch in zip(cols, pat, strict=True))
                    for s, val in dag_val[nid].items():
                        out[s] = out.get(s, 0) + mul_dir(fac, val)
                row_out.append(out)
            next_hist.append(row_out)
        hist = next_hist
        eval_tree.cache_clear()

    prev_pq = [[split_pq(h) for h in row] for row in hist]
    term_cols = [eval_tree(t, "main") for t in forest]
    total = sum(
        prod_dir(col[ch] for col, ch in zip(term_cols, w, strict=True))
        for w in doc["inner"][0]
    )
    return total, SCALE, dict(kinds), twidths, len(compiler.nodes)


def run_negative_controls(doc, pub_hists, leaf_words, seed_hist1, sched, num, den) -> None:
    passed = 0

    # Control 1: Bumped rate num + 1 must fail lower bound
    w_hi, scale, *_ = validate_and_evaluate(doc, pub_hists, leaf_words, seed_hist1, sched, num + 1, den, upper=False)
    assert w_hi < scale
    passed += 1

    # Control 2: Unsafe T -> 3 leaf replacement adjacent to V must fail leaf word-set separation
    try:
        validate_and_evaluate(doc, pub_hists, leaf_words, seed_hist1, sched, num, den, force_unsafe_T=True)
        raise RuntimeError("Control 2 failed")
    except AssertionError:
        passed += 1

    # Control 3: Corrupted align map (non-automorphism) must be rejected
    def bad_align(x: int) -> int:
        if x == 0:
            return align_map(1)
        if x == 1:
            return align_map(0)
        return align_map(x)

    try:
        verify_order4_automorphism(bad_align)
        raise RuntimeError("Control 3 failed")
    except AssertionError:
        passed += 1

    # Control 4: Call inside right branch of a spine (left child of 5-entry join) must be rejected
    bad_s1 = json.loads(json.dumps(sched))
    bad_s1["tables"][3].insert(0, ["0", [[["a", ["a", "b", 0, 0, -1], 0, 0, -1], "b", 0, 0, -1], "a", "b"]])
    try:
        validate_and_evaluate(doc, pub_hists, leaf_words, seed_hist1, bad_s1, num, den)
        raise RuntimeError("Control 4 failed")
    except AssertionError:
        passed += 1

    # Control 5: Out-of-bounds call index must be rejected
    bad_s2 = json.loads(json.dumps(sched))
    bad_s2["tables"][0].insert(0, ["p", [["a", "b", 999, 0, 0], "a", "b"]])
    try:
        validate_and_evaluate(doc, pub_hists, leaf_words, seed_hist1, bad_s2, num, den)
        raise RuntimeError("Control 5 failed")
    except AssertionError:
        passed += 1

    # Control 6: Mismatched prefix spine width must be rejected
    bad_s3 = json.loads(json.dumps(sched))
    bad_s3["tables"][0].insert(0, ["p", [[["a", "b", 0, 0, 0], "b", 0, 0, 0], "a", "b"]])
    try:
        validate_and_evaluate(doc, pub_hists, leaf_words, seed_hist1, bad_s3, num, den)
        raise RuntimeError("Control 6 failed")
    except AssertionError:
        passed += 1

    # Control 7: Conflicting duplicate SHORT row must be rejected
    try:
        verify_public_dag_and_rows(doc, short_rows=SHORT_ROWS + ((2, "HB"),))
        raise RuntimeError("Control 7 failed")
    except AssertionError:
        passed += 1

    # Control 8: Orbit schedule (no calls in right public branches) must fail at Cascade rate
    orbit_sched = json.loads((CASCADE_ROOT / "orbit" / "schedule.json").read_bytes())
    w_orb, scale, *_ = validate_and_evaluate(doc, pub_hists, leaf_words, seed_hist1, orbit_sched, num, den, upper=True)
    assert w_orb < scale
    passed += 1

    print(f"PASS negative tamper controls: {passed}/8 rejected as expected")


def main() -> None:
    for path, expected in EXPECTED_SHA256.items():
        actual = sha256(path.read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {path}: {actual} != {expected}"
    print("PASS input SHA-256 pins verified")

    verify_order4_automorphism(align_map)
    print("PASS align_map verified as exact order-4 C7^5 automorphism on all 16,807 vertices")

    verify_all_join_rules()
    print("PASS all 9 join-rule modes and ordinary parity laws verified")

    doc = json.loads(BASE_PATH.read_bytes())
    sched = json.loads(SCHED_PATH.read_bytes())
    pub_hists, leaf_words, seed_hist1 = verify_public_dag_and_rows(doc)
    print(f"PASS seeds, alternate seeds, {len(pub_hists)} public nodes, 208 base rows, 14 short rows")

    rate_str = RATE_PATH.read_text().strip()
    den = 10**14
    frac = Fraction(rate_str) * den
    assert frac.denominator == 1 and 3 * den < frac < 4 * den
    num = int(frac)

    w_lo, scale, kinds, twidths, n_dag = validate_and_evaluate(
        doc, pub_hists, leaf_words, seed_hist1, sched, num, den, upper=False
    )
    w_hi, _, _, _, _ = validate_and_evaluate(
        doc, pub_hists, leaf_words, seed_hist1, sched, num + 1, den, upper=True
    )
    ex_lo = w_lo - scale
    ex_hi = w_hi - scale
    print(f"PASS clean-room Cascade compiler ({n_dag} DAG nodes), kinds={kinds}, terminal={twidths}")
    print(f"Clean-room scale 10^60 excess at {num}/{den} >= {ex_lo} / 10^60")
    print(f"Clean-room scale 10^60 excess at {num + 1}/{den} <= {ex_hi} / 10^60")
    assert ex_lo > 0 > ex_hi

    x = Fraction("3.31766720739409540")
    c = x / (7 - x)
    assert c > Fraction(4, 5) and 8 * c**3 - 4 * c**2 - 4 * c + 1 > 0
    print("PASS Lovasz upper-bound outward rounding")

    run_negative_controls(doc, pub_hists, leaf_words, seed_hist1, sched, num, den)
    print(f"CLEAN-ROOM CASCADE AUDIT PASS: Theta(C7) > {num}/{den} = {rate_str}")


if __name__ == "__main__":
    main()
