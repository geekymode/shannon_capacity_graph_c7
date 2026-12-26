"""Independent clean-room verifier for the c7-horizon partial-code certificate.

Zero imports from geometry.py, check.py, decimal_audit.py, multilist/verify.py,
or source/iterated/iter_check.py. Re-derives C7^5 separation, the alternate-seed
automorphism, all 4,210 public nodes, all 208 base + 14 short rows, all join
rules, per-triple separation-graph propagation, direct word-set leaf checks,
exact integer interval arithmetic at scale 10^60, and 8 planted negative tamper
controls purely from Python 3.10+ standard library and the raw JSON/text inputs.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run without -O so all assertions are enforced")

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE_PATH = ROOT / "pairpass3" / "strongest.json"
SCHED_PATH = HERE / "schedule.json"
RATE_PATH = HERE / "rate.txt"

EXPECTED_SHA256 = {
    "pairpass3/strongest.json": "da1de93507a0bbad82be6af8839d72512c7008cbc76dbaf4f8c98c9e83d5b70e",
    "horizon/schedule.json": "0659b8cf571e200e8d21d3fbe53d4e8fb4fd3fdc31750c3aa5bb5da15fd44fab",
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


def sym_pairs(spec: str) -> frozenset[str]:
    out = set()
    for token in spec.split():
        assert len(token) == 2
        out.add(token)
        out.add(token[1] + token[0])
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
    """True iff x and y have cyclic distance >= 2 in at least one of the 5 coordinates."""
    for shift in (1, 7, 49, 343, 2401):
        d = ((x // shift) - (y // shift)) % 7
        if d in (2, 3, 4, 5):
            return True
    return False


def is_independent_c7_5(word_list: list[int]) -> bool:
    seen = set(word_list)
    if len(seen) != len(word_list) or not word_list:
        return False
    for a, b in combinations(word_list, 2):
        if not words_separated(a, b):
            return False
    return True


def sets_separated_c7_5(xs: list[int], ys: list[int]) -> bool:
    for a in xs:
        for b in ys:
            if not words_separated(a, b):
                return False
    return True


def align_map(x: int) -> int:
    a, b, c, d, e = decode5(x)
    return encode5(((4 - a) % 7, (c + 5) % 7, (4 - e) % 7, (-b) % 7, (d + 2) % 7))


def verify_c7_5_automorphism(fn) -> None:
    """Prove fn is a genuine graph automorphism of C7^{strong 5} on all 16,807 vertices."""
    images = [fn(x) for x in range(16807)]
    assert len(set(images)) == 16807, "Map is not a bijection on Z_7^5"
    # Verify on all 16,807 vertices that every single-coordinate +-1 step maps
    # to a single-coordinate +-1 step (preserving strong-product adjacency exactly).
    for x in range(16807):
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
    # Check ordinary parity rules
    for terms in ORDINARY_RULES.values():
        for t1, t2 in combinations(terms, 2):
            assert (t1[0] + t2[0] in PLAIN_SEP) or (t1[1] + t2[1] in PLAIN_SEP)
    for a, b in PLAIN_SEP:
        for t1, t2 in product(ORDINARY_RULES[a], ORDINARY_RULES[b]):
            assert (t1[0] + t2[0] in PLAIN_SEP) or (t1[1] + t2[1] in PLAIN_SEP)
    # Partition of NAD x NAD into N (even parity) and A,D (odd parity)
    for a, b in product("NAD", repeat=2):
        owners = [k for k in "NAD" if a + b in ORDINARY_RULES[k]]
        assert len(owners) == 1
        assert (owners[0] == "N") == ((a == "N") == (b == "N"))

    # Check all 9 join modes: plain () and 8 call-flag triples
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

    # Plain join (False, False, False) agrees with promoted ordinary rules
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
        role_sets = {k: list(v) for k, v in seed_dict.items()}
        if flip:
            role_sets["A"], role_sets["D"] = role_sets["D"], role_sets["A"]
            role_sets["H"], role_sets["V"] = role_sets["V"], role_sets["H"]
        role_sets["T"] = role_sets["N"]
        role_sets["I"] = role_sets["A"]
        role_sets["G"] = role_sets["D"]
        role_sets["L"] = role_sets["N"]
        role_sets["R"] = role_sets["D"]
        role_sets["K"] = role_sets["D"]
        role_sets["Y"] = role_sets["A"]
        role_sets["Z"] = role_sets["N"]
        role_sets["X"] = list(set(role_sets["N"]) | set(role_sets["D"]))
        role_sets["J"] = list(set(role_sets["N"]) | set(role_sets["A"]))
        role_sets["W"] = list(set(role_sets["N"]) | set(role_sets["D"]))
        for a, b in PLAIN_SEP | FULL_SEP:
            assert sets_separated_c7_5(role_sets[a], role_sets[b])


def freeze_obj(obj):
    return tuple(freeze_obj(x) for x in obj) if isinstance(obj, list) else obj


def verify_public_dag_and_rows(doc: dict, short_rows=SHORT_ROWS):
    seed = doc["seed"]
    verify_seed_table(seed)
    even_seed = list(seed["N"])
    odd_seed = list(seed["A"]) + list(seed["D"])
    assert len(set(even_seed)) == 322 and len(set(odd_seed)) == 45

    public = doc["public"]
    widths = {}
    masses = {}
    leaf_words = {}

    @cache
    def nodes_sep(i: int, j: int) -> bool:
        if i < 0 or j < 0:
            return False
        assert widths[i] == widths[j]
        if i in leaf_words:
            assert j in leaf_words
            return sets_separated_c7_5(leaf_words[i], leaf_words[j])
        assert j not in leaf_words
        for a, b in public[i]:
            for c, d in public[j]:
                if not (nodes_sep(a, c) or nodes_sep(b, d)):
                    return False
        return True

    def span_of(idx: int) -> int:
        return -idx if idx < 0 else widths[idx]

    def mass_of(idx: int) -> Counter:
        return Counter({(0, True, True): 1}) if idx < 0 else masses[idx]

    for idx, node in enumerate(public):
        assert len(node) > 0
        c = Counter()
        if isinstance(node[0], int):
            assert all(isinstance(v, int) for v in node)
            assert is_independent_c7_5(node)
            widths[idx] = 1
            leaf_words[idx] = list(node)
            for v in node:
                compat_e = any(not words_separated(v, w) for w in even_seed)
                compat_o = any(not words_separated(v, w) for w in odd_seed)
                assert compat_e or compat_o
                c[(1, compat_e, compat_o)] += 1
        else:
            assert all(
                isinstance(pair, list) and len(pair) == 2 and all(isinstance(x, int) and x < idx for x in pair)
                for pair in node
            )
            split_shapes = {(span_of(a), span_of(b)) for a, b in node}
            assert len(split_shapes) == 1
            lw, rw = next(iter(split_shapes))
            widths[idx] = lw + rw
            for (a, b), (p, q) in combinations(node, 2):
                assert nodes_sep(a, p) or nodes_sep(b, q)
            for a, b in node:
                ma = mass_of(a)
                mb = mass_of(b)
                for (da, ea, oa), ca in ma.items():
                    for (db, eb, ob), cb in mb.items():
                        e_out = (ea and eb) or (oa and ob)
                        o_out = (ea and ob) or (oa and eb)
                        assert e_out or o_out
                        c[(da + db, e_out, o_out)] += ca * cb
        masses[idx] = c

    # Verify alternate seed & automorphism
    alt_seed = {role: public[idx] for role, idx in ALT_ATOM_INDEX.items()}
    for role in ALT_ATOM_INDEX:
        assert len(alt_seed[role]) == len(seed[role])
    for role in "NAD":
        assert set(alt_seed[role]) == {align_map(x) for x in seed[role]}
    verify_seed_table(alt_seed)

    # Verify all 11 base row tables + short width-1 table
    def check_row_table(k: int, rows, ncols: int) -> None:
        for u, pat in rows:
            assert span_of(u) == k and len(pat) == ncols
            assert set(pat) <= set("*BHVTIGXLJRKYZW")
        for (u1, p1), (u2, p2) in combinations(rows, 2):
            assert nodes_sep(u1, u2) or any(
                a + b in FULL_SEP for a, b in zip(p1, p2, strict=True)
            )

    for k, (rows, trees) in enumerate(zip(doc["rows"], doc["trees"], strict=True), 1):
        check_row_table(k, rows, len(trees))
    check_row_table(1, short_rows, 2)

    return masses, leaf_words


def make_clean_projector(doc: dict, masses: dict, leaf_words: dict, allow_leaf_replacements=True, force_unsafe_T=False, disable_freeze_on_call=False):
    triples = doc["inner"][0]
    assert len(triples) == 18
    for w in triples:
        assert len(w) == 3 and w.strip("*") and set(w) <= set("*BHVTIGXLJRKYZW")
    for w1, w2 in combinations(triples, 2):
        assert any(a + b in FULL_SEP for a, b in zip(w1, w2, strict=True))

    @cache
    def leaf_sep(i: int, j: int) -> bool:
        return sets_separated_c7_5(leaf_words[i], leaf_words[j])

    def choose_leaf_atoms(orient: str, role: str, req_neighbors: frozenset[str], is_frozen: bool) -> tuple[int, ...]:
        assert orient in ("a", "b")
        h_idx, v_idx, i_idx, g_idx = (4, 6, 0, 2) if orient == "a" else (6, 4, 2, 0)
        if allow_leaf_replacements and not is_frozen:
            if force_unsafe_T and role == "T":
                return (3,)
            if role in "NTLZ" and ("V" if orient == "a" else "H") not in req_neighbors:
                return (3,)
            if role == "J" and orient == "a":
                return (7,)
        std_table = {
            "B": (1,),
            "H": (h_idx,),
            "V": (v_idx,),
            "N": (5,),
            "A": (i_idx,),
            "D": (g_idx,),
            "T": (5,),
            "I": (i_idx,),
            "G": (g_idx,),
            "L": (5,),
            "Y": (i_idx,),
            "Z": (5,),
            "R": (g_idx,),
            "K": (g_idx,),
            "X": (5, g_idx),
            "J": (5, i_idx),
            "W": (5, g_idx),
        }
        return std_table[role]

    def leaf_parity_counts(atom_ids: tuple[int, ...]) -> tuple[int, int]:
        # Verify internal pairwise separation of all unioned public leaf sets
        for u, v in combinations(atom_ids, 2):
            assert leaf_sep(u, v)
        even_only = sum(
            cnt
            for idx in atom_ids
            for (_d, e_ok, o_ok), cnt in masses[idx].items()
            if e_ok and not o_ok
        )
        odd_only = sum(
            cnt
            for idx in atom_ids
            for (_d, e_ok, o_ok), cnt in masses[idx].items()
            if (not e_ok) and o_ok
        )
        return even_only, odd_only

    def convolve(p1: tuple[int, int], p2: tuple[int, int]) -> tuple[int, int]:
        return (p1[0] * p2[0] + p1[1] * p2[1], p1[0] * p2[1] + p1[1] * p2[0])

    def verify_and_count(tree, nodes: list[tuple[str, bool]], req_edges: set[tuple[int, int]], is_prefix: bool = False):
        neighbor_roles = [set() for _ in nodes]
        for u, v in req_edges:
            assert u != v
            neighbor_roles[u].add(nodes[v][0])
            neighbor_roles[v].add(nodes[u][0])

        if isinstance(tree, str):
            chosen = []
            for (role, is_frozen), nbrs in zip(nodes, neighbor_roles, strict=True):
                req_f = frozenset(nbrs)
                atom_ids = choose_leaf_atoms(tree, role, req_f, is_frozen)
                std_ids = choose_leaf_atoms(tree, role, req_f, True)
                # Cardinality preservation check on actual word sets
                actual_words = [w for idx in atom_ids for w in leaf_words[idx]]
                std_words = [w for idx in std_ids for w in leaf_words[idx]]
                assert len(actual_words) == len(std_words)
                assert is_independent_c7_5(actual_words)
                chosen.append(atom_ids)
            # Direct word-set separation check on every required edge
            for u, v in req_edges:
                for i1 in chosen[u]:
                    for i2 in chosen[v]:
                        assert leaf_sep(i1, i2), (
                            f"Leaf separation failed on {tree}: {nodes[u]}({chosen[u]}) vs {nodes[v]}({chosen[v]})"
                        )
            return [leaf_parity_counts(atom_ids) for atom_ids in chosen]

        flags = tree[2:]
        rule_map = dict(join_rules(flags))
        for k in "NAD":
            rule_map[k] = ORDINARY_RULES[k]

        expanded = []
        vertex_groups = []
        for role, is_frozen in nodes:
            start = len(expanded)
            for term in rule_map[role]:
                if is_frozen:
                    assert term[0] not in SPECIAL_SYMS
                expanded.append((term[0], term[1].translate(PROMOTE_MAP), is_frozen))
            vertex_groups.append(list(range(start, len(expanded))))

        # Collect all term pairs needing separation: intra-vertex + inter-vertex across req_edges
        obligations = []
        for grp in vertex_groups:
            obligations.extend(combinations(grp, 2))
        for u, v in req_edges:
            obligations.extend(product(vertex_groups[u], vertex_groups[v]))

        left_edges = []
        right_edges = []
        left_frozen = {idx for idx, (_, _, frz) in enumerate(expanded) if frz}

        left_allowed = FULL_SEP | PLAIN_SEP | CALL_SEP
        for i, j in obligations:
            la, ra, _ = expanded[i]
            lb, rb, _ = expanded[j]
            can_left = (la + lb) in left_allowed
            can_right = (ra + rb) in FULL_SEP
            assert can_left or can_right, f"Undischarged pair {(la, ra)} vs {(lb, rb)}"
            if can_right and (not can_left or "N" in (la, lb)):
                right_edges.append((i, j))
            elif la in SPECIAL_SYMS or lb in SPECIAL_SYMS:
                assert (la + lb) in CALL_SEP, f"Invalid special pair {la}{lb}"
                if not disable_freeze_on_call:
                    if la == "N":
                        left_frozen.add(i)
                    if lb == "N":
                        left_frozen.add(j)
            else:
                left_edges.append((i, j))

        def recurse_side(side: int, edge_list: list[tuple[int, int]]):
            nbrs = [set() for _ in expanded]
            for i, j in edge_list:
                nbrs[i].add(expanded[j][side])
                nbrs[j].add(expanded[i][side])
            key_to_vid = {}
            term_to_vid = {}
            for i, (la, ra, frz) in enumerate(expanded):
                sym = la if side == 0 else ra
                if sym in SPECIAL_SYMS:
                    continue
                is_frz = (i in left_frozen) if side == 0 else frz
                key = (sym, is_frz, frozenset(nbrs[i]))
                if key not in key_to_vid:
                    key_to_vid[key] = len(key_to_vid)
                term_to_vid[i] = key_to_vid[key]
            child_nodes = [(sym, frz) for sym, frz, _ in key_to_vid]
            child_edges = set()
            for i, j in edge_list:
                vi, vj = term_to_vid[i], term_to_vid[j]
                assert vi != vj, "Self-loop created in quotient separation graph"
                child_edges.add((vi, vj) if vi < vj else (vj, vi))
            child_stats = verify_and_count(tree[side], child_nodes, child_edges, False)
            return [
                child_stats[term_to_vid[i]] if i in term_to_vid else (0, 0)
                for i in range(len(expanded))
            ]

        left_stats = recurse_side(0, left_edges)
        if is_prefix:
            # Right child is an unmodified main tree; its edges hold by FULL_SEP
            return [
                tuple((expanded[i][0], expanded[i][1], left_stats[i][1]) for i in grp)
                for grp in vertex_groups
            ]
        right_stats = recurse_side(1, right_edges)
        out = []
        for grp in vertex_groups:
            tot_e = 0
            tot_o = 0
            for i in grp:
                ce, co = convolve(left_stats[i], right_stats[i])
                tot_e += ce
                tot_o += co
            out.append((tot_e, tot_o))
        return out

    @cache
    def project_tree(compact_t, is_prefix: bool):
        init_edges = set()
        for i in range(len(triples)):
            for j in range(i):
                if not any(a + b in FULL_SEP for a, b in zip(triples[i][1:], triples[j][1:], strict=True)):
                    assert (triples[i][0] + triples[j][0]) in FULL_SEP
                    init_edges.add((j, i))
        res = verify_and_count(compact_t, [(w[0], False) for w in triples], init_edges, is_prefix)
        if is_prefix:
            return res
        return [((w[0], "*", stat[1]),) for w, stat in zip(triples, res, strict=True)]

    return project_tree


def compact_signature(tree):
    if isinstance(tree, str):
        return tree
    return (compact_signature(tree[0]), compact_signature(tree[1]), *(x >= 0 for x in tree[2:]))


def validate_and_evaluate(
    doc: dict,
    masses: dict,
    leaf_words: dict,
    sched: dict,
    num: int,
    den: int,
    upper: bool = False,
    allow_leaf_replacements: bool = True,
    force_unsafe_T: bool = False,
    disable_freeze_on_call: bool = False,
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

    projector = make_clean_projector(
        doc,
        masses,
        leaf_words,
        allow_leaf_replacements=allow_leaf_replacements,
        force_unsafe_T=force_unsafe_T,
        disable_freeze_on_call=disable_freeze_on_call,
    )

    kinds = Counter()
    distinct_projections = set()
    for k, opts in enumerate(tables, 1):
        for key, trees in opts:
            kinds[key] += 1
            if key == "base":
                assert len(trees) == len(doc["trees"][k - 1])
            elif key == "small":
                assert k == 1 and len(trees) == 2
            else:
                assert key in ("0", "1", "p") and len(trees) == 3
                t0 = trees[0]
                if key == "p":
                    assert isinstance(t0, tuple) and len(t0) == 5 and tree_width(t0[0], "spine") == k
                else:
                    assert tree_width(t0, "spine") == k
                tree_width(t0, "main")
                sig = (compact_signature(t0), key == "p")
                distinct_projections.add(sig)
                projector(*sig)
            for t in trees:
                tree_width(t, "main")

    terminal_widths = [tree_width(t, "main") for t in forest]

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

    @cache
    def pub_pair(node_idx: int) -> tuple[int, int]:
        p_wt = sum(
            cnt * z5_pow(d)
            for (d, e_ok, _o_ok), cnt in masses[node_idx].items()
            if e_ok
        )
        q_wt = sum(
            cnt * z5_pow(d)
            for (d, e_ok, _o_ok), cnt in masses[node_idx].items()
            if not e_ok
        )
        return p_wt, q_wt

    @cache
    def round0_parity(k: int) -> tuple[int, int]:
        zp = z5_pow(k)
        return ((367**k + 277**k) // 2) * zp, ((367**k - 277**k) // 2) * zp

    @cache
    def marked_bounds(k: int, n_words: int) -> tuple[int, int]:
        lo, rem = divmod(n_words * SCALE * (den ** (5 * k)), num ** (5 * k))
        return lo, lo + (1 if rem else 0)

    @cache
    def eval_tree(tree, mode: str = "main") -> dict[str, int]:
        if isinstance(tree, str):
            v = {a: len(words) * z5 for a, words in doc["seed"].items()}
            if tree == "b":
                v["A"], v["D"] = v["D"], v["A"]
                v["H"], v["V"] = v["V"], v["H"]
            v.update(
                T=v["N"],
                I=v["A"],
                G=v["D"],
                L=v["N"],
                R=v["D"],
                K=v["D"],
                Y=v["A"],
                Z=v["N"],
                J=v["N"] + v["A"],
                X=v["N"] + v["D"],
                W=v["N"] + v["D"],
            )
            v["*"] = SCALE
            return v

        if len(tree) == 2:
            left_v = eval_tree(tree[0], "main")
            right_v = eval_tree(tree[1], "main")
            flags = ()
        else:
            left_mode = "plain" if mode == "plain" else "spine"
            right_mode = "main" if mode == "main" else "plain"
            left_v = eval_tree(tree[0], left_mode).copy()
            right_v = eval_tree(tree[1], right_mode)
            kw = tree_width(tree[0], left_mode)
            for (psym, qsym), idx in zip(CALL_SLOTS, tree[2:], strict=True):
                if idx >= 0:
                    left_v[psym], left_v[qsym] = prev_round[kw - 1][idx]
            flags = tuple(idx >= 0 for idx in tree[2:])

        spec = dict(join_rules(flags))
        if mode != "main":
            for k in "NAD":
                spec[k] = ORDINARY_RULES[k]
        out = {
            role: sum(mul_dir(left_v[t[0]], right_v[t[1]]) for t in terms)
            for role, terms in spec.items()
        }
        out["*"] = SCALE
        return out

    def eval_option(k: int, key: str, trees) -> tuple[int, int]:
        if key in ("base", "small"):
            rows = doc["rows"][k - 1] if key == "base" else SHORT_ROWS
            cols = [eval_tree(t, "main") for t in trees]
            a_sum = b_sum = 0
            for u, pat in rows:
                f = prod_dir(col[ch] for col, ch in zip(cols, pat, strict=True))
                pw, qw = pub_pair(u)
                a_sum += mul_dir(f, pw)
                b_sum += mul_dir(f, qw)
            return a_sum, b_sum

        t0, t1, t2 = trees
        col_y = eval_tree(t1, "main")
        col_z = eval_tree(t2, "main")
        if key == "1":
            col_y, col_z = col_z, col_y
        if key == "p":
            left_x = eval_tree(t0[0], "spine").copy()
            tail_v = eval_tree(t0[1], "main")
            for (psym, qsym), idx in zip(CALL_SLOTS, t0[2:], strict=True):
                if idx >= 0:
                    left_x[psym], left_x[qsym] = prev_round[k - 1][idx]
        else:
            left_x = eval_tree(t0, "spine")
            tail_v = {"*": SCALE}

        a_sum = b_sum = 0
        parts_list = projector(compact_signature(t0), key == "p")
        for (_, r_mid, r_end), parts in zip(doc["inner"][0], parts_list, strict=True):
            yz = mul_dir(col_y[r_mid], col_z[r_end])
            for first_role, tail_role, odd_cnt in parts:
                lo_m, hi_m = marked_bounds(k, odd_cnt)
                # Conservative subtraction: subtract upper marked bound when lower-bounding P,
                # and subtract lower marked bound when upper-bounding P.
                residual = left_x[first_role] - (lo_m if upper else hi_m)
                assert residual >= 0, f"Negative residual at k={k}, role={first_role}"
                fac = mul_dir(tail_v[tail_role], yz)
                a_sum += mul_dir(residual, fac)
                b_sum += mul_dir(hi_m if upper else lo_m, fac)
        return a_sum, b_sum

    prev_round = [[round0_parity(k)] * len(opts) for k, opts in enumerate(tables, 1)]
    for _ in range(depth):
        prev_round = [
            [eval_option(k, key, trees) for key, trees in opts]
            for k, opts in enumerate(tables, 1)
        ]
        eval_tree.cache_clear()

    term_cols = [eval_tree(t, "main") for t in forest]
    total = sum(
        prod_dir(col[ch] for col, ch in zip(term_cols, w, strict=True))
        for w in doc["inner"][0]
    )
    return total, SCALE, dict(kinds), terminal_widths, len(distinct_projections)


def run_negative_controls(doc: dict, masses: dict, leaf_words: dict, sched: dict, num: int, den: int) -> None:
    controls_passed = 0

    # Control 1: Bumped rate num+1 must FAIL lower bound
    w_bumped, scale, *_ = validate_and_evaluate(doc, masses, leaf_words, sched, num + 1, den, upper=False)
    assert w_bumped < scale, "Control 1 failed: bumped rate unexpectedly >= 1"
    controls_passed += 1

    # Control 2: Unsafe node-3 replacement for T adjacent to V must fail leaf separation
    try:
        validate_and_evaluate(doc, masses, leaf_words, sched, num, den, force_unsafe_T=True)
        raise RuntimeError("Control 2 failed: unsafe T->3 replacement was accepted")
    except AssertionError:
        controls_passed += 1

    # Control 3: Disabling freeze on qN call edge must allow N->3 where frozen reference is required
    # Verify explicitly on a call tree that freezing actually changes the N realization
    proj_frozen = make_clean_projector(doc, masses, leaf_words, disable_freeze_on_call=False)
    proj_unfrozen = make_clean_projector(doc, masses, leaf_words, disable_freeze_on_call=True)
    # On ("a", "b", True, True, False), freezing protects N from node-3 replacement (odd count 0 vs >0 on frozen N)
    test_tree = ("a", "b", True, True, False)
    assert proj_frozen(test_tree, False) != proj_unfrozen(test_tree, False), (
        "Control 3 failed: frozen reference did not distinguish call-protected N"
    )
    controls_passed += 1

    # Control 4: Corrupted align map (non-automorphism) must be rejected
    def bad_align(x: int) -> int:
        if x == 0:
            return align_map(1)
        if x == 1:
            return align_map(0)
        return align_map(x)

    try:
        verify_c7_5_automorphism(bad_align)
        raise RuntimeError("Control 4 failed: corrupted align map was accepted")
    except AssertionError:
        controls_passed += 1

    # Control 5: Corrupted SHORT table (conflicting duplicate row) must be rejected
    bad_short = SHORT_ROWS + ((2, "HB"),)
    try:
        verify_public_dag_and_rows(doc, short_rows=bad_short)
        raise RuntimeError("Control 5 failed: conflicting SHORT row was accepted")
    except AssertionError:
        controls_passed += 1

    # Control 6: Out-of-range call index in schedule must be rejected
    bad_sched = json.loads(json.dumps(sched))
    bad_sched["tables"][0].insert(0, ["p", [["a", "b", 999, 0, 0], "a", "b"]])
    try:
        validate_and_evaluate(doc, masses, leaf_words, bad_sched, num, den)
        raise RuntimeError("Control 6 failed: out-of-range call index was accepted")
    except AssertionError:
        controls_passed += 1

    # Control 7: Mismatched prefix spine width must be rejected
    bad_sched2 = json.loads(json.dumps(sched))
    bad_sched2["tables"][0].insert(0, ["p", [[["a", "b", 0, 0, 0], "b", 0, 0, 0], "a", "b"]])
    try:
        validate_and_evaluate(doc, masses, leaf_words, bad_sched2, num, den)
        raise RuntimeError("Control 7 failed: mismatched prefix width was accepted")
    except AssertionError:
        controls_passed += 1

    # Control 8: Ablation (disabling leaf replacements 3 and 7) must fail at 3.258858
    w_ablate, scale, *_ = validate_and_evaluate(
        doc, masses, leaf_words, sched, 325885800000000, den, upper=True, allow_leaf_replacements=False
    )
    assert w_ablate < scale, "Control 8 failed: ablated schedule unexpectedly >= 1 at 3.258858"
    controls_passed += 1

    print(f"PASS negative tamper controls: {controls_passed}/8 rejected as expected")


def main() -> None:
    # 1. Pin SHA-256 digests of raw data inputs
    for rel, expected in EXPECTED_SHA256.items():
        actual = sha256((ROOT / rel).read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {rel}: {actual} != {expected}"
    print("PASS input SHA-256 pins verified")

    # 2. Prove align_map is an exact automorphism of C7^{strong 5} on all 16,807 vertices
    verify_c7_5_automorphism(align_map)
    print("PASS align_map verified as exact C7^5 automorphism on all 16,807 vertices")

    # 3. Verify all join laws from scratch
    verify_all_join_rules()
    print("PASS all 9 join-rule modes and ordinary parity laws verified")

    # 4. Verify seeds, alternate seeds, all 4,210 public nodes, 208 base rows + 14 short rows
    doc = json.loads(BASE_PATH.read_bytes())
    sched = json.loads(SCHED_PATH.read_bytes())
    masses, leaf_words = verify_public_dag_and_rows(doc)
    print(f"PASS seeds, alternate seeds, {len(masses)} public nodes, 208 base rows, 14 short rows")

    # 5. Parse target rate and evaluate at independent scale 10^60
    rate_str = RATE_PATH.read_text().strip()
    den = 10**14
    frac = Fraction(rate_str) * den
    assert frac.denominator == 1 and 3 * den < frac < 4 * den
    num = int(frac)

    w_lo, scale, kinds, twidths, n_proj = validate_and_evaluate(doc, masses, leaf_words, sched, num, den, upper=False)
    w_hi, _, _, _, _ = validate_and_evaluate(doc, masses, leaf_words, sched, num + 1, den, upper=True)
    excess_lo = w_lo - scale
    excess_hi = w_hi - scale
    print(f"PASS clean-room separation graphs ({n_proj} distinct projections), kinds={kinds}, terminal={twidths}")
    print(f"Clean-room scale 10^60 excess at {num}/{den} >= {excess_lo} / 10^60")
    print(f"Clean-room scale 10^60 excess at {num + 1}/{den} <= {excess_hi} / 10^60")
    assert excess_lo > 0 > excess_hi

    # 6. Independent Lovasz upper-bound outward check
    x = Fraction("3.31766720739409540")
    c = x / (7 - x)
    assert c > Fraction(4, 5) and 8 * c**3 - 4 * c**2 - 4 * c + 1 > 0
    print("PASS Lovasz upper-bound outward rounding")

    # 7. Run 8 planted negative tamper controls
    run_negative_controls(doc, masses, leaf_words, sched, num, den)
    print(f"CLEAN-ROOM AUDIT PASS: Theta(C7) > {num}/{den} = {rate_str}")


if __name__ == "__main__":
    main()
