#!/usr/bin/env python3
"""Standalone zero-dependency exact integer verifier for Constant 9a ([Kamieth2026-9a]).

Verifies, with ZERO floating-point arithmetic:
1. Exact SHA-256 checksums of plan.json, totals.json, and listing.json.gz (decompressed).
2. Complete 176-node 5D refinement DAG:
   - All 18 5D leaf codes are valid independent sets in C_7^{\boxtimes 5} (Z_7^5).
   - All 176 DAG nodes have uniform split widths 1 <= w <= 9 and valid back-references.
   - All 806 internal disjoint-product pairs satisfy recursive 5D separation.
   - All 9 root maps (widths 1..9, 11 labels) satisfy all 23 canonical separation edges
     (207 undirected / 414 directed edges).
3. Complete 295-signature exact integer bilateral balance & gain-floor certificate:
   - All 295 multipliers C_s > 0.
   - Exact 26,818-bit partition sum Z matching totals.json (SHA-256 265cdeaf...).
   - All 36 supply-equals-demand equalities B_t = requests_t = cert.demand[t] > 0.
   - 0 < sum(B) < 2 * Z.
   - All 295 exact cross-multiplied gain floors matching totals.json and >= 157896849215373263174344 > 10^23.
   - All audit/spread.py finite-endpoint inequalities and record-dominance inequalities.
4. Optional `--upstream-dir <path>` to also execute all three unmodified upstream
   zero-float checkers (matching/bilateral.py, C11 audit/bilateral.py, audit/spread.py).
5. Optional `--lean` to also run the Lean 4.37.1 kernel check (`lake build`) and anti-cheat scan.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import pathlib
import re
import subprocess
import sys
from fractions import Fraction as Fr
from itertools import combinations, product
from math import prod
from typing import Any

sys.set_int_max_str_digits(0)

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_DIR = REPO_ROOT / "certificate"

EXPECTED_SHA256 = {
    "plan.json": "ce7c8cb993ff489150ad37c9c99f43e1c197c6f1a5383c99c3b99eef7acff8eb",
    "totals.json": "451e8b8ec5292cbe1fdc2bcb5ac9e9d05ff9dc0c3d447b2cd5c7f8656c9cd990",
    "listing.json": "a1c7c8811ae8e5250f03cd8f4a52374344ac58ba60fa03113e480248022bdd93",
}
EXPECTED_Z_DIGEST = "265cdeaf0ff724f77d6d6956d50d46e50f48fa8bbc5547d7e7548be704cd1f41"
EXPECTED_NUMERATOR = 3258852126674133110000000000000
EXPECTED_MIN_GAIN = 157896849215373263174344

D = 10**30
G = 10**45
G6 = G**6
GAIN_SCALE = 10**35
P_DIM = 7**5
AXES = [(s, sum(1 << i for i in range(P_DIM) if i // s % 7 == 0)) for s in (1, 7, 49, 343, 2401)]

CANONICAL_LABELS = ["A", "B", "D", "F", "H", "N", "V", "W", "X", "Y", "Z"]
CANONICAL_EDGES = [
    ("A", "D"), ("A", "F"), ("A", "H"), ("A", "N"), ("A", "W"), ("A", "X"), ("A", "Z"),
    ("B", "H"), ("B", "V"), ("D", "F"), ("D", "N"), ("D", "V"), ("D", "W"), ("D", "Y"),
    ("D", "Z"), ("F", "H"), ("H", "N"), ("H", "W"), ("H", "Y"), ("H", "Z"), ("N", "V"),
    ("V", "W"), ("V", "X"),
]


def _check(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(f"VERIFICATION FAILED: {msg}")


def _near(m: int) -> int:
    for s, lo in AXES:
        hi = lo << (6 * s)
        m |= (
            ((m & ~hi) << s)
            | ((m & hi) >> (6 * s))
            | ((m & ~lo) >> s)
            | ((m & lo) << (6 * s))
        )
    return m


def _physical(points: list[int]) -> tuple[int, int]:
    _check(isinstance(points, list) and len(points) > 0, "empty leaf code")
    m = 0
    for x in points:
        _check(isinstance(x, int) and 0 <= x < P_DIM, f"point out of range: {x}")
        m |= 1 << x
    _check(m.bit_count() == len(points), "duplicate point in 5D leaf")
    for p in points:
        _check((m & _near(1 << p)) == (1 << p), f"5D cube conflict in leaf at vertex {p}")
    return m, _near(m)


def verify_refinement_dag(plan: dict[str, Any]) -> dict[str, int]:
    """Independently verify all 18 5D leaves, 176 DAG nodes, 806 internal tests, and 207 root edges."""
    ref = plan["refinement"]
    all_codes: dict[str, list[int]] = dict(plan["atoms"])
    _check(sorted(all_codes.keys()) == CANONICAL_LABELS, "canonical atom labels mismatch")
    for k, pts in ref["additional"].items():
        _check(k not in all_codes and isinstance(k, str), f"duplicate/invalid leaf name {k}")
        all_codes[k] = pts

    geom = {k: _physical(pts) for k, pts in all_codes.items()}
    nodes = ref["nodes"]
    widths: list[int] = []
    sep_cache: dict[tuple[int, int], bool] = {}

    def separated(i: int, j: int) -> bool:
        if min(i, j) < 0 or i == j:
            return False
        if i > j:
            i, j = j, i
        key = (i, j)
        if key in sep_cache:
            return sep_cache[key]
        if widths[i] != widths[j]:
            res = False
        else:
            ri, rj = nodes[i], nodes[j]
            if widths[i] == 1:
                res = (geom[ri][0] & geom[rj][1]) == 0
            else:
                res = all(
                    separated(a, c) or separated(b, d)
                    for (a, b), (c, d) in product(ri, rj)
                )
        sep_cache[key] = res
        return res

    def ref_len(addr: int) -> int:
        _check(isinstance(addr, int) and -9 <= addr < len(widths), f"invalid DAG reference {addr}")
        return widths[addr] if addr >= 0 else -addr

    internal_tests = 0
    for idx, node in enumerate(nodes):
        if isinstance(node, str):
            _check(node in geom, f"unknown leaf {node}")
            widths.append(1)
        else:
            _check(isinstance(node, list) and len(node) > 0, f"empty product node {idx}")
            shapes = {(ref_len(a), ref_len(b)) for a, b in node}
            _check(len(shapes) == 1, f"non-uniform split at node {idx}: {shapes}")
            w = sum(next(iter(shapes)))
            _check(1 <= w <= 9, f"invalid width {w} at node {idx}")
            for (a, b), (c, d) in combinations(node, 2):
                _check(separated(a, c) or separated(b, d), f"joint product conflict at node {idx}")
                internal_tests += 1
            widths.append(w)

    roots = ref["roots"]
    _check(len(roots) == 9, f"expected 9 root maps, got {len(roots)}")
    root_edge_tests = 0
    for k, rmap in enumerate(roots, 1):
        _check(sorted(rmap.keys()) == CANONICAL_LABELS, f"root {k} label mismatch")
        for lbl, nid in rmap.items():
            _check(isinstance(nid, int) and 0 <= nid < len(nodes) and widths[nid] == k,
                   f"root {k} label {lbl} invalid node/width")
        for u, v in CANONICAL_EDGES:
            _check(separated(rmap[u], rmap[v]), f"root edge ({u}, {v}) failed at width {k}")
            root_edge_tests += 1

    return {
        "leaves": len(all_codes),
        "nodes": len(nodes),
        "internal_tests": internal_tests,
        "root_edges_undirected": root_edge_tests,
    }


def verify_bilateral_listing(
    plan: dict[str, Any],
    totals: dict[str, Any],
    listing: list[list[Any]],
) -> dict[str, Any]:
    """Independently verify all 295 signatures, 36 balance equalities, 295 gain floors, and endpoints."""
    a0 = plan["numerator"]
    _check(isinstance(a0, int) and a0 == totals["threshold"], "numerator/threshold mismatch")
    _check(3 * D < a0 < 4 * D, "numerator out of (3, 4) range")
    x = plan["x"]
    u = plan["u"]
    _check(len(x) == 36 and all(isinstance(v, int) and 0 < v < 2 * D for v in x), "invalid x vector")
    _check(len(u) == 36 and all(isinstance(v, int) and 0 < v < 2 * D for v in u), "invalid u vector")

    basis = [int(h, 16) for h in totals["basis"]]
    _check(len(basis) == 37, "basis must have 37 entries")
    cert_total = int(totals["total"], 16)
    cert_demand = [int(h, 16) for h in totals["demand"]]
    cert_gains = totals["gains"]
    _check(len(cert_demand) == 36, "demand must have 36 entries")
    _check(len(listing) == len(cert_gains) and 0 < len(listing) <= 10**4, "listing length mismatch")

    seen_sigs: set[tuple[int, ...]] = set()
    Z = 0
    B = [0] * 36
    requests = [0] * 36
    C_list: list[int] = []

    for row_idx, row in enumerate(listing):
        sig, val_v, needs = row
        _check(isinstance(sig, list) and len(sig) <= 2, f"invalid sig at row {row_idx}")
        _check(all(isinstance(t, int) and 0 <= t < 36 for t in sig), f"invalid sig index at row {row_idx}")
        sig_t = tuple(sig)
        _check(sig_t not in seen_sigs, f"duplicate signature {sig_t}")
        seen_sigs.add(sig_t)
        _check(isinstance(val_v, int) and val_v > 0, f"nonpositive V at row {row_idx}")
        _check(isinstance(needs, list) and len(needs) == 36 and all(isinstance(n, int) and n >= 0 for n in needs),
               f"invalid needs vector at row {row_idx}")

        lin = basis[0] + sum(basis[1 + t] for t in sig)
        C_s = lin * (D ** (2 - len(sig))) * prod(u[t] for t in sig)
        _check(C_s > 0, f"nonpositive multiplier C_s at row {row_idx}")
        C_list.append(C_s)
        cv = C_s * val_v
        Z += cv
        for t in sig:
            B[t] += cv
        for t in range(36):
            requests[t] += C_s * needs[t]

    _check(() in seen_sigs, "empty signature missing")
    _check(Z == cert_total, "Z total mismatch")
    _check(all(b > 0 for b in B), "nonpositive demand entry")
    _check(B == cert_demand, "supply B != certified demand")
    _check(B == requests, "supply B != requests (36-type balance violated)")
    _check(0 < sum(B) < 2 * Z, "total supply out of (0, 2Z)")

    perwidth = [B[2 * k] + B[2 * k + 1] for k in range(18)]
    gains_recomputed: list[int] = []
    min_gain = None
    min_sig: list[int] = []
    for row_idx, (row, C_s) in enumerate(zip(listing, C_list)):
        sig = row[0]
        num = Z
        den = G6 * C_s
        for t in sig:
            num *= D * B[t]
            den *= perwidth[t // 2] * x[t]
        _check(den > 0 and num > den, f"non-positive relative gain at row {row_idx}")
        g = ((num - den) * GAIN_SCALE) // den
        _check(g == cert_gains[row_idx], f"gain mismatch at row {row_idx}")
        _check(g > 10**23, f"gain floor <= 10^23 at row {row_idx}: {g}")
        gains_recomputed.append(g)
        if min_gain is None or g < min_gain:
            min_gain = g
            min_sig = sig

    # Exact rational finite-endpoint inequalities from audit/spread.py
    lg10 = 3
    lgt = Fr(7, 5)
    L0 = R0 = 10**40
    h0 = 10**24
    N0 = 10**500 * Z
    copy_count = 2100 if plan.get("closed") else 1650
    logcost = Fr(lg10, L0) + copy_count * (Fr(2, L0) + Fr(147456, R0)) * lgt + Fr(147456, R0) * (1 + 41 * lg10)
    _check(logcost < Fr(1, 10**31), "logcost >= 10^-31")
    pstar = 5854767
    fee = Fr(2 * pstar * L0 * (2 * N0.bit_length() + 200 * h0), N0)
    _check(fee < 1 and pstar < 10**30, "fee >= 1")
    lower = (h0 - 1) * (Fr(1, 10**13) - logcost) - 4 * lg10 - 4 * copy_count * lgt - 1
    _check(lower > 10**10, "lower <= 10^10")
    nlimit = copy_count * (3 + 2 * h0)
    _check(nlimit < 10**28 and 10**40 * lower > nlimit * lgt, "nlimit endpoint inequality failed")

    # Direct record-dominance inequalities
    _check(a0 > 3258852125660849900000000000000, "does not beat merged [RP2026-9a]")
    _check(a0 > 3258852125776865630000000000000, "does not beat open PR #1339")
    _check(a0**5 > 367 * D**5, "does not beat Polak-Schrijver 5D")
    _check(a0**10 > 134753 * D**10, "does not beat 10D bound")
    for pre in [
        3258851396575 * 10**18,
        3258851323302 * 10**18,
        3258851873685 * 10**18,
        3258852020451 * 10**18,
        3258852000221 * 10**18,
        3258852007389 * 10**18,
        3258850451860000000000000000000,
    ]:
        _check(a0**100 > pre**100 + D**100, f"does not beat milestone {pre}")

    z_digest = hashlib.sha256(hex(Z).encode()).hexdigest()
    return {
        "numerator": a0,
        "signatures": len(listing),
        "total_bits": Z.bit_length(),
        "z_sha256": z_digest,
        "min_gain": min_gain,
        "min_sig": [(t // 2 + 1, t % 2) for t in min_sig],
    }


def verify_all(
    cert_dir: pathlib.Path = CERT_DIR,
    check_pinned_hashes: bool = True,
) -> dict[str, Any]:
    plan_bytes = (cert_dir / "plan.json").read_bytes()
    tot_bytes = (cert_dir / "totals.json").read_bytes()
    list_gz = cert_dir / "listing.json.gz"
    list_raw = gzip.decompress(list_gz.read_bytes()) if list_gz.exists() else (cert_dir / "listing.json").read_bytes()

    hashes = {
        "plan.json": hashlib.sha256(plan_bytes).hexdigest(),
        "totals.json": hashlib.sha256(tot_bytes).hexdigest(),
        "listing.json": hashlib.sha256(list_raw).hexdigest(),
    }
    if check_pinned_hashes:
        for k, exp in EXPECTED_SHA256.items():
            _check(hashes[k] == exp, f"SHA-256 mismatch for {k}: got {hashes[k]}, expected {exp}")

    plan = json.loads(plan_bytes)
    totals = json.loads(tot_bytes)
    listing = json.loads(list_raw)

    dag_res = verify_refinement_dag(plan)
    bil_res = verify_bilateral_listing(plan, totals, listing)
    if check_pinned_hashes:
        _check(bil_res["numerator"] == EXPECTED_NUMERATOR, "unexpected numerator")
        _check(bil_res["z_sha256"] == EXPECTED_Z_DIGEST, "unexpected Z SHA-256")
        _check(bil_res["min_gain"] == EXPECTED_MIN_GAIN, "unexpected min gain floor")

    return {"hashes": hashes, "dag": dag_res, "bilateral": bil_res}


def run_upstream_checkers(upstream_dir: pathlib.Path, cert_dir: pathlib.Path) -> None:
    """Run all three unmodified upstream zero-float checkers against plan.json & totals.json."""
    import os
    import tempfile

    plan_p = (cert_dir / "plan.json").resolve()
    tot_p = (cert_dir / "totals.json").resolve()
    ext = ".exe" if os.name == "nt" else ""
    allpairs_bin = upstream_dir / f"allpairs{ext}"
    bilateral_bin = upstream_dir / f"bilateral{ext}"
    if not allpairs_bin.exists():
        allpairs_bin = upstream_dir / "audit" / f"allpairs{ext}"
    if not bilateral_bin.exists():
        bilateral_bin = upstream_dir / "audit" / f"bilateral{ext}"
    _check(allpairs_bin.exists() and bilateral_bin.exists(),
           f"C11 audit binaries not found in {upstream_dir} (compile audit/allpairs.c & audit/bilateral.c first)")

    with tempfile.TemporaryDirectory() as td:
        tmp_tot = pathlib.Path(td) / "recomputed_totals.json"
        cmds = [
            [sys.executable, "matching/bilateral.py", "--plan", str(plan_p), "--save", str(tmp_tot)],
            [sys.executable, "audit/bilateral.py", str(allpairs_bin), str(bilateral_bin), str(plan_p), str(tot_p)],
            [sys.executable, "audit/spread.py", "--plan", str(plan_p), "--claim", str(tot_p)],
        ]
        for cmd in cmds:
            print("Running upstream:", " ".join(cmd), flush=True)
            r = subprocess.run(cmd, cwd=str(upstream_dir), capture_output=True, text=True)
            if r.returncode != 0:
                print(r.stdout)
                print(r.stderr, file=sys.stderr)
                raise RuntimeError(f"Upstream checker failed: {' '.join(cmd)}")
            tail = [ln for ln in r.stdout.splitlines() if ln.strip()][-2:]
            for ln in tail:
                print("  ", ln)
        recomputed = json.loads(tmp_tot.read_bytes())
        expected = json.loads(tot_p.read_bytes())
        _check(recomputed == expected, "matching/bilateral.py recomputed totals != certificate/totals.json")
        print("Upstream 3/3 unmodified zero-float checkers: EXACT MATCH PASS!")


def run_lean_audit() -> None:
    import os
    import shutil

    lean_dir = REPO_ROOT / "lean"
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|extern)\b")
    for f in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in f.parts:
            continue
        code = re.sub(r"/-[\s\S]*?-/", "", f.read_text(encoding="utf-8"))
        code = re.sub(r"--.*", "", code)
        for lineno, line in enumerate(code.splitlines(), 1):
            if f.name == "AxiomAudit.lean" and "#print axioms" in line:
                continue
            m = forbidden.search(line)
            _check(m is None, f"Forbidden Lean token `{m.group(0) if m else ''}` in {f.name}:{lineno}")
    lake = shutil.which("lake")
    if lake is None:
        cand = pathlib.Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
        _check(cand.exists(), "lake executable not found on PATH or in ~/.elan/bin")
        lake = str(cand)
    r = subprocess.run([lake, "build"], cwd=str(lean_dir), capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout)
        print(r.stderr, file=sys.stderr)
        raise RuntimeError("Lean 4.37.1 `lake build` failed")
    print("Lean 4.37.1 anti-cheat scan + `lake build` + `#guard_msgs` AxiomAudit: PASS!")


def _fmt_exact_decimal(num: int, den: int) -> str:
    whole, rem = divmod(num, den)
    frac = f"{rem:030d}".rstrip("0")
    return f"{whole}.{frac}" if frac else str(whole)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cert-dir", type=pathlib.Path, default=CERT_DIR)
    ap.add_argument("--upstream-dir", type=pathlib.Path, default=None)
    ap.add_argument("--lean", action="store_true")
    args = ap.parse_args()

    res = verify_all(args.cert_dir, check_pinned_hashes=True)
    print(json.dumps(res, indent=2))
    dec_str = _fmt_exact_decimal(res["bilateral"]["numerator"], D)
    print(
        f"PASS Constant 9a [Kamieth2026-9a]: Theta(C_7) > {dec_str} "
        f"| 176 DAG nodes, {res['dag']['internal_tests']} internal tests, "
        f"{res['dag']['root_edges_undirected']} root edges "
        f"| {res['bilateral']['signatures']} signatures, 36 equalities, "
        f"gain floor {res['bilateral']['min_gain']} > 10^23"
    )
    if args.upstream_dir is not None:
        run_upstream_checkers(args.upstream_dir, args.cert_dir)
    if args.lean:
        run_lean_audit()


if __name__ == "__main__":
    main()
