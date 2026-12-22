# A higher trial rate for the nine-part ternary certificate

**Rethna Pulikkoonattu and Pavan Shivaram**

The provisional result is $\Theta(C_7) > 3.2588525431500921$. It raises the [nine-part ternary certificate](https://github.com/geekymode/shannon_capacity_graph_c7/tree/8cfd3bdc33f891ecf08d586f574b2e7ae5a9e4cb/matching-ternary/) at revision `de3f8ab` (`3.25885254315`) by `0.0000000000000921` (`92100000000000000 / 10³⁰`). The only input change is the numerator in `schedule.json`.

| Trial | Minimum gain floor at scale $10^{35}$ | Bottleneck signature | Test against $10^{23}$ |
|---|---:|---|---|
| `3.25885254315` (`de3f8ab` base) | `1078178207291280154237496` | `((8, 1), (115, 0))` | Pass |
| `3.25885254315005` | `548438451121713419197117` | `((110, 1), (110, 1))` | Pass |
| `3.2588525431500921` | `100798023324815022520269` | `((110, 1), (110, 1))` | Pass |

Linear interpolation across the two exact solves at `+5e-14` and `+9.21e-14` places the `10²³` crossing near `3.258852543150092128...`, so `3.2588525431500921` is tight to four significant digits of the delta for these fixed weights. We make no optimality claim for the schedule.

## What changed

Replace `3258852543150000000000000000000` by `3258852543150092100000000000000` over the same denominator `10³⁰`. Keep `packings.json` (41 lists, 69,351 rows, cuts of length at most 9), `base.json`, all 72 `x` and `u` weights, policies, variants, modes, and separator edits unchanged. Recompute the exact integer weights, 72 balance corrections, total, and all 1,045 gain floors at the new rate. The bottleneck moves from `((8, 1), (115, 0))` to `((110, 1), (110, 1))`.

## Verification and trust boundary

All three arithmetic paths and the finite Lean 4.36.0 checks passed with matching total digest `c32704a8ef5763063d24e2abe96a71b1c72082c3a89c54d5077cb12dade156fc`:

1. `verify.py` (using `gmpy2` for exact `72 × 72` Bareiss solves): `PASS`, `min_gain = 100798023324815022520269`, `total_bits = 56298`, finite endpoint bound `P* = 8117877241865825282954378`, `log weight/S > 10^10`.
2. `audit_modes.py` (independent C11 `allpairs` / `bilateral` scans and BFS class reconstruction): `PASS 3258852543150092100000000000000 1045 gain floors 100798023324815022520269 ((110, 1), (110, 1))`.
3. `expand_modes.py` via `../matching-ternary/Lean/export_tables.py`: `PASS expansion by block, 72 equalities, finite endpoints, 21 direct inequalities` (`1045` signatures, `75240` nonzero demand entries).
4. Finite Lean 4.36.0 certificate (`generate.py` + `lean Certificate.lean` using `../matching-ternary/Lean/` with `improved` updated to `> 3258852543150000000000000000000`):
   - `Seven.Ternary.legalCount`: `[propext, Classical.choice, Quot.sound]`
   - `Seven.Ternary.exact`: `[propext, Classical.choice, Quot.sound, complete._native.native_decide.ax_1_1]`
   - `Seven.Ternary.strictMargins`: `[propext, Quot.sound]` (kernel reduction, no `native_decide`)
   - `Seven.Ternary.balanceAndRatios`: `[propext, Classical.choice, Quot.sound, balanceAndRatios._native.native_decide.ax_1_1]`

This is a numerical tightening of the conditional matching schedule from [Jason Champagne’s v14 trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). As noted in [../matching-ternary/Lean/README.md](../matching-ternary/Lean/README.md), `exact` and `balanceAndRatios` use `native_decide`, Python/C supply the geometry, schedule expansion, and endpoint checks, and the global Shannon capacity implication remains conditional and is not formalized in Lean. The unconditional Lean lower bound in this repository remains `367^(1/5) > 3.257865966783515` in `C7Lean/`.

## Reproduce

Run from this directory with Python 3.11+, NumPy, SciPy, Git, curl, tar, shasum, a C11 compiler, elan (Lean 4.36.0), and network access. Keep assertions enabled.

```sh
sh replay.sh
```

This checks the supplied `schedule-totals.json` by `audit_modes.py`, `expand_modes.py`, and finite Lean 4.36.0 verification. To also regenerate `schedule-totals.json` from scratch using `verify.py` (uses `gmpy2` if installed, else `--slow`) and byte-compare it:

```sh
REBUILD=1 sh replay.sh
```

The expected `schedule.json` SHA-256 is `bd0e9ba54033d4c6d5c136a22dd95cde82337e9e93dedd040d44bc010fda5ca4`. The expected total SHA-256 (hashing the hex string `proof['total']`) is `c32704a8ef5763063d24e2abe96a71b1c72082c3a89c54d5077cb12dade156fc`.

Use a full Git clone for this historical replay. If the adjacent packing has changed, the script reads its original nine-part inputs from commit `8cfd3bd`.
