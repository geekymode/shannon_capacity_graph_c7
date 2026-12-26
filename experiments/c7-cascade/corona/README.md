# Corona · Complete six-exchange leaves and two-sided free-block completions for $C_7$

**Provisional computer-assisted lower bound, 26 December 2026**

\[
\Theta(C_7) > \frac{325885880345140}{10^{14}} = 3.25885880345140.
\]

This improves [ascend_325885880293768](../ascend_325885880293768/README.md) (`3.25885880293768`) by **0.00000000051372** (`+5.1372 × 10⁻¹⁰`), [Zenith](../zenith/README.md) (`3.25885879248105`) by **0.00000001097035** (`+1.097035 × 10⁻⁸`), [Surge](../surge/README.md) (`3.25885856696143`) by **0.00000023648997** (`+2.3648997 × 10⁻⁷`), [Cascade](../cascade/README.md) (`3.25885812132297`) by **0.00000068212843** (`+6.8212843 × 10⁻⁷`), and [Horizon](../../c7-horizon/horizon/README.md) (`3.25885802096476`) by **0.00000078248664** (`+7.8248664 × 10⁻⁷`). Independent third-party mathematical review and full end-to-end Lean formalization remain open.

## Replay and independent clean-room audit

From `experiments/c7-cascade`, run with Python 3.10+ (standard library only, offline):

```sh
python3 -B -I corona/replay.py
python3 -B -I corona/precision.py
python3 -B -I corona/compare_corona.py
python3 -B -I corona/clean_audit_corona.py
```

| Verification path | Result at `3.25885880345140` | Log |
|---|---|---|
| Exact integer enclosure (`verify_corona.py integer`, scale $10^{50}$) | Lower excess $\ge +1.9590182355485631 \times 10^{-7}$; upper excess at `3.25885880345141` $\le -8.1841163132287307 \times 10^{-8}$ | [integer.log](integer.log) |
| 80-digit directed decimal (`verify_corona.py decimal`, `ROUND_FLOOR`, cell-box occupancy) | Weight $\ge 1.0000001959018235548563069383575143826668\ldots$ | [decimal.log](decimal.log) |
| Same-argument precision interval (`precision.py`) | Decimal lies strictly inside $[W_{\mathrm{lo}}, W_{\mathrm{hi}}]$ (`dec - lo = 4.47e-30`, `hi - dec = 2.29e-30`) | [precision.log](precision.log) |
| Structural & regression tests (`verify_corona.py tests`) | 18/18 tests OK (including `fill_neg` bounds, exchange isolation, option reordering, and restricted Zenith equivalence) | [tests.log](tests.log) |
| Ablation controls (`compare_corona.py`) | Without extra exchanges: excess $\le -1.117 \times 10^{-2}$; without `fill_neg`: excess $\le -5.525 \times 10^{-4}$ | [control.log](control.log) |
| **Independent clean-room verifier** (`clean_audit_corona.py`, **zero shared code**, scale $10^{60}$) | 16,807-vertex $C_7^{\boxtimes 5}$ automorphism, 6 exchanges, 15,129 DAG nodes, 483 rounds; agrees with 80-digit decimal to **40 significant digits** (`diff = 5.49e-40`); 8/8 negative tamper controls rejected | [clean_audit.log](clean_audit.log) |

## What changed relative to `ascend_325885880293768` / `zenith`

1. **Two additional valid 1-for-1 local leaf exchanges on `public[0]` (`ex6`).** Prism's four local leaf exchanges (`3660 -> 6110`, `13016 -> 13358`, `11283 -> 13677`, `16388 -> 16046`) upgraded `(0, 0, -1, -1)` words to `(-1, -1, -1, -1)`. Exhaustive search over all 16,807 vertices of $C_7^{\boxtimes 5}$ identifies two additional valid 1-for-1 exchanges on `public[0]` (`I`):
   - `8601 -> 6494`: four-sign vector `(0, 0, 0, -1) -> (1, -1, 1, -1)`
   - `1321 -> 15685`: four-sign vector `(0, 0, 0, -1) -> (1, -1, 1, -1)`

   Both replacement words preserve cardinality, maintain internal independence in `public[0]`, are disjoint from all required guard leaves `{2, 3, 5}`, are disjoint from all 30 public isolated words `iso_pub`, and are disjoint from `EXITS = {700, 11554}` in all four `align` orientations. Because their first sign changes from `0` to `+1` and their rotated sign changes from `0` to `-1`, terms containing them now trigger public free-block completions and contribute odd (`Q`) mass after rotation.

2. **Two-sided free-block completions (`fill_neg`).** In Surge through Zenith/Ascend, when a public row leaves $n \in \{1, \dots, 5\}$ free blocks and the occupied part has first parity sign `-1`, the free blocks were always filled with the initial 365-word reduced reference `seed(n)`. Because two copies of the same original word have the exact same occupied part and first sign, any separated previous-round active slot `fill_neg[n-1]` (or `-1` for `seed(n)`) may be substituted instead while preserving the identical separation proof. Here `fill_neg = [-1, -1, 22, 25, 18, -1, -1, -1, -1, -1, -1]` selects high-`(+1)` active slots for $n \in \{3, 4, 5\}$ (so multiplying `-1` by `+1` retains `-1` mass in `Q` at higher total weight than `seed(n)`).

3. **Five reverse-mode Pontryagin trajectory-selection passes.** Starting from the 483-round `ascend_325885880293768` schedule and candidate pool, five forward-backward Pontryagin passes in Zenith's C++17 kernel (`tape.cpp`) with `ex6` and `fill_neg` retained 686 distinct options across 170 active slots (`{'base': 36, 'small': 11, 'p': 129, '0': 265, 'd': 71, '1': 174}`, terminal widths `[15, 18, 21]`).

## Credits and AI assistance

This construction builds on [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated), [VOID's isolated-group observation](https://github.com/voidsolana/c7-isolated-groups/tree/da335c8264fdc8c6a2490181e4c622296610ffd6) (identifying the globally isolated `align`-invariant pair `{700, 11554}` used from Surge onward), and the two-tree / cascade-to-ascend progression by **Rethna Pulikkoonattu and Pavan Shivaram** with **OpenAI Codex**. **Google DeepMind Antigravity (Gemini)** discovered and verified the two missing `public[0]` exchanges (`8601 -> 6494`, `1321 -> 15685`) and two-sided negative completions (`fill_neg`), ran the Pontryagin polish on top of `ascend_325885880293768`, implemented `corona_graph.py`, `corona_eval.py`, `verify_corona.py`, `compare_corona.py`, and the zero-shared-code clean-room verifier `clean_audit_corona.py`, and replayed all checks across the entire `prism -> corona` chain.
