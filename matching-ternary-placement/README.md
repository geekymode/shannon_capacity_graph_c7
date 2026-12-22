# Reassigning private trees in the seven-cycle schedule

The [ternary packing construction](../matching-ternary/) is joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

**Provisional lower bound** $\Theta(C_7)>3.258852543473617$. This result uses the scheduling and matching assumptions of [Jason Champagne’s trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). It is a computer-assisted result pending independent review.

| Reference | Threshold | Increase over that threshold |
|---|---:|---:|
| [Champagne v14](https://github.com/teorth/optimizationproblems/pull/1380) | 3.25885254044938 | 0.000000003024237 |
| [Pulikkoonattu–Shivaram numerical refit](https://github.com/teorth/optimizationproblems/pull/1382) | 3.258852540557 | 0.000000002916617 |
| [Ten-part ternary certificate](https://github.com/geekymode/shannon_capacity_graph_c7/tree/27e64e528659833b886fddcc78f4ed2e969398ec/matching-ternary) | 3.25885254174 | 0.000000001733617 |
| [Nine-part ternary certificate](https://github.com/geekymode/shannon_capacity_graph_c7/tree/de3f8ab3703f6181b98d2992eb6a81011ca0f367/matching-ternary) | 3.25885254315 | 0.000000000323617 |
| [Fixed-weight rate increase](../matching-ternary-rate/) | 3.2588525431500921 | 0.0000000003235249 |

## Before and after the tree assignments

![Private tree assignments before and after the refit. Seven lists change across two ordinary policies and seven paired requests.](placements.svg)

Read each row from the center. The four numbers give the factor IDs in product order. The colored entries identify the new and previous private tree assignments. Policy numbers and paired request numbers index separate arrays, both starting at zero. For example, policy 40 now uses trees 27 and 24 in its first two positions. Paired requests 13 and 27 share one list and both switch from tree 24 to tree 29.

To regenerate the graph, save the original trial 60 `base.json` as `before.json` before running `refit.py` in a disposable copy. From this directory, run the following with Graphviz, using the saved and revised file paths.

```sh
python3 placement_graph.py before.json base.json | neato -n2 -Tsvg -o placements.svg
```

The seven changes reuse the same product words, distinguished positions and parent pools. The two shared lists, tree definitions, 41 ternary packings, 59 variant word lists, separator edits and switching masses stay fixed. Both inputs must agree on ordinary requests. The [installer](refit.py) changes policies 40 and 42 in both files, the seven paired queries in the base, and the seven corresponding custom list keys.

The search started from the nine-part certificate at revision `de3f8ab`. The later rate increase at `8cfd3bd` kept its tree assignments and all weights. We ranked alternative private factors by the change in the weighted sum at the previous balances. We then recomputed the balances for the selected assignments, used a quadratic approximation to the score, and made three updates subject to the probability budgets. The refit changes 16 policies’ probabilities, 57 variant masses and all 72 entries of each vector $x$ and $u$. The floating-point search suggested a threshold near 3.25885254347086 before the probability updates. The integer calculations check the final rate of 3.258852543473617. No optimality claim is made.

## Reproduce

Run `sh replay.sh` here with elan, Lean 4.36.0, Python 3.11+, NumPy, SciPy, a C11 compiler, Git, curl, tar, shasum and network access. Keep assertions enabled. The replay uses the adjacent [ternary certificate](../matching-ternary/) for the packings, scope checks and Lean source. The script uses gmpy2 if installed and falls back to the slower Python solver.

The replay downloads pinned sources, checks the ternary packings and installs them in Champagne’s data. It verifies the original base and schedule hashes before applying the assignments and weights. It verifies both revised hashes and updates only the expected base hash in the three upstream readers. The replay then runs the geometry check, the three arithmetic programs and Lean.

The default pairwise comparisons can take substantially longer than the [local run](replay.log). To reproduce the batched comparisons used locally, run `FAST_PAIRS=1 sh replay.sh`. The [bitset checker](bitsets.py) tracks which rows lack a separating coordinate. For a product, a row must lack separation in both children. For alternative expansions, each row must separate from every alternative. The geometry program, integer solver, block expansion and Lean checks are unchanged. The local run used the exact Python solver.

The numerator is 3258852543473617000000000000000 over 10³⁰. All three arithmetic calculations give the same SHA-256 of the hexadecimal total, `0c7840cd79d92255ac697f4cd6df074a0877d220802289d02e57dac98b3ca682`. The minimum of 1,045 gain floors is 155464982800755153982348 at ((110,1),(110,1)), above the required 10²³. The expansion checks 72 balances, finite endpoints and 21 direct inequalities.

The [Lean generator](../matching-ternary/Lean/) checks all 41 packings, the supplied arithmetic table, the balances and the strict margins. The replay also proves `Seven.Ternary.improvedPlacement` by comparing the two exact numerators over the same denominator. Coverage and balance use `native_decide`. The geometry and table generation rely on the Python and C programs.

## Scope and attribution

The construction relies on Abdul-Hadi’s matching framework and Champagne’s nested substitutions, omissions, shared-list weights and schedule timing. The computations share mathematical assumptions. Neither an independent mathematical review nor end-to-end Lean verification is claimed. The earlier refit by Rethna Pulikkoonattu and Pavan Shivaram provided the starting weights. OpenAI Codex assisted with earlier revisions and the private tree assignments, refit, replay and diagram. Google Antigravity/Gemini assisted with the sensitivity-guided nine-part optimization, geometric-programming refit, verification and documentation.
