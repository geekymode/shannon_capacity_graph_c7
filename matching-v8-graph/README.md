# An improved graph on Champagne’s v8 schedule

The provisional result is Θ(C₇) > 3.25885216409935619. It raises the [v8-rate threshold](../matching-v8-rate/) by 0.00000000041966024 and [Jason Champagne’s v8 threshold](https://github.com/champagnej/c7-matching-9a/tree/d5863e9c473904c60d985f12e27cbae98b8893e9) by 0.00000000041984119. The input changes are the product graph in base.json, the 72 prices and the numerator in schedule.json.

| Certificate | Threshold | Minimum gain floor at scale 10³⁵ | Test against 10²³ |
|---|---:|---:|---|
| Champagne v8 | 3.258852163679515 | 1956561753706502739803118 | Pass |
| [v8-rate](../matching-v8-rate/) | 3.25885216367969595 | 100118191059983749756021 | Pass |
| **This certificate** | **3.25885216409935619** | **100080268006453175694507** | **Pass** |

We make no optimality claim for the graph or the schedule.

## What changed

```mermaid
flowchart LR
  A["Champagne v8 files<br/>pinned commit d5863e9"] --> R["replay.sh"]
  G["graph.json<br/>656 nodes"] --> R
  P["prices.json<br/>numerator and 72 prices"] --> R
  R --> V["1. verify.py --slow"] --> U["2. audit_modes.py"] --> X["3. expand_modes.py"]
```

1. **Graph.** Replace the `refinement` object of base.json by [graph.json](graph.json). The new graph has 656 nodes: 72 five-letter codes and 584 product nodes. All 99 root tables keep the total weight polynomial of the v8 graph. The role-one weight at the top degree is higher at 45 roots, equal at 48 roots and lower at 6 roots. The 6 roots are W and Y at widths 7, 8 and 9, where the measured value of that weight is zero.
2. **Prices and rate.** Replace `numerator` and the 72 prices `x` of schedule.json by [prices.json](prices.json). The numerator changes from 3258852163679515000000000000000 to 3258852164099356190000000000000 over 10³⁰.
3. **Input pin.** Three v8 scripts pin the SHA-256 of base.json. The replay replaces that one digest by the digest of the new base.json, `3ec69d5d8e5999084d3e5eb77fe5206ff5e9bcffa25a44eada9f0e4ef0a2d3b2`. No other script line changes.

All other inputs stay as in Champagne v8: the 72 multipliers `u`, the 24 switching classes with their 54 joint events, the 107 policies with their weights, the 43 couplings, the 123 custom lists, the row exchange and the private trees. The checker patch and the three check programs are unchanged.

## How the graph was found

The search only proposes inputs. The three checks decide.

- **Node pool.** The product graphs of [matching-split-9a](../matching-split-9a/), of a local variant of it, and of Champagne’s v8 base.json.
- **Value map.** For each root, the change of the mean gain floor per unit of role-one weight, measured on the v8 schedule by finite differences.
- **Paired exchange moves.** A product takes a new partner with the same total weight polynomial. The product that blocks it, in the same root or in a neighbour root, changes in the same step.
- **Exact joint assignment.** For each width, an integer program (OR-Tools CP-SAT) selects the partners of all products of all roots together, with all pairwise separation constraints.
- **Refit.** A linear program on finite differences of the 664 gain floors refits the 72 prices. The numerator is rounded down to a multiple of 10¹³.

## Reproduce

Run from this directory with Python 3.11+, NumPy, SciPy, Git, curl, tar, shasum, a C11 compiler and internet access. Keep Python assertions enabled.

```sh
sh replay.sh
```

The script downloads the pinned sources into a temporary directory and applies the original v8 patch. It builds base.json and schedule.json from graph.json and prices.json and checks both changes against fixed values. Then it runs the three v8 checks: the exact integer rebuild of all totals, the pair audit and the block expansion. The run time is approximately 6 minutes on one core. See the [log](replay.log).

Expected result lines:

```text
PASS schedule 3258852164099356190000000000000 minimum 100080268006453175694507 total bits 55578
PASS 3258852164099356190000000000000 664 gain floors 100080268006453175694507 ((11, 0), (1, 0))
PASS expansion by block, 72 equalities, finite endpoints, 21 direct inequalities
```

The expected total SHA-256 is `8ba942bdc9060f33b52e20c8288f7e0e8b21bad59ee85675f352f3bdc47f7999`. It hashes the hexadecimal total, not a file.

## Scope and credits

The proof uses [Champagne’s schedule argument](https://github.com/champagnej/c7-matching-9a/blob/d5863e9c473904c60d985f12e27cbae98b8893e9/SCHEDULE.md), including the row exchange and 36-pool estimates, built on the split construction of Pulikkoonattu and Shivaram, [Kamieth’s refinements](LICENSE-Kamieth) and Abdul-Hadi’s matching theorem. This is a numerical tightening of that construction. The graph and the prices change. The argument does not change. The graph reuses product nodes of Champagne’s v8 base.json (Champagne2026-9a-v8). Independent mathematical review remains pending. The earlier Lean proofs do not cover this schedule. The three checks share upstream code and inputs.

Anthropic Claude assisted with the graph search, the price refit, the exact checks and the documentation.
