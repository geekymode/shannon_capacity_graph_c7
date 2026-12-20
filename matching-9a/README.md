# A higher threshold for the seven-cycle matching construction

The certified target is **Θ(C₇) > 3.2588521256608499**, subject to the matching theorem and the correctness of its checkers. This improves the threshold 3.258852124626 in Nazeeh Abdul-Hadi’s [Matching first and second marks in codes for the seven-cycle](https://github.com/nazeeh111/open-mathematics/blob/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching/main.pdf) by exactly **10348499 / 10¹⁶**.

## What changed

The [upstream plan](https://github.com/nazeeh111/open-mathematics/blob/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching/offers-plan.json) supplies a library of small codes. A product concatenates words from two codes. A union allows several such products, provided any two branches can be distinguished. Reusing these operations gives an acyclic graph of code constructions. Each root selects the code for a particular width and label.

The [previous certificate](https://github.com/geekymode/shannon_capacity_graph_c7/tree/957e6e78e8119ac7009feae91809dad9ec818117/matching-9a) kept that graph fixed. The new threshold improves it by **1.0312050 × 10⁻⁹**. The [update file](update.json) contains every change needed to reproduce the result.

| Field | Change |
|---|---|
| `leaf` | Introduce a 19-word code named `local167`. Relative to `a2`, remove the encoded words 4092 and 15643 and add 6494 and 15685. |
| `append` | Append 40 nodes to the original 162, retaining all existing indices. |
| `roots` | Redirect 18 entries. Widths 3–5 change X, width 6 changes D, X and Z, and widths 7–9 change D, N, X and Z. |
| `x`, `u` | Retune both 36-component vectors. The matching policies stay fixed. |
| `numerator` | Set the rate to 3258852125660849900000000000000 divided by 10³⁰. |

### How the candidate was found

We perturbed the two role weights for each root to estimate their effect on the score. We used those estimates to rank sets of mutually separated products, then searched inside their component codes. At each split we tracked which other branches still needed to be distinguished. This allowed a specialized leaf to replace an existing one in selected branches without changing all uses of the original. Although the new leaf has the same size as `a2`, the distribution of its words across roles changes.

The numerical search used the upstream `Mixed.solve` routine to adjust the vectors at the new rate. Only the exact replay determines acceptance. The checker tested 987 internal comparisons and 207 root edges in the 202-node refinement.

Changing the rate changes the weights. The verifier solves the balance equations again, so the multipliers and totals in [proof.json](proof.json) are specific to the new rate. The published proof of the matching theorem, including its finite realization, supplies the implication from the checked conditions to the strict capacity bound. We have not independently refereed that theorem or proved optimality of this rate.

## Replay

From the repository root on a Unix-like system with Python 3.11 or later, a C11 compiler named `cc`, tar, cmp and curl, run

```sh
./matching-9a/replay.sh
```

For offline use, pass a local copy of the [pinned source archive](https://raw.githubusercontent.com/nazeeh111/open-mathematics/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching/arxiv.tar.gz) as the first argument. Both modes check the archive SHA-256 before extracting and executing upstream code in a temporary directory.

```text
05b062d5e18e42edb935ec9584769090a91cccd6fb9b028b7de43f378af1024e
```

The [recorded run](replay.log) completed all three stages.

1. `matching/bilateral.py` checks the construction and regenerates the certificate. The script compares it byte for byte with the committed file.
2. `audit/bilateral.py` uses two compiled C programs for separation tests and recomputes the balances and gains.
3. `audit/spread.py` expands 5,851,822 choices and checks the 36 balance equalities, finite endpoints and 21 comparisons.

Across the 295 signatures the minimum scaled gain occurs at the empty signature. Its integer floor at scale 10³⁵ is **107197470559239419888897**, strictly above the required **100000000000000000000000**. All three computations report the same digest for the total.

## Credit and scope

The underlying construction, original plan, mathematical argument, base data and verification software come from [Abdul-Hadi’s repository](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching). See the [upstream notices and prior contributions](https://github.com/nazeeh111/open-mathematics/blob/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching/NOTICE.md). The archive is fetched separately.

Rethna Pulikkoonattu directed the work. OpenAI Codex searched for the structural changes and higher threshold, ran the checks and prepared the replay package. These are local runs of upstream programs. Independent third-party review remains open.
