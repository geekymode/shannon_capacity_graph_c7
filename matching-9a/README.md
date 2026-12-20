# A higher threshold for the seven-cycle matching construction

The certified target is **Θ(C₇) > 3.2588521246296449**, subject to the matching theorem and the correctness of its checkers. This improves the threshold 3.258852124626 in Nazeeh Abdul-Hadi’s [Matching first and second marks in codes for the seven-cycle](https://github.com/nazeeh111/open-mathematics/blob/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching/main.pdf) by exactly **36449 / 10¹⁶**.

## What changed

The [upstream plan](https://github.com/nazeeh111/open-mathematics/blob/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching/offers-plan.json) fixes the policies, trees, and slot assignments. Our [previous result](https://github.com/geekymode/shannon_capacity_graph_c7/tree/d35a524ebdc8f162dc8c14f48345c1e227a1e26d/matching-9a) changed the trial rate alone. Retuning the vectors `x` and `u` raises that threshold by another 1.692 × 10⁻¹³.

The search used the upstream `Mixed.solve` routine to alternate between solving the balance equations and adjusting the trial rate. We rounded the two 36-component vectors to 15 decimal places and encoded them on the original 10³⁰ grid. After checking 3.258852124629644 we increased the rate by 9 × 10⁻¹⁶ with both vectors fixed. The numerical search only proposes parameters. The replay applies exactly three fields from [update.json](update.json) to the original plan, namely `numerator`, `x` and `u`.

| Input | Integer numerator |
|---|---:|
| Original | 3258852124626000000000000000000 |
| Revised | 3258852124629644900000000000000 |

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

Across the 295 signatures the minimum scaled gain occurs at the empty signature. Its integer floor at scale 10³⁵ is **100811628926388463935444**, strictly above the required **100000000000000000000000**. All three computations report the same digest for the total.

## Credit and scope

The construction, plan, mathematical argument, input data and verification software come from [Abdul-Hadi’s repository](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching). See the [upstream notices and prior contributions](https://github.com/nazeeh111/open-mathematics/blob/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching/NOTICE.md). The archive is fetched separately.

Rethna Pulikkoonattu directed the work. OpenAI Codex searched for the higher threshold, ran the checks and prepared the replay package. These are local runs of upstream programs. Independent third-party review remains open.
