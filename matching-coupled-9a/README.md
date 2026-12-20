# Two changed matching queries for the seven-cycle

Provisional computer-assisted bound Θ(C₇) > 3.25885212577686563, subject to the matching theorem and the soundness of the upstream verification. Independent review is requested.

The comparison endpoint is Rethna Pulikkoonattu's [geekymode matching plan](https://github.com/geekymode/shannon_capacity_graph_c7/tree/8e9446aa274c273e123cf8eac1af0bf78192bd04/matching-9a) in [PR 1319](https://github.com/teorth/optimizationproblems/pull/1319). The increase is exactly 11601573 / 10^17. Compared with Nazeeh Abdul-Hadi's 3.258852124626 it is 115086563 / 10^17.

## What changed

The 202-node graph, the private components, and the 46 coupling groups are unchanged. Two requests use new joint tables. Indices are zero based. The first two numbers in a query select the distinguished positions.

| Group | Rows | Old query | New query |
|---|---|---|---|
| 35 | 495,496,1664,4272 | 1,0,6,8,13,40 | 1,0,6,8,2,39 |
| 43 | 522,523,1682,4290 | 2,1,49,7,9 | 1,0,7,9,1,39 |

We ranked possible partners using the marginal values of three conditional outcomes at the original solution. Switching the two requests alone reduced the rate after rebalancing. We then reoptimized the ordinary policies by linear programming and solved the 72 nonlinear price and multiplier equations. The resulting plan has 77 policies. Search scores are heuristic. The submitted witness uses integer arithmetic.

## Relation to the Lean supplement

The [Lean project](../C7Lean/) checks separation for the exported components and arithmetic for this plan. The [weighted margin theorem](../C7Lean/Seven/Checked.lean) turns the row inequalities into a logarithmic estimate. Applying it to the actual schedules still requires a formal counting argument. See the [conditional theorem](../C7Lean/Seven/Result.lean) for its exact hypotheses.

## Replay on macOS or Linux

Use Python 3.11+, a C11 compiler named cc, tar, cmp, and curl. From this directory run

    sh replay.sh

Alternatively use an absolute path to the pinned upstream arxiv.tar.gz as the sole argument. The script checks the upstream digest, regenerates proof.json in a temporary directory, compares it byte for byte and runs the pairwise and expansion audits. The original replay script was adapted from geekymode. The checker code is unchanged.

The exact verifier confirms 295 positive signature gains above 10^-12, minimum floor 104119154380185826751050 at scale 10^35. Both audits reproduce digest 304f5c4858389be9fc4d103c780dc0707d41ee40c3dccdb901f13ab97543b4ac. The matching theorem, including its finite realization argument, supplies the implication to the strict lower bound. This is not an independent proof of that theorem.

[Abdul-Hadi's matching paper and code](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching)

AI disclosure — OpenAI Codex assisted with the partner search, policy optimization, verification and exposition. The local replays used the author's checkers. No outside review is asserted.
