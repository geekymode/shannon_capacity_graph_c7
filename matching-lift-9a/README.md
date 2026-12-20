# Paired substitutions and reuse of compatible components

The provisional computer-assisted claim is Θ(C₇) > 3.25885212713563806, an increase of 46150495 / 10^17 over [Felix Kamieth's certificate](https://github.com/brainsandmolecules/shannon-c7-9a/tree/d067644b6138c1f1d15a3d10216b6b74e6eca7af). This uses [Abdul-Hadi's bilateral matching theorem and original checkers](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching). Independent review is requested.

## Reproduce the certificate

From this directory run `sh replay.sh` with Python 3.11+, a C11 compiler, curl, tar and cmp. Alternatively supply the pinned upstream archive as an absolute path with `sh replay.sh /path/to/arxiv.tar.gz`. The script checks the archive digest, extracts it in a temporary directory, regenerates proof.json and compares it byte for byte. It then runs the pairwise and block-expansion audits.

All three checks passed locally. The pairwise and block-expansion routes agree on 416,463 coarse choices, 5,836,427 expanded choices, 36 balances and the total digest `ae9d9a6b3acd47e28b02d062940ee82f91edbcb3c6dadc6270d67c3358e11407`. The minimum gain floor over 295 signatures is 103740312455495972695753 at scale 10^35. It occurs at ((2,0),) and exceeds the required 10^23 at that scale. The expansion audit also checks 21 direct inequalities and finite endpoints. See [replay.log](replay.log).

### Additional checks

Run `python3 -B independent/check.py` from this directory. The wrapper reads the exact rows exported to [Balance.lean](../LiftLean/Seven/Balance.lean), pins the three new input digests, and calls the graph and integer routines in Kamieth’s unmodified verify_certificate.py. The original script’s own command line pins its earlier release, so use the wrapper for this plan. The additional check independently recomputes the graph comparisons and balance arithmetic from supplied data. It does not derive the rows from the plan. Six negative tests change the minimum gain, demand, mass, signature, physical word or root after digest validation. Each mutation was rejected. See [report.txt](independent/report.txt).

For the kernel checks and generator comparison see [LiftLean](../LiftLean/).

## Search history

| Trial | Couplings | Nodes | Threshold |
|---|---:|---:|---:|
| Kamieth | 46 | 176 | 3.25885212667413311 |
| Reoptimized ordinary policies | 46 | 176 | 3.25885212668740035 |
| Separate three groups | 43 | 176 | 3.25885212673707949 |
| Refine products and split a helper | 43 | 195 | 3.25885212673840118 |
| Further conditional substitutions | 43 | 210 | 3.25885212679524131 |
| Split by external contacts | 43 | 217 | 3.25885212679610506 |
| Paired substitutions | 43 | 296 | 3.25885212710359828 |
| Reuse and prune | 43 | 205 | 3.25885212713563726 |
| Expand private tree choices and retune | 43 | 205 | 3.25885212713563806 |

The table records successive trials. Only the final witness is needed for replay. The search used floating-point optimization. The reported result relies on integer certificate checks.

1. Hold the supply locations fixed. Alternate linear optimization of ordinary policies with a nonlinear solution for 36 prices and 36 multipliers. The first improvement used 13 rounds with a shortlist parameter of 32 and relaxation 0.65.
2. In each coupled four-row group with two request classes, score pairs of ordinary requests using the conditional outcome weights. Replace source groups 0, 5 and 12 (zero-based) with separate requests. Reoptimize the policies and rebalance the pools. The previous plan had 77 policies and 14 private trees.
3. Search for compatible product substitutions with the same leading weight and better parity counts. Split the helper local167 into the exceptional set {6494,15685} and its complement. Pair the latter with a variant of N in which 13425 becomes 13677.
4. In a width-two product, condition the replacement of one factor on the word selected in the other. Group words sharing the same replacement into subproducts. Propagate each change through the affected roots and check separation again. In the 210-node intermediate graph the changes from nodes 20 to 197 and 147 to 203 raise the two relevant histogram entries from (42477,38) to (42477,40) and (831,1242) to (832,1244), respectively. Retune numerical parameters on this graph.
5. Partition the sibling of a product factor according to which external components it can meet. Reoptimize the factor under the resulting smaller set of separation requirements. Retain the original 210 nodes and append seven new ones. The X roots of widths 8 and 9 move from 208 and 209 to 215 and 216. The policies stay fixed during this last step, with both numerical vectors retuned.

6. For a pair of new ten-letter words, identify every old word confusable with either one. Keep pairs separated from each other and all required external components. Replace the conflicting old pair when the number of odd-only outcomes increases. Perform mutually compatible substitutions together, regroup the resulting words by their common second-factor lists, and propagate admissible changes to larger roots. For example the W root at width two went from (42477,40) to (42473,44) in its even-only and odd-only counts. The total stayed fixed. This step contributed 30749322 / 10^17.
7. Group components by width and by the polynomial counting choices by number of fixed blocks. Try compatible alternatives with better parity contributions, rechecking all required separations. The last sweep changed roots N, W and X at widths 6 through 9. Remove unreachable nodes and renumber. Counts in this narrative refer to the intermediate orderings. The final graph has 45 physical leaves, 205 nodes, 1292 internal tests and 207 root comparisons.

8. Add 28 private tree options and optimize the policy choices and weights again. The plan lists 42 private trees and 76 policies. Compared with the preceding 205-node certificate, the numerator, x, u, policies, tags and private tree list changed. The refinement graph, left indices and couplings stayed fixed. The threshold rose by 8 × 10⁻¹⁶.

## Scope and credit

No end-to-end Lean proof is claimed. The integer certificate and graph checks do not by themselves derive the matching theorem. The construction is adapted from Felix Kamieth's MIT-licensed work (see LICENSE-Kamieth), building on Rethna Pulikkoonattu's two-query plan and Nazeeh Abdul-Hadi's framework. OpenAI Codex assisted with the search, construction, replay and documentation under Rethna Pulikkoonattu's direction.
