# A 52-round partial-code certificate for the seven-cycle

Provisional claim: **Θ(C₇) > 3.25885710244**. The increase over the 3.25885684 cutoff of [Jason Champagne's PR #1421](https://github.com/teorth/optimizationproblems/pull/1421) is 0.00000026244. The comparison is to the [pinned fifteen-round construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated). No priority, independent mathematical review or Lean verification is claimed.

## Replay

Use Python 3.10 or later with assertions enabled. From this directory run

    python3 replay.py

The script fetches the three pinned inputs, verifies their SHA-256 digests and runs Champagne's two unchanged programs in a temporary directory. For offline replay, provide a directory containing the pinned iter.json, iter_check.py and iter_audit.py.

    python3 replay.py /path/to/c7-matching-9a/iterated

The script executes upstream Python after verifying the hashes. The integer and decimal evaluations both give a terminal weight above 1.000000001472734047. See verification.log. The two programs share mathematical assumptions about separation and placement.

## What changed

The seed, all 294 public nodes, 214 intermediate rows, first table, threshold yz = 5 and all 18 terminal product labels are inherited. The new schedule.json sets the later table sequence and the three terminal trees. These have 15, 18 and 22 groups. After the first round the 18 table blocks have lengths 1 repeated eleven times, 8, 27, and 1 repeated five times. They total 51 additional rounds.

The search tried subtree replacement, leaf orientation, parenthesization, call bits, threshold changes and table repetitions. It propagated sensitivities backwards through the 22 weights per round by centered finite differences. It scored a candidate tree by the resulting local linear objective and reevaluated the terminal weight after table changes. Floating-point optimization only selected a witness. The replay uses integer and directed decimal bounds.

At the reported cutoff, comparison.txt gives lower weights rounded down to 18 decimal places. Each line lists schedule, depth, terminal trees and weight. The repeat schedule uses Champagne's tables with the last two block counts set to 1 and 40. A lower estimate below one does not prove failure of the corresponding construction.

## Why this is a capacity certificate

Use the pinned note's partial words and tree placement. Distinct products separate in a position fixed by both. Reserve disjoint private regions for distinct call nodes. At each node use identical placement for both roles of the preceding list. Calls go to an earlier round, making the code finite. The two verifiers check separation and the weight calculation for this schedule. Independent review should particularly check that this abstract placement realizes the advertised relations after iteration.

For a partial word c let d(c) be its positive number of fixed letters. At t = 325885709172 / 100000000000 the sum of t^(-d(c)) exceeds one. By continuity this holds for some r > t. Let M be the finite common span, and a(n) the independence number of the nth strong power, with a(0) = 1. For n >= M, fill the unfixed positions for each c in increasing order with an independent code of size a(n-d(c)). Different partial words already separate. Thus a(n) >= sum_c a(n-d(c)). With b = min_{0 <= j < M} a(j)/r^j > 0, induction gives a(n) >= b r^n. Taking nth roots proves the strict bound if the partial-code construction is valid.

## Attribution

The partial-code construction, labels, seed, public nodes, original certificate and both verifiers are Jason Champagne's work with the contributions cited in his note. The present change is a computational refinement of those trees and their schedule, generated with OpenAI Codex. Preserve the earlier contributions including [Pulikkoonattu and Shivaram's joint optimization](https://github.com/geekymode/shannon_capacity_graph_c7/tree/3d28e9f8cf86f83ddf8ed526bd2835dfa4b23f39/experiments/dual-joint).
