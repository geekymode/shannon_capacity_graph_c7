# A public prefix and row-dependent leaves for the seven-cycle

**Provisional computer-assisted lower bound, 25 December 2026**

\[
\Theta(C_7)>325885802096476/10^{14}=3.25885802096476.
\]

The gain over the [previous 85-round witness](../spine/README.md) is **0.00000008428401**. The [integer and decimal checks](verification.log) passed. They share the new combinatorial verification code. Independent mathematical review and a formal proof of the extension remain open. No claim of priority or optimality is made.

## Verification

From the root of the workspace or the extracted archive, run these commands with Python 3.10 or later. They need only the standard library and local files.

    python3 -B -I horizon/check.py
    python3 -B -I horizon/decimal_audit.py
    python3 -B -I horizon/test_horizon.py -v
    python3 -B -I horizon/compare.py

The [schedule](schedule.json) and [rate](rate.txt) are the new numerical inputs. The verifier checks the pinned [base certificate](../../c7-pair-trades/strongest.json), its geometry, the alternate leaf alignment, tree widths, all call indices and separation requirements. The new [geometry code](geometry.py) is shared. The two evaluations use separate weight recurrences and distinct parity calculations.

| Argument | Bound on terminal weight minus one |
|---|---:|
| 3.25885793668075 | greater than 0.00002158 |
| 3.258858 | greater than 0.000005368 |
| 3.25885802096476 | greater than 2.1029 × 10⁻¹² |
| 3.25885802096477 | less than −4.5789 × 10⁻¹³ |

The last two rows bracket the weight root of this schedule alone. The general Lovász upper bound stays at 3.31766720739409540, rounded up. In the [control experiment](comparison.log), keeping the trees, prefix construction and number of rounds fixed while disabling the two leaf replacements gives a deficit greater than 0.000006447 at 3.258858.

## Construction

A partial word fixes some coordinates in the seven-cycle and leaves others free. Two partial words separate if some coordinate specified in both has cyclic distance two or three. Each word fixing d letters has weight \(t^{-d}\). Concatenating independent choices multiplies weights, and a union of mutually separated lists adds weights. All lists below are internally separated. Use fresh private coordinates for separate factors and wildcard padding where needed.

The [multi-list rules](../multilist/README.md) and [public-spine construction](../spine/README.md) describe the baseline. At public width k, P and Q form a separated union. Every Q word also separates from the original even product on k blocks of five letters. Parity is even for a seed N word and odd for a seed A or D word. The round-zero pair is the even and odd product. Each call uses one pair from the preceding round. As before, the isometry in check.py maps the original N,A,D to public nodes 5,0,2 on each public block of a projected tree. Apply it to both lists of every call aligned there. This gives the required separation from the unmodified alternate even product.

There are 79 options in each of 85 rounds. The two direct types use 11 original row tables and three short tables. Keys 0 and 1 use 62 public spines over the first column of the 18 triples. Key 1 exchanges the last two private columns. The remaining three options use key p at widths one, two and three. For p, the first tree is a five-entry join with a public left spine of width k and a private right tree. Only the left child contributes public letters. This allows the other terms of the first column to continue into a large private code. The terminal step uses the original triples on three private trees of widths 15, 18 and 22.

### Which separations must survive

The first column can use a different realization of the same label in different rows. For example, the row TVK needs its first label to separate from H, I and G. The row THJ also needs separation from V. On a leaf in orientation a, public node 3 can serve the first use of T. It has the same size as node 5 and provides two extra words separated from the original N. Using it in both rows would lose a required edge.

The verifier builds a graph with one vertex per triple. A pair needs a first-column edge exactly when the other two columns supply no guaranteed separation. At a join, expand each vertex into its list of product terms. Compare every two distinct terms of each vertex and every pair across a required edge. Assign each comparison to one factor with a valid separation. When both work, the implementation prefers the left factor except when it involves N. The resulting edges become obligations on the child graphs. Equal roles with the same neighbor roles and reference status may share a realization. The verifier carries every assigned edge through that merge and rejects loops.

For a call the only extra edges allowed are between the two lists of the same slot and between its Q and the ordinary N. Whenever the latter edge is used, freeze that occurrence of N and all its descendants. Its expansion uses the ordinary parity product, with the plain right child's N,A,D written as T,I,G. These roles agree on a plain tree. The fixed descendants cannot make fresh calls or accept leaf changes. For a prefix join, all right edges are discharged by the unchanged private tree's full relation.

At a free leaf, the verifier may replace node 5 by node 3 in N,T,L,Z when the occurrence does not need the edge to public node 6. It also replaces J in orientation a by node 7. The latter has 341 words, the size of the ordinary union of nodes 5 and 0. The verifier checks sizes, internal separation and all required edges on the actual sets, including edges with changes at both ends. Thus the induction on the graph preserves each required separation and the total weight of each occurrence at fixed input list weights.

### Splitting the weights

On the public blocks count words compatible only with even seed products and words compatible only with odd seed products. The two counts multiply by parity convolution. Calls and wildcard factors contribute zero to both tracked counts. This discards potential gains but keeps every tracked term fully specified on the public blocks. Assign the tracked odd-only words to Q, with all their private completions. Keep the rest in P. For a prefix, perform this split separately on each left term before multiplying by its private right factor. This preserves the pair invariant because an odd-only projection excludes the even product. The independent decimal arithmetic uses cell boxes and the sum of signs and their squares to recover the same counts.

The integer check bounds the marked mass \(n t^{-5k}\) directly by integer division at scale \(10^{50}\). To lower-bound P it subtracts the upper endpoint of that mass from the lower endpoint of the total. To upper-bound P it reverses the rounding. All remaining products use nonnegative factors. The decimal check also rounds the subtracted mass upward.

Finally let m be the padded span of the terminal code and W its weight. For lengths below m use one word. For larger lengths select a partial word, retain its d fixed letters in the first m positions and recursively fill the other positions. Distinct first choices separate. The resulting code sizes satisfy \(M_j\ge t^{j-m}W^{\lfloor j/m\rfloor}\) by induction. Since W exceeds one, some finite length gives rate above t. See the [conversion argument](../../../C7Lean/Seven/Conversion.lean) for this last step.

## Search replay

The saved [initial schedule](incumbent.json) comes from adding public prefixes to the previous shape library and refitting call choices. The optional [search](polish.py) starts there, tries subtree replacements and reassigns calls according to their relative weights for P and Q. The verification does not depend on reproducing the search.

    python3 -B -I horizon/polish.py candidate.json
    cmp candidate.json horizon/schedule.json

This reproduced the schedule locally. The [search scores](polish.log) are at 3.25885805, deliberately above the certified endpoint. Floating-point ties may vary by platform.

This work extends the [two-tree code of Rethna Pulikkoonattu and Pavan Shivaram](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree) and [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated). OpenAI Codex performed this additional search, implementation and verification.
