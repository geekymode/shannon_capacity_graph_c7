# Projecting a recursive tree onto public coordinates

**Provisional result, 25 December 2026**

$$
\Theta(C_7)>\frac{325885793668075}{10^{14}}=3.25885793668075.
$$

The increase over the [65-round certificate](../multilist/README.md) is 0.00000025805263. The construction uses 85 finite rounds. [Integer and decimal checks](verification.log) passed. The extension has no Lean proof and requires independent mathematical review. The general Lovász upper bound is unchanged.

## Replay

From the workspace or the root of the extracted archive, with assertions enabled and Python 3.10 or later, run

    python3 -I -B spine/check.py
    python3 -I -B spine/decimal_audit.py
    python3 -B spine/test_spine.py -v
    python3 -B spine/compare.py

Only the standard library is needed. The inputs are [schedule.json](schedule.json), [rate.txt](rate.txt) and the seed, public products, rows and 18 terminal triples from [pairpass3](../../c7-pair-trades/strongest.json). The verifier imports the [multi-list rules](../multilist/verify.py) and pins the base certificate and upstream integer checker. The separate [decimal audit](decimal_audit.py) uses the upstream cell-box calculation for the public sets. It checks the new arithmetic by another recurrence. The combinatorial checks for the new rules are in [check.py](check.py).

The fixed-point lower estimate of the excess is greater than $2.9988\times10^{-13}$. At 3.25885793668076 even the upper estimate is negative, below $-2.1486\times10^{-12}$. The latter number brackets the weight root of this one construction only. The decimal audit uses 80 digits and rounds down.

## What changed

The earlier recursion kept the same public rows for every option at a given width. This schedule lets each option use a different construction. Most options now reuse the 18 terminal triples inside the recursion. The first of the three trees carries the public coordinates. Its remaining coordinates and the other two trees are private.

| Key in schedule.json | Options | Construction |
|---|---:|---|
| base | 11 | Original rows at this width |
| small | 3 | Fourteen rows and two private trees at width one |
| 0 | 19 | Public tree in the first column of each terminal triple |
| 1 | 44 | As above with the last two columns interchanged |

Each entry of tables[k−1] is a key and a tuple of trees. Options of a given width offer alternative list pairs. A call takes one pair from the preceding round. The weights of alternatives are never added together. The three call indices on a five-entry join, including the special value −1, have the [previous meaning](../multilist/README.md). The schedule repeats one table 85 times and finishes with the original 18 triples on three private trees of widths 15, 18 and 22.

[Control runs](comparison.log) isolate two effects. Repeating the previous table for 85 rounds retains its old endpoint of 3.25885767862812 to 14 decimal places. At this same argument the new weight exceeds one by more than 0.00006319. In the small table, VV moves from public node 6 to 4 and VJ from 5 to 3. Reverting just those assignments while keeping the new trees makes the weight at the new endpoint fall short by more than 0.00000112.

## Why the projection works

A pair at width k consists of two lists P and Q of partial words. Their disjoint union must be pairwise separated. Each word of Q must also separate from every word of the original even family on its k public blocks. Separation means cyclic distance two or three at a coordinate specified in both words. All remaining positions of the even family are wildcards. At round zero use the even and odd products of the original seed sets N and A∪D. This is the invariant in the [multi-list argument](../multilist/README.md).

**Alternate leaves.** The first tree of a projected option uses public nodes 1, 4, 6, 5, 0, 2 for B, H, V, N, A, D respectively. The checker verifies both orientations, the same cardinalities and all required leaf separations. On five base-seven digits in least-significant-first order, define

$$
f(a,b,c,d,e)=(4-a,c+5,4-e,-b,d+2)\pmod 7.
$$

This signed coordinate permutation with translations preserves confusability. The checker tests equality of the images of the original N, A and D with the three corresponding alternate sets. No image identity is required for B, H or V.

**Calls inside the first tree.** Apply f blockwise to the public positions of both lists of each called pair before aligning them with the left child. Leave private positions unchanged. This preserves internal and cross separation and carries the original even product to the alternate even product. Swapping A with D at a leaf preserves parity. Consequently the second list of each call separates from the alternate N of that left child. Use fresh private positions for each call and pad every unused position by wildcards. The proof of the join rules requires only the two edges within each call and from its second list to N. The multi-list checker exhausts the eight call patterns, the main-only join and the ordinary rules. No cross-call edge or additional compatibility is needed.

**Which labels are counted.** The public tree must be a spine. Every internal node has a spine on its left and a plain subtree with no calls on its right. Leaves are allowed on either side. By induction B, H, V are exactly their ordinary families on the public blocks, with wildcard padding elsewhere. Indeed the right child's T, I, G agree with N, A, D. Substitution in the three join rules gives BB + HD + VA + DV + AH for B, HN + NV for H and VN + NH for V. These use only ordinary families on the left. Thus each such word fixes exactly 5k letters, even when other labels make calls.

**Splitting the result.** The 18 triples are pairwise separated by the original full relation. Swapping the last two columns preserves this property. For first label B, H or V, compute the set of original parities of products confusable with each public word. At leaves check neighborhoods modulo seven. At a product take the sum of the sets modulo two, since confusability requires confusability in both factors. Assign the whole triple product for a given public word to Q exactly when the only possible parity is odd. Assign every other word to P, including all triples whose first label lies outside B,H,V. This last conservative choice avoids any claim about how the renewed terms project. The union remains separated and every Q word separates from the original even family. This closes the induction. For the two direct table types the original public checker verifies pair separation and the same parity test directly.

**Independent arithmetic.** The integer checker propagates counts for even-only, odd-only and ambiguous masks. The decimal audit instead assigns those cases signs +1, −1 and 0. The signs multiply on products. If the sum of signs is S and the sum of their squares is U, the odd-only count is $(U-S)/2$. These two sums and the total count use exact integer arithmetic. The weight evaluation uses only nonnegative counts and factors.

**Conversion.** Weight a partial word fixing d letters by $t^{-d}$. The terminal union has weight $W>1$ and some finite padded span m. A zero-cost member would have to be alone, which is impossible. For lengths below m take one word. For length j at least m, choose a partial word, retain its d fixed letters in the first m positions and recursively fill the other j−d positions. Different first choices separate. Induction gives $M_j\ge t^{j-m}W^{\lfloor j/m\rfloor}$. At a large enough multiple of m this exceeds $t^j$. This is the [partial-word conversion](../../../C7Lean/Seven/Conversion.lean).

## Search

    python3 -B spine/search_spine.py candidate.json
    cmp candidate.json spine/schedule.json

The optional search uses the earlier library and additional shapes saved in more.json from local subtree replacements. It tries 15 relative weights for Q, fits a public spine and private columns, and removes unreachable and duplicate options. It ranks ten candidate schedules by their finite weight at 3.258857945. The fourth pass won. All [search scores](best.log) are negative at that deliberately higher trial point. The certified rate comes from the separate integer bracket. Floating-point ties can vary by platform.

This extends the work of Rethna Pulikkoonattu and Pavan Shivaram on the [two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree) and Jason Champagne's [iterated construction and verifiers](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated). OpenAI Codex performed the additional search, implementation and checks. No claim of global optimality or priority is made.
