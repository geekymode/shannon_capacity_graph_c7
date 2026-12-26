# Surge · Filling free blocks in the seven-cycle construction

**Provisional computer-assisted lower bound, 25 December 2026**

\[
\Theta(C_7)>\frac{325885856696143}{10^{14}}=3.25885856696143.
\]

This raises [Facet](../facet/README.md) by **0.00000036331507**. Independent mathematical review and formalization remain open.

## Replay

From the extracted archive root or the repository's experiments/c7-cascade directory, run

    python3 -B -I surge/replay.py

The replay uses Python 3.10 or later and the standard library. It compares both numerical outputs with the saved logs and runs [ten tests](tests.log). The [schedule](schedule.json) has 160 entries, 110 rounds and terminal widths 15, 17 and 21.

| Argument | Bound on terminal weight minus one |
|---|---:|
| 3.25885856696143 | greater than 3.3074 × 10⁻¹² |
| 3.25885856696144 | less than −1.9604 × 10⁻¹² |

The [integer check](check_surge.py) rounds outward at scale 10⁵⁰. The [decimal check](decimal_surge.py) uses 80 digits with downward rounding. It computes compatibility by cell occupancy and counts free blocks during evaluation. The integer check instead compiles a separate expression for each occupied width. They share the underlying projection and separation code. The second endpoint only bounds the root of this particular schedule. The general upper bound is unchanged.

## Construction

A partial word has fixed letters and wildcards. Two words separate when some position fixed in both has cyclic distance two or three. Assign weight \(t^{-d}\) to a word with d fixed letters. Use disjoint coordinates for products and sum weights over separated unions. Pad unused positions with wildcards.

### Two common prefix symbols

First check the unreduced private seed, public rows and alternate seed as in [Facet](../facet/README.md). In the upstream base-seven encoding, let E consist of 700 and 11554. Both words belong to B and N alone among the private seed roles. Each separates from every other distinct word in the union of all private and public leaves. The block isometry maps E to itself. [The reduction](reduced.py) removes E from every seed role and every explicit public leaf before building products. This preserves the required edges by restriction. The tests also check the newly exchanged leaves and all four orientations against E.

The reduced reference has 320 even and 45 odd words. Start with its even and odd products. Use Facet's private sequences and isolated last-block replacements with the 30 remaining isolated symbols in each respective alphabet. At eligible private leaves use zero through 20 such symbols before a retained block. Ordinary references and the left subtrees used by calls keep their reduced, unencoded representation at this stage.

### Completing a public row

Take a separated option at width k before splitting it into the two lists P and Q. A public row may include free blocks. Count one occupied block for each explicit five-letter leaf and the entire declared width for each call from the previous round, even when that call leaves positions free. Sum occupied widths over products. A wildcard contributes zero. This leaves n free blocks, between zero and five in this schedule. The symbolic tests compare the groups with the original expansion, including repeated calls.

Record four parity signs for the occupied part as in [Prism](../prism/README.md). In each orientation the sign is +1 for compatibility only with the even reference, −1 for compatibility only with the odd reference, and zero for compatibility with both. Products multiply signs. Temporarily omit the free blocks, so the empty product has four positive signs. The earlier choice of a list based on a suffix stays unchanged. The compiler checks that the expression tested by that choice is unchanged when it groups terms by occupied width.

For n positive use the first sign of the occupied part.

| Sign | What goes into the free blocks |
|---|---|
| +1 | The entire separated union from the previous round at width n, selected by fill[n−1] in the schedule. An index of −1 selects the initial product. |
| −1 | The entire initial product of the reduced 365-word reference at width n. |
| 0 | Leave the blocks free. Their full sign vector is zero. |

Use free blocks in coordinate order and fresh private space for the chosen continuation. Two distinct original words already separate on fixed positions that the completion leaves unchanged. For equal original words, distinct completions separate by the selected family's internal separation. This argument also covers a completely free public prefix. The recursion is finite because calls always use the preceding round.

Multiply the occupied signs by the completion's signs. If n is zero, keep the original signs. Send words of first sign −1 to Q and all others to P. Thus Q separates from the entire even reference, as required by the original join rules. The [compiler](completion.py) uses the two parts of an unrotated call together for the entire union. The decimal evaluator reads the corresponding whole histogram directly. The [control](comparison.log) disables completion with the same trees and prefixes. At the claimed rate the terminal weight then falls below one.

    python3 -B -I surge/compare_surge.py

### Apply the common prefixes last

After all public choices and all private trees have been assembled, replace each fixed five-letter block x by zero through 12 elements of E followed by x, padding to a common span of 13 blocks. A wildcard block becomes 13 wildcard blocks. E is disjoint and separated from every retained block in every orientation. Different prefixes separate at the first difference or where the shorter prefix ends. With equal prefixes the original separation remains. Two different expansions of the same word also separate. Consequently each fixed block contributes

\[
z=\sum_{i=0}^{12}2^i t^{-5(i+1)}.
\]

This substitution is made in the final word. Evaluating the recursion with z accounts for the same weights. For example each retained block at an eligible private leaf contributes \(\sum_{j=0}^{20}30^j z^{j+1}\).

### From weight to capacity

The finite terminal family has some padded length m. Its weight W exceeds one, so each member fixes at least one letter. Recursively fill free positions with a new choice whenever at least m positions remain. Distinct choices separate, and equal choices leave the continuation to supply separation. Induction gives at least \(t^{n-m} W^{\lfloor n/m\rfloor}\) ordinary codewords at length n. For a sufficiently large multiple of m this exceeds \(t^n\), which proves the strict inequality assuming the construction checks.

## Reproduce the final search

The [starting bank](prefit.json) contains the earlier fit of the reduced Facet tables with public completions. The [NumPy search](search_surge.py) refits the trees and continuation indices for four steps. It uses 65 floating-point rounds and geometric series for ranking. Both checkers use the saved 110 rounds and finite prefix lengths.

    python3 -B -I surge/search_surge.py candidate.json
    cmp candidate.json surge/schedule.json

This extends [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
