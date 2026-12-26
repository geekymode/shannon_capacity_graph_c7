# Two public columns and isolated words

**Provisional computer-assisted result, 25 December 2026**

\[
\Theta(C_7)>\frac{325885820364636}{10^{14}}=3.25885820364636.
\]

The increase over [Prism](../prism/README.md) is **0.00000006967774**. Both numerical checks passed. They share the separation and projection code. Independent mathematical review and a formal proof of this extension remain open.

## Replay

Run from the extracted root with Python 3.10 or later. Verification uses only local files and the standard library.

    python3 -B -I facet/replay.py

The script checks the [schedule](schedule.json) at the [specified endpoint](rate.txt), compares the two arithmetic outputs with the saved logs and runs [nine tests](tests.log). In the repository patch layout, use experiments/c7-cascade as the working directory.

| Argument | Bound on terminal weight minus one |
|---|---:|
| 3.25885820364636 | greater than 2.2313 × 10⁻¹² |
| 3.25885820364637 | less than −6.4815 × 10⁻¹³ |

The [integer enclosure](integer.log) uses outward division with scale 10⁵⁰. The [decimal evaluation](decimal.log) uses 80 digits, downward rounding and an alternative calculation of private weights. The larger argument bounds the root of this schedule alone. The general upper bound is unchanged.

## Construction

A partial word fixes some letters of the seven-cycle and leaves the rest free. Two words separate if their cyclic distance is two or three at some position fixed in both. Give each word with d fixed letters weight \(t^{-d}\). Products on disjoint coordinates multiply weights. Mutually separated unions add weights. All shorter words are padded with wildcards.

Use the [Prism invariant](../prism/README.md). Each option supplies a separated pair P,Q whose union is internally separated. Q also separates from the reference even product on the public blocks. Each public word records its four parity signs under the successive powers of the block isometry. Products multiply signs componentwise. Assign words whose first sign is −1 to Q and the remainder to P. Start with the even and odd products of the 367-word seed. All calls use the preceding round.

The 85-round schedule has 162 options, including 13 original direct tables, three short tables, seven prefix projections, 129 projections of one full column and ten projections of two columns. The terminal tree widths are 15, 18 and 22.

### Two public columns

In each option marked d, the first block comes from the fixed 18-entry list of node indices in [two_columns.py](two_columns.py). Each node is a separated set checked by the original verifier. The compiler checks every necessary first-column edge directly against the five-letter words. The next k−1 blocks come from projecting the second column of the same triples. The third tree is private.

For two distinct triples, use the third column if its roles separate. Otherwise the fixed first block suffices whenever the first roles have a guaranteed edge. For every remaining pair the second roles must separate. Passing the triples in the order second, first, third to the Prism compiler imposes exactly these obligations. This avoids assuming that two independently modified columns will preserve each other's edges. Within each row take a product on disjoint blocks. The saved tree fields for d are the second-column tree, an ignored placeholder a and the private third tree. The first two private label weights are one.

### Isolated public words

Among all fully specified leaves in the public data, 32 words each separate from every other distinct member of the union. [isolated.py](isolated.py) computes the set and checks compatibility for changed leaves as well. A dotted tag selects this rule in 57 options.

Keep the words whose final public block lies outside that set. The compiler follows the right operand of each ordered product, distributes the restriction over sums and commutes it with sign filters. It requires the path to end at a fully specified leaf with known restricted counts. Neither a wildcard nor an unresolved call can serve as that leaf. Removing words preserves all prior separations.

For every isolated final block, use the entire preceding round's option indexed after the dot at width k−1 on the earlier public blocks, with its own private positions. At width one the isolated block stands alone. Different final blocks separate, including across the kept and added families. For equal isolated blocks the selected continuation separates. The two parts of the unrotated call together give the full separated union. Split again by the new product's first sign.

### Finite private sequences

The private seed has its own set S of 32 isolated words in the union of B,H,V,N,A,D. They all belong to B and N and to no other seed role. The decimal check finds them by counting cell occupancies. At an eligible leaf remove S from each role. For each remaining word x, allow sequences of zero through 20 elements of S followed by x. Each sequence uses up to 21 blocks and is padded to that span.

Two different prefixes separate at their first differing element or where the shorter prefix ends and the longer continues. With equal prefixes the final words retain the original internal separation and all required role edges. A retained final word therefore contributes
\[
\sum_{i=0}^{20}32^i t^{-5(i+1)}.
\]
The integer check evaluates this by a finite recurrence and the decimal check sums the powers directly.

Start at the root of each private main tree. Descend both children at a two-entry join and only the right child at a five-entry join. The left subtree of every five-entry join remains ordinary throughout, keeping all call interfaces and frozen parity products intact. Public leaves are unchanged by this private rule. The [control](comparison.log) uses the same final schedule with ordinary private leaves throughout.

    python3 -B -I facet/compare_facet.py

### Conversion to ordinary codes

The construction has finite span m because the depth and prefix lengths are finite. For a separated family of weight W greater than one, recursive filling of the free positions gives ordinary codes of size at least \(t^{n-m}W^{\lfloor n/m\rfloor}\) at length n. Distinct first choices already separate and equal first choices leave the continuation to supply separation. Every first choice fixes at least one letter. For some sufficiently large n this estimate exceeds \(t^n\), yielding the strict capacity bound.

## Reproduce the final optimization

The saved [candidate bank](prefit.json) includes the additional two-column options, alternative private trees and public continuation indices. The [NumPy search](search_facet.py) starts from that intermediate bank, refits the private trees and continuations, then removes unused and duplicate options. It ranks candidates with 70 floating-point rounds and a geometric approximation for the private sequences. The two checkers use the finite 85-round construction above.

    python3 -B -I facet/search_facet.py candidate.json
    cmp candidate.json facet/schedule.json

This reproduced the schedule locally. See the [search log](search.log). The earlier exploratory search that generated the candidate bank is outside this replay.

This builds on [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
