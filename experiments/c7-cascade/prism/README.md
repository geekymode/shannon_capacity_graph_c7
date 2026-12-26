# Choosing a public list from the suffix

**Provisional computer-assisted lower bound, 25 December 2026**

\[
\Theta(C_7)>325885813396862/10^{14}=3.25885813396862.
\]

The increase over [Cascade](../cascade/README.md) is **0.00000001264565**. The [integer enclosure](integer.log) and [decimal evaluation](decimal.log) share the [separation compiler](custom_graph.py). The extension awaits independent mathematical review and formalization.

## Reproduce the result

From the extracted root, run the following command with Python 3.10 or later. Verification uses the standard library and local data.

    python3 -B -I prism/replay.py

This checks the [85-round schedule](schedule.json), compares both arithmetic outputs with the saved logs and runs [six regression tests](tests.log). The 122 options use the same table widths as Cascade. The final three trees have widths 15, 18 and 22.

| Argument t | Outward bound on terminal weight minus one |
|---|---:|
| 3.25885813396862 | greater than 1.8444 × 10⁻¹² |
| 3.25885813396863 | less than −1.0181 × 10⁻¹² |

The second row bounds the root of this finite witness only. The general capacity upper bound is unchanged. The integer recurrence uses scale 10⁵⁰. The decimal pass uses cell boxes to compute compatibility, a separate private recurrence and 80-digit downward rounding.

## Why the choices work

Two partial words separate when a position fixed in both has cyclic distance two or three. Each word fixing d symbols has weight \(t^{-d}\). Use disjoint blocks for products, share the coordinates of each required list across its occurrences and pad with wildcards. A pair P,Q has a separated union. Every member of Q also separates from the ordinary even reference on the public blocks. Initially use the even and odd products of the 367-word seed. Each call takes its pair from the previous round.

**Two ways to make a call.** Keep the four signs of [Orbit](../orbit/README.md). For a public word w, sign j records compatibility of \(f^j(w)\) with the original even and odd references. The values +1, −1 and 0 mean even only, odd only and both. The block isometry f has order four and sends the ordinary reference E to the alternate reference f(E). Signs multiply componentwise on products.

* An integer index selects the ordinary Cascade call. Split on sign 0 equal to −1 for Q and apply f to every public block. The resulting Q separates from f(E).
* An unrotated call uses the same underlying separated union. Split on sign 3 equal to −1 for Q and leave the blocks in place. This works because \(f^3=f^{-1}\), so separation of \(f^3(w)\) from E is equivalent to separation of w from f(E). A one-element array in a prefix root encodes this choice. The width-one prefix at index 4 takes entry 5 this way.

**Conditioning on the suffix.** Twenty projected roots use a two-element array [j,l] in the slot for rI and sI. Here r and s stand for P and Q. All these I occurrences at one join use a single right child with all their separation obligations merged. For each right word with first sign +1, use the unrotated call to entry l on the left. For the remaining right words use the ordinary call to j. The compiler partitions the right histogram before taking products.

Distinct right words in this common list already separate. Equal right words choose the same left pair, so the required r versus s comparisons hold. Each version of s separates from the frozen alternate even family. All comparisons assigned to the right factor still hold on subsets. The other comparisons follow the [Cascade expansion](../cascade/README.md). For the prefix, the choice is constant over the private right child. No edge between unrelated table entries is assumed.

**Leaf exchanges.** At each unfrozen public leaf, try the replacements 3660 → 6110, 13016 → 13358, 11283 → 13677 and 16388 → 16046 in order, using the upstream base-seven word encoding. Accept each only if its incoming word conflicts precisely with the removed word in the current set and with no word required to separate from this vertex. The compiler then checks cardinalities, internal separation and every final edge. Frozen references remain unchanged.

**Checks and conversion.** The tests compare the inverse sign with direct alternate reference neighborhoods on all 16,807 five-letter words. They check the common suffix and compare formal product expansions with all suffixes sent down each branch in turn. The [control experiment](comparison.log) keeps the leaf changes and reverts the 21 new call choices without refitting. Run it with the following command.

    python3 -B -I prism/compare_prism.py

A finite separated terminal family of padded length m and weight W greater than one gives ordinary codes by recursive filling. First choices separate, and for a fixed first choice the continuation separates on the free positions. The resulting size at length n is at least \(t^{n-m}W^{\lfloor n/m\rfloor}\). This exceeds \(t^n\) for some sufficiently large n, giving the strict capacity bound.

## Optional search

The [search](search_prism.py) starts from Cascade. It refits the private trees and the call choices, then varies the public splits. NumPy evaluates 70 trial rounds by joint moments for ranking. The final checks use all 85 rounds and explicit sign histograms. Run with a fresh output path.

    python3 -B -I prism/search_prism.py candidate.json
    cmp candidate.json prism/schedule.json

This extends [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
