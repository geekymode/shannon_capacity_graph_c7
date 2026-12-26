# Reusing earlier lists in both public branches

**Provisional computer-assisted lower bound, 25 December 2026**

\[
\Theta(C_7)>325885812132297/10^{14}=3.25885812132297.
\]

The increase over [Orbit](../orbit/README.md) is **0.00000007964653**. The [integer enclosure](integer.log) and [decimal check](decimal.log) passed. Both use the new separation graph and expression compiler. Independent mathematical review and Lean formalization of this extension remain open. No claim of optimality or priority is made.

## Replay

Run from the workspace or extracted archive root with Python 3.10 or later and assertions enabled. The verification commands use only the standard library.

    python3 -B -I cascade/check_cascade.py
    python3 -B -I cascade/decimal_cascade.py
    python3 -B -I cascade/test_cascade.py -v
    python3 -B -I cascade/compare_cascade.py

The new inputs are [schedule.json](schedule.json) and [rate.txt](rate.txt). The arithmetic operates on the 85 finite rounds in the file. At 3.25885812132297 the terminal weight exceeds one by more than \(2.6620\times 10^{-13}\). At 3.25885812132298 it falls short by more than \(2.5691\times 10^{-12}\). These two arguments bracket the root of this particular witness only.

## What changed

Orbit allowed calls to previous rounds along the left branch of a projected public tree. Its right branch was plain. A product term therefore contained at most one public call. The new rule lets the right branch use previous rounds too. At public width four, for example, two pairs of blocks can each use a call internally. Some terms in this witness contain three public calls. Each call takes a list from the preceding round on its own blocks.

The [control](comparison.log) first reproduces the earlier endpoint. In [first.json](first.json), only the public trees of 96 options of widths four through ten have changed. The other columns, the terminal trees and the depth are unchanged. That change alone pushes the lower bound past 3.25885812. The final refit improves it further. It uses 122 alternatives, with 13 original direct options, three short ones, seven prefixes and 99 full projections. The three terminal widths remain 15, 18 and 22.

## Why the products work

Use the [multi-list invariant](../multilist/README.md). A list pair P,Q is a separated union of partial words, and every word of Q separates from the reference even family on the public blocks. Separation means some common specified coordinate differs by two or three modulo seven. Unused coordinates are wildcards. Each word fixing d letters carries weight \(t^{-d}\). At round zero use the even and odd products of the 367-word seed.

**Tree constraints.** A full projected first tree can now use the main-tree grammar. A five-entry join has a left spine and a right main tree. Its three indices choose the previous round's pairs at the width of its left child, with −1 keeping the ordinary terms. A spine retains a spine on its left and a plain tree on its right. Plain trees have no calls. A two-entry main join uses two main children and no local call. For a prefix, only the left spine of the root is public. Direct options and private trees follow the previous rules.

**Separation.** At every public join the [compiler](graph.py) expands each required role into product terms. Within each role it compares distinct terms, and across required edges it compares every pair. It assigns each comparison to a factor that guarantees separation and passes those requirements down the tree. For a call, the two available guarantees are separation between P and Q of the same slot and separation between Q and the ordinary reference N. Whenever the latter is used, freeze the N occurrence and its descendants. The reference can occur on the left of a five-entry join, which still has the spine restriction. It therefore has the original parity expansion. Where the ordinary formulas use N,A,D on a right child, that child is plain and agrees with T,I,G. At leaves the [row-dependent replacements](../horizon/README.md) are checked on the actual words. This inductive argument permits two independently expanded public factors.

Each product uses disjoint blocks in its two factors. Use disjoint private positions for different factors, align public positions within a slot, and pad unused positions with wildcards. Calling the same option on both sides takes a Cartesian product of two copies. Caching an expression only shares the computation of its weights. A sum keeps repeated terms with their multiplicities, and a repeated factor contributes its square.

**Four signs.** The [Orbit projection](../orbit/README.md) associates to each public word signs in \(\{-1,0,1\}^4\). They record odd-only, ambiguous and even-only compatibility for each of four successive orientations. The isometry f from the [spine construction](../spine/README.md) maps the original reference to the alternate one and has fourth power equal to the identity. A call first selects P or Q using the first sign and then applies f, rotating the signs one place left.

For two public factors with weight histograms A and B the product histogram satisfies
\[
C_z=\sum_{x,y\, :\, x_i y_i=z_i\ \forall i} A_x B_y.
\]
Compatibility requires compatibility in both factors, and compatible parities add modulo two. This proves the componentwise sign rule even when both factors contain calls. Sum the histograms of separated alternatives. At the completed option assign exactly the first-sign −1 classes to Q. They exclude every even reference word. The rest go to P. This closes the invariant.

**Arithmetic.** The integer check uses scale \(10^{50}\), exact integer products and outward division after accumulating each product class. All coefficients are nonnegative. The decimal evaluation uses the upstream cell boxes for leaf signs, 80-digit downward rounding and a forward pass through the same expression graph. The [regression tests](tests.log) independently expand the role equations as formal polynomials in the seed weight and call variables. After ignoring sign labels they check every projected term against the graph, including repeated factors. They also check the allowed tree modes and the order of the alignment.

**Conversion.** A terminal partial code of weight W greater than one and finite padded length m yields an ordinary code by recursively filling free positions. Every terminal choice fixes at least one letter. Distinct first choices separate. Induction gives \(M_j\ge t^{j-m}W^{\lfloor j/m\rfloor}\), which exceeds \(t^j\) at some sufficiently large multiple of m. See [the conversion argument](../../../C7Lean/Seven/Conversion.lean).

## Optional search

The [search](search_cascade.py) uses NumPy. Starting with Orbit, it tries near-balanced public splits, refits the calls and searches neighboring tree shapes. It evaluates products using the 81 moments of the four signs with exponents in {0,1,2}. Products multiply these moments componentwise. The indicator for a negative sign x is \((x^2-x)/2\). The verification scripts use direct histograms.

    python3 -B -I cascade/search_cascade.py candidate.json
    cmp candidate.json cascade/schedule.json

This reproduced the witness locally. The [search log](search.log) records the pass, 70-round trial excess at 3.258858121 and cumulative graph size. Ranking at an earlier, higher trial rate reversed the order of two candidates near their roots. The final selection uses the closer trial rate and the certificate independently evaluates 85 rounds.

This builds on [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
