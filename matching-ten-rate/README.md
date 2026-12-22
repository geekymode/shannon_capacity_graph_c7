# Ten-part covers and an exact trial rate for the seven-cycle

**Rethna Pulikkoonattu and Pavan Shivaram**

The provisional lower bound is

$$
\Theta(C_7)>\frac{3258852543492162500000000000000}{10^{30}}=3.2588525434921625.
$$

It improves the [nine-part rate](../matching-ternary-rate/) by $3.420704\times10^{-10}$. The implication for Shannon capacity depends on the matching and schedule arguments in [Jason Champagne’s v14 construction](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). Those arguments still await independent review.

The [private tree placement result](../matching-ternary-placement/) at 3.258852543473617 changes a different part of the construction. This trial exceeds that value by $1.85455 \times 10^{-11}$ and uses the original trial 60 private assignments.

## What changed

A product tree builds a large factor recursively from two smaller ones. A cut stops the recursion at $m$ subtrees, preserving their left-to-right order. For each subtree use the three classes $A,D,N$. A word encodes a Cartesian box, with $X=\\{D,N\\}$, $Y=\\{A,N\\}$ and $*$ allowing all three letters. A wildcard still occupies the full child in the graph.

To determine the root class of a cell, combine the two child classes at each fork. A neutral right child returns the left class. A neutral left child with a nonneutral right child exchanges $A$ and $D$ on the right. Two nonneutral children give $N$. A cover for $X$ excludes root class $A$, and one for $Y$ excludes $D$. The number of legal cells for either target is

$$
L_m=\frac{3^{m+1}+(-1)^m}{4}.
$$

For $m=10$, each of the seven ten-part lists therefore covers 44,287 cells. The verifier enumerates all legal cells independently, checks each appears once, and separately tests separation in the underlying product graph. Cell counts alone would miss overlapping boxes or incorrect edges.

Compared with the [nine-part inputs](https://github.com/geekymode/shannon_capacity_graph_c7/tree/8cfd3bdc33f891ecf08d586f574b2e7ae5a9e4cb/matching-ternary), eight lists change on eight distinct trees. Five nine-part and two eight-part lists move to ten parts. One eight-part list is repacked at the same width. The other 33 lists are unchanged.

| Cut width | Lists | Product words | Legal cells |
|---|---:|---:|---:|
| 2–7 | 23 | 5,380 | 12,983 |
| 8 | 8 | 15,557 | 39,368 |
| 9 | 3 | 15,268 | 44,286 |
| 10 | 7 | 117,351 | 310,009 |
| Total | 41 | 153,556 | 406,646 |

After the packing search, the prices, multipliers and mixture probabilities were refitted on the trial 60 menus. Only the trial numerator changes between the two runs below. Each run recomputes the integer balance correction and all 1,045 gain floors. The required minimum is strictly above $10^{23}$ at scale $10^{35}$.

| Exact trial | Minimum floor | Limiting signature |
|---|---:|---|
| 3.258852543492 | 1828354899572790586576997 | `((110, 1), (18, 0))` |
| 3.2588525434921625 | 100832969634836170918177 | `((110, 1), (110, 1))` |

The larger trial leaves a margin of 832969634836170918177 above the cutoff. Rounding up to 3.2588525435 would exceed the tested threshold.

## Reproduce

Use Python 3.11 or newer, Git, curl, a C11 compiler, shasum and elan with Lean 4.36.0. The optional Python package gmpy2 speeds up exact arithmetic. Run from this directory.

```sh
sh replay.sh
```

The replay fetches pinned sources, checks the data digests, runs the cover audit and upstream geometry checker, rebuilds the exact schedule, audits the modes, independently expands the signature tables, and runs Lean in a temporary directory. Pass a local clone of [c7-matching-9a](https://github.com/champagnej/c7-matching-9a) as the first argument to reuse it. For the cover audit alone run `python3 audit.py packings.json`.

For the arithmetic replays, [install.py](install.py) replaces two pair loops in the temporary copy of the upstream tile checker with [bitcheck.py](bitcheck.py). At each coordinate it indexes the right-hand rows by letter. For a fixed left row, the union of indices allowed by the directed separation relations must contain every required right row. Internal comparisons use indices strictly greater than the left index. Cross-list comparisons use all indices. Run `DIRECT=1 sh replay.sh` to retain the upstream quadratic loops. The standalone geometry check uses the upstream implementation in either case. Run `python3 test_bitcheck.py` to compare the two implementations on 2,000 deterministic directed examples and a 256-row boundary test.

Expected total SHA-256 is `9d31dbbd70b6dbecb86d1dc2a96af96405d38e035eabc4137a393c6cdfbfe4af`. See [the replay log](replay.log) and [Lean generator](Lean/generate.py). Lean checks the legal-cell formula, covers, disjointness, numerator comparison, 72 balance equalities and 1,045 gain floors. Coverage and balance use compiled native decisions. The strict margin test uses kernel reduction. Python and C supply the graph and signature data. The finite checks leave the global matching and asymptotic counting argument outside Lean.

Google Antigravity assisted with the packing search and refit. OpenAI Codex assisted with the rate refinement, arithmetic checks, Lean replay and documentation.
