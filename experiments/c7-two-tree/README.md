# A two-tree refinement of the 51-round code

The new [certificate](schedule.json) gives the strict lower bound

$$
\Theta(C_7)>\frac{325885749276528}{100000000000000}
=3.25885749276528.
$$

The increase over the [previous 51-round certificate](../c7-iter51/) is **0.00000038535528**. Both of Jason Champagne's arithmetic verifiers and the end-to-end Lean proof passed. The proof uses native evaluation for finite checks. Independent review is pending.

![Before and after at widths two and three, including the contribution of each step.](before-after.svg)

[Replay the certificate](#replay) · [Check the Lean theorem](#lean-proof) · [Does the rate belong to the cosine field?](cosine.md) · [Explore the Fourier modes](../fourier/atlas.html)

## Where the gain came from

A partial word fixes some positions and leaves others free. Two such words must separate at a position that both fix. In [Champagne's construction](https://github.com/champagnej/c7-matching-9a/blob/c59c1cd47f37592ab201237984a53ed03434d751/iterated/README.md), a row joins a public set of words to one label in each private tree. A public width of two means ten letters in two groups of five. The private trees supply additional positions and can call lists from the preceding round.

At widths two and three we replaced each 34-row table of three private labels with the 14-row table previously used at width four. This change eliminated 40 intermediate rows. Every pair still separates either in the public sets or at a private label. The change alters both the weight and the split between the two lists that feed later rounds. The final score is the weight of the 18 terminal products after all 51 rounds.

| Step | Public nodes | Intermediate rows | Verified cutoff | Increase from preceding step |
|---|---:|---:|---:|---:|
| Previous 51-round schedule | 294 | 214 | 3.25885710741 | — |
| Transfer public products | 4,063 | 214 | 3.25885711284031 | 0.00000000543031 |
| Adapt the two-tree table | 4,057 | 174 | 3.25885748423143 | 0.00000037139112 |
| Refit private trees | 4,057 | 174 | **3.25885749276528** | 0.00000000853385 |

These increments depend on the order of the steps. In a separate control we kept only public nodes from the previous 51-round code, merged duplicate nodes and reused the refitted private trees. This **274-node version reaches 3.25885748670408**, retaining 98.43% of the total increase. For a small starting point, use the `compact` case of [compare.py](compare.py). The difference between the two versions includes placement and product choices. It does not measure a causal effect of a Fourier mode.

## How the search worked

1. **Transfer public sets.** We mapped products from the [earlier matching study](../fourier/#how-the-certificate-changed) into the orientation of the public words. With least-significant digit first, the isometry sends $(a,b,c,d,e)$ to $(a,2-c,e,b,2-d)$ modulo seven. At each width from two to nine we checked compatible assignments of complete sets and priced them by their contributions to the terminal weight.
2. **Move a table between widths.** We tested the public separation requirements of alternative tables against the available sets. For the width-four table, the public roles in order of first appearance are `A B D F H N V X` in the earlier graph's notation. At width two their new assignments are `D B A N V N H Y`. At width three they are `A B D F H N V X`. Two roles can use the same public set if the associated private labels always separate. The initial pair of private trees for both widths came from the first repeated width-four table.
3. **Refit the tree choices.** We propagated sensitivities of the terminal sum backwards through the 22 list weights. Fixing the other trees makes a row score linear in one tree's label weights. For a fixed left width a call bit affects the coefficient of one right-child label. This permits a dynamic program over the left spine with ordinary right children. We also tested right subtrees from the existing library and joins with no call bits. We capped the refit at three passes. The second pass found no further gain in this search. Only the first tree at widths five and seven changed during the refit.

The seed, initial repetition count, later block counts `40, 1, 6, 2, 1`, renewal threshold `yz = 5`, terminal labels and three terminal trees of widths 15, 18 and 22 stay fixed. The table for the initial round changes at widths two and three. The resulting library contains 134 distinct tree nodes. Search used floating point to choose candidates. The verification starts from the integer witness and makes no optimality assumption.

## Replay

From the repository root with Python 3.10 or later and assertions enabled, run

~~~sh
python3 experiments/c7-two-tree/replay.py
python3 experiments/c7-two-tree/compare.py --both
python3 experiments/c7-two-tree/cosine.py
~~~

Each script also accepts the path to a local [iterated directory](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated). The scripts use the standard library, verify the input hashes and run in temporary directories. [replay.py](replay.py) combines the pinned inputs, the previous [51-round schedule](../c7-iter51/schedule.json) and the [new schedule](schedule.json). It runs the unchanged integer checker and directed-decimal audit. The [verification log](verification.log) records a terminal weight above $1.0000000000014111174$.

[compare.py](compare.py) restores the intermediate cases with the six extra nodes in [transfer.json](transfer.json). The [comparison log](comparison.txt) lists the cutoff fraction, graph size, row count and two signed integer excesses in units of $10^{-60}$. The first is rounded down at the stated numerator. The second is rounded up at the next numerator. These [two-sided checks](cosine.md#how-the-interval-was-checked) place each construction's exact root strictly between its two trial rates.

Redraw the [comparison graph](before-after.dot) with Graphviz 2.40.1 from this directory using `neato -n2 -Tsvg before-after.dot -o before-after.svg`.

## Lean proof

Use Lean 4.36.0 with Mathlib v4.36.0. Choose a fresh output directory.

~~~sh
work=$(mktemp -d)
python3 experiments/c7-two-tree/replay.py --lean "$work/lean"
cd "$work/lean"
lake exe cache get
lake build Check52
~~~

To repeat the sequential compilation and kernel replay with an existing Mathlib environment, run the following from the repository root in the same shell. The repository's `C7Lean` dependencies must already be available.

~~~sh
cd C7Lean
lake env sh ../experiments/c7-two-tree/check_lean.sh "$work/lean"
~~~

[prepare_lean.py](prepare_lean.py) copies the [previous proof](../c7-iter51/lean/) to the new directory. It specializes the rate, the public table size including 12 free entries, the row count and the expected integer. The proof of [realization](../c7-iter51/lean/Soundness52.lean) keeps its original steps. The generated `data.txt` has SHA-256 digest `d53ef86dc241bd61741274f46cb92de6176c85cc8ebc07d98165b0651064eaab`.

The [Lean log](lean.log) records the closed theorem and replay of all 12 modules.

~~~lean
Iter52.unconditional_c7_capacity_gt :
    325885749276528 / 100000000000000 < Shannon.capacity (SimpleGraph.cycleGraph 7)
~~~

The computed integer is $1000000000001411117407860456970055266291475117554083958388258>10^{60}$. The proof has no remaining realization hypotheses. Its axiom report contains `propext`, `Classical.choice`, `Quot.sound` and 13 `native_decide` results. These finite decisions trust the Lean compiler and runtime. The kernel replay checks the proof terms with those decisions available as axioms. JSON conversion is external to Lean.

This refinement builds on Jason Champagne's iterated partial code and verifiers, and the 51-round construction and Lean proof by Rethna Pulikkoonattu and Pavan Shivaram. OpenAI Codex assisted with search, analysis, verification and documentation.
