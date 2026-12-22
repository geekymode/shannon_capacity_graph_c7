# Ternary packing for the seven-cycle

The ternary packing construction is joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

**Provisional lower bound** $\Theta(C_7)>3.258852541505$. This result uses the scheduling and matching assumptions of [Jason Champagne’s trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). It is a computer-assisted result pending independent review.

| Reference | Threshold | Increase over that threshold |
|---|---:|---:|
| [Champagne v14](https://github.com/teorth/optimizationproblems/pull/1380) | 3.25885254044938 | 0.00000000105562 |
| [Pulikkoonattu–Shivaram numerical refit](https://github.com/teorth/optimizationproblems/pull/1382) | 3.258852540557 | 0.000000000948 |
| [Previous ternary packing](https://github.com/geekymode/shannon_capacity_graph_c7/tree/62783b64a2741be01d41cba3251cb2e8c4834a4c/matching-ternary) | 3.258852541201 | 0.000000000304 |

## Lean and nine-part update

The [20-leaf study](Twenty/README.md) is a separate model experiment. Its local weights do not enter the claimed rate.

Two new nine-part lists increase the tested threshold by 0.000000000012 over 3.258852541493. The separate RoleMatching.lean theorem counts unrestricted type-preserving bijections. It requires mathlib and is independent of the standalone certificate.

The updated replay also exports the signature tables and runs Lean 4.36.0. Install elan and use Python 3.11 or later. See [the Lean notes](Lean/README.md) for the finite claims and trust boundary. The global matching argument is still conditional.

Eight new packings replace five earlier entries and three defaults. Six eight-part lists cover 4,921 cells each. Two nine-part lists cover 14,762 cells each. The new threshold exceeds the [seven-part threshold](https://github.com/geekymode/shannon_capacity_graph_c7/tree/e04b2783bd4bc49fef213cf8a4a5c1bd2e81b43e/matching-ternary) by 0.0000000003012. Run python3 audit.py packings.json to check all 39 lists, and python3 census.py packings.json for the box counts by volume. Of 39 lists, 29 cannot be recursively sliced without dividing a selected box.

The [previous published certificate](https://github.com/geekymode/shannon_capacity_graph_c7/tree/edd72637a6ab0cf7cc6d3d005355d732237d044c/matching-ternary) used the same 39 list positions. Two 1,688-word lists now have 4,986 words each. The remaining 37 lists are unchanged. The intermediate rate 3.258852541493 used the earlier packing data. The total gain over the published 3.25885254148 is 0.000000000025.

## Construction

We searched for replacements of the X and Y factors on cuts of private product trees. A cut lists smaller subtrees in their original left-to-right order. For a cut of length $m$, a word of $m$ factor labels specifies a product. We assign its labels the following sets of cells.

| Label | A | D | N | X | Y | * |
|---|---|---|---|---|---|---|
| Cells | A | D | N | D,N | A,N | A,D,N |

The cells are bookkeeping symbols for a packing problem. They do not specify the physical codewords. For this alphabet, disjoint cell sets certify one of the separating pairs AD, AN, DN, AX or DY, up to reversal. An omitted coordinate (*) occupies every cell and cannot supply a witness.

**Why packing works.** Let $B_w$ be the Cartesian product of the sets assigned to the letters of $w$. If two boxes are disjoint, at least one pair of coordinate sets is disjoint. The preceding list gives a separating pair at that coordinate. We additionally filter every candidate against the external neighbors required by Champagne’s construction, A and V for X, D and H for Y. Replacing a child by a verified packing preserves these required comparisons. Induction is on strictly decreasing tree size. The replay checks the physical comparisons separately, including the external requirements.

**Example.** For tree `(b(ab))`, cut into `b` and `(ab)`, the new X list is `D*`, `NY`, `AA`, `AD`. The four boxes cover respectively three, two, one and one cells. The first occupies the entire D row, the second occupies the A and N positions of the N row, and the final two occupy different positions of the A row. The Y list is `A*`, `NX`, `DA`, `DD`.

For each eligible word we estimate a weight by multiplying the evaluated child weights. We maximize the sum of the selected weights subject to
$$
\sum_{w:\,c\in B_w} z_w\le 1\quad (c\in\{A,D,N\}^m),\qquad z_w\in\{0,1\}.
$$
A cell with an eligible singleton filler can always receive it when uncovered. The search subtracts those baseline weights from candidate boxes and packs positive surpluses. It then restores uncovered singleton fillers. The solver has a time limit and we claim no optimality.

The historical seven-part data specify 14 X and 22 Y packings on 22 trees, with 7,949 product words. Ten entries replace explicit v14 packings and 26 replace default products. Three replacements use seven parts. These comprise one X and two Y packings, containing 715, 673 and 745 words respectively. The remaining cuts use at most six parts. Reusing these substitutions inside larger products changes their weights, so we refit the numerical parameters and recompute the integer balance correction. The request menus, variant words, separator edits and shared-list indices stay fixed. The [earlier refit](../matching-v14-refit/) describes the numerical method. At the earlier rate of 3.258852541201 with the previous packings the numerical score was approximately 1.000000000129 with only the X changes and 0.999999937073 with only the Y changes after rebalancing prices. These are diagnostics only.

### From six to seven parts

Only three cuts changed. Their word counts rose from 244 to 715 for X and from 250 to 673 and 266 to 745 for Y. The other 33 packings are unchanged. The extra 1,373 words are local product choices. The capacity estimate comes from recomputing the schedule and balances.

For a graph interpretation, join distinct words when their boxes intersect. The selected words form an independent set in this auxiliary graph. In the physical strong power $C_7^{\boxtimes n}$, distinct codewords must differ in some coordinate by one of $\{2,3,4,5\}$ modulo seven. A disjoint factor pair supplies a local separation witness through the child construction. The geometry checks also test the required external comparisons.

## Reproduce

Run `sh replay.sh` here with elan, Lean 4.36.0, Python 3.11+, NumPy, SciPy, a C11 compiler, Git, curl, tar, shasum and network access. Keep assertions enabled. The script uses gmpy2 if installed and falls back to the slower Python solver.

The replay downloads pinned upstream sources. It checks the ternary packing, appends only the new TILES entries to Champagne’s original data, and reconstructs the numerical schedule. It then runs the original geometry check and the three arithmetic programs. No acceptance test has been weakened. See [replay.log](replay.log).

The trial numerator is 3258852541505000000000000000000 over 10³⁰. The expected SHA-256 of the hexadecimal total is `2dfed4f8e96b9b803a4e136287e98ae4fd64e695bf82a391d0a390eff61e3a75`. The minimum gain floor is 7145392916585728351050104 at scale 10³⁵, at ((113,1),(117,0)).

For historical six- and seven-part exploration, [search.py](search.py) accepts a lane number from 0 to 5, the maximum cut length (6 for the initial pass, then 7 with the initial packings installed), the path to the corresponding v14 trial60 directory (unmodified for the initial pass, then updated with the [previous packing installer](https://github.com/geekymode/shannon_capacity_graph_c7/tree/62783b64a2741be01d41cba3251cb2e8c4834a4c/matching-ternary/pack.py)) and an output directory. Run it from the patched upstream working directory used for arithmetic. The six lanes partition the tree and label pairs. The search is optional and solver choices can vary. Verification uses the supplied packings directly.

## Scope and attribution

The construction relies on Abdul-Hadi’s matching framework and Champagne’s nested substitutions, omissions, shared-list weights and schedule timing. The computations share mathematical assumptions. Neither an independent mathematical review nor end-to-end Lean verification is claimed. The earlier refit by Rethna Pulikkoonattu and Pavan Shivaram provided the starting weights. OpenAI Codex assisted with the packing formulation, numerical optimization, replay and documentation.
