# Ternary packing for the seven-cycle

The ternary packing construction is joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

**Provisional lower bound** $\Theta(C_7)>3.258852541201$. This result uses the scheduling and matching assumptions of [Jason Champagne’s trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). It is a computer-assisted result pending independent review.

| Reference | Threshold | Increase over that threshold |
|---|---:|---:|
| [Champagne v14](https://github.com/teorth/optimizationproblems/pull/1380) | 3.25885254044938 | 0.00000000075162 |
| [Pulikkoonattu–Shivaram numerical refit](https://github.com/teorth/optimizationproblems/pull/1382) | 3.258852540557 | 0.000000000644 |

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

The [data](packings.json) specify 14 X and 22 Y packings on 22 trees, with 6,576 product words. Ten entries replace explicit v14 packings and 26 replace default products. All cuts have two through six parts. Reusing these substitutions inside larger products changes their weights, so we refit the numerical parameters and recompute the integer balance correction. The request menus, variant words, separator edits and shared-list indices stay fixed. The [earlier refit](../matching-v14-refit/) describes the numerical method. At the new trial rate the numerical score was approximately 1.000000000129 with only the X changes and 0.999999937073 with only the Y changes after rebalancing prices. These are diagnostics only.

## Reproduce

Run `sh replay.sh` here with Python 3.11+, NumPy, SciPy, a C11 compiler, Git, curl, tar, shasum and network access. Keep assertions enabled. The script uses gmpy2 if installed and falls back to the slower Python solver.

The replay downloads pinned upstream sources. It checks the ternary packing, appends only the new TILES entries to Champagne’s original data, and reconstructs the numerical schedule. It then runs the original geometry check and the three arithmetic programs. No acceptance test has been weakened. See [replay.log](replay.log).

The trial numerator is 3258852541201000000000000000000 over 10³⁰. The expected SHA-256 of the hexadecimal total is `6b725c3dc2745a7b3968fab2a499353766d1d50888638c06e035966858e0f83f`. The minimum gain floor is 13626301063784529384711765 at scale 10³⁵, at ((15,1),(8,0)).

For exploration, [search.py](search.py) accepts a lane number from 0 to 5, the maximum cut length (6 in this run), the path to an unmodified v14 trial60 directory and an output directory. Run it from the patched upstream working directory used for arithmetic. The six lanes partition the tree and label pairs. The search is optional and solver choices can vary. Verification uses the supplied packings directly.

## Scope and attribution

The construction relies on Abdul-Hadi’s matching framework and Champagne’s nested substitutions, omissions, shared-list weights and schedule timing. The computations share mathematical assumptions. Neither an independent mathematical review nor end-to-end Lean verification is claimed. The earlier refit by Rethna Pulikkoonattu and Pavan Shivaram provided the starting weights. OpenAI Codex assisted with the packing formulation, numerical optimization, replay and documentation.
