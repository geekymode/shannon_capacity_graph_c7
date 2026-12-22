# Ternary packing for the seven-cycle

The ternary packing construction is joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

**Provisional lower bound** $\Theta(C_7)>3.25885254315$. This result uses the scheduling and matching assumptions of [Jason Champagne’s trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). It is a computer-assisted result pending independent review.

| Reference | Threshold | Increase over that threshold |
|---|---:|---:|
| [Champagne v14](https://github.com/teorth/optimizationproblems/pull/1380) | 3.25885254044938 | 0.00000000270062 |
| [Pulikkoonattu–Shivaram numerical refit](https://github.com/teorth/optimizationproblems/pull/1382) | 3.258852540557 | 0.000000002593 |
| [Previous ten-part ternary certificate](https://github.com/geekymode/shannon_capacity_graph_c7/tree/27e64e528659833b886fddcc78f4ed2e969398ec/matching-ternary) | 3.25885254174 | 0.00000000141 |

## Sensitivity-guided nine-part covers

The [20-leaf study](Twenty/README.md) is a separate model experiment. Its local weights do not enter the claimed rate.

This update increases the threshold by 0.00000000141 over 3.25885254174 using cuts of length at most nine (eliminating the ten-part list while improving 16 covers across 12 trees via leaf dominance reduction, interior-point LP relaxation with reduced-cost variable fixing, exact binary/three-part lifting, and coordinate-slice large neighborhood search, followed by a joint geometric-programming schedule refit). The local geometry check, three integer calculations and finite Lean checks passed. Local calculations used a bitset implementation of the pair comparisons; the supplied replay.sh retains the upstream comparison and solver routines. The global matching implication remains conditional.

The updated replay also exports the signature tables and runs Lean 4.36.0. Install elan and use Python 3.11 or later. See [the Lean notes](Lean/README.md) for the finite claims and trust boundary. The global matching argument is still conditional.

The 41 lists on 22 trees (ten eight-part and eight nine-part covers, all at most nine parts) contain 69,351 product rows covering 180,289 legal cells. Run python3 audit.py packings.json for the finite check.

The previous certificate at revision 27e64e5 remains the comparison point pending review.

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

The numerator is 3258852543150000000000000000000 over 10³⁰. Primary total SHA-256 is 0a7f112ce6f4671b15571503c96a5ad010195045d88fa70c9b12d06c0f019360. Minimum gain floor is 1078178207291280154237496 at ((8,1),(115,0)).

For historical six- and seven-part exploration, [search.py](search.py) accepts a lane number from 0 to 5, the maximum cut length (6 for the initial pass, then 7 with the initial packings installed), the path to the corresponding v14 trial60 directory (unmodified for the initial pass, then updated with the [previous packing installer](https://github.com/geekymode/shannon_capacity_graph_c7/tree/62783b64a2741be01d41cba3251cb2e8c4834a4c/matching-ternary/pack.py)) and an output directory. Run it from the patched upstream working directory used for arithmetic. The six lanes partition the tree and label pairs. The search is optional and solver choices can vary. Verification uses the supplied packings directly.

## Scope and attribution

The construction relies on Abdul-Hadi’s matching framework and Champagne’s nested substitutions, omissions, shared-list weights and schedule timing. The computations share mathematical assumptions. Neither an independent mathematical review nor end-to-end Lean verification is claimed. The earlier refit by Rethna Pulikkoonattu and Pavan Shivaram provided the starting weights. AI coding assistants (OpenAI Codex for earlier revisions and Google Antigravity/Gemini for the sensitivity-guided nine-part optimization, geometric-programming refit, verification and documentation) assisted with the work.
