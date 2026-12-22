# Faster search for the seven-cycle lower bound

A search over private product trees gives the provisional result

$$
\Theta(C_7) > \frac{3258852545614650000000000000000}{10^{30}}
= 3.25885254561465.
$$

This is an increase of **$1.472561\times10^{-9}$** over [the 996-node construction at `a272b01`](../../matching-ten-graph/). The result is conditional on the matching and asymptotic counting argument in [Champagne’s v14 trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). The finite checks passed. The global argument still needs independent review.

## Where to spend search time

The largest gains in the recent sequence came from changing the choices available to the optimizer. For example, [the v13 construction](https://github.com/champagnej/c7-matching-9a/blob/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v13/README.md) gained $113.65953\times10^{-9}$ from substitutions in 14 lists. The next probability refit gained $0.07082\times10^{-9}$. The table below uses successive local trials. Each gain includes the refit done for that trial. The order matters.

| Change | Checked threshold | Gain in billionths |
|---|---:|---:|
| [Nine-part covers](../../matching-ternary-rate/) | 3.2588525431500921 | |
| [Ten-part covers](../../matching-ten-rate/) | 3.2588525434921625 | 0.3420704 |
| [Reassign seven lists](../../matching-ten-placement/) | 3.258852543814227 | 0.3220645 |
| [Combine refinements and refit](../../matching-ten-graph/first-trial.log) | 3.2588525441419 | 0.327673 |
| [Change only the trial numerator](../../matching-ten-graph/replay.log) | 3.258852544142089 | 0.000189 |
| [Reuse covers and choose trees per list](replay.log) | **3.25885254561465** | **1.472561** |

For the next search, price shared lists first. Try several tree choices together wherever a column affects more than one request. Recompute the balances after each accepted group. Keep the exact tests for the finalists. The local searches for a 368-word code at length five and the older paired exchanges address different constructions. Failure to find 368 leaves that question open.

## One tree can serve different purposes

![Before, 21 lists used tree 23. After, one takes a new pair, four switch terminal rule, and 16 keep the original tree.](routes.svg)

Tree 23 used 14 leaves and ended its two helper recursions with the labels Y and D. Tree 37 uses the same tree and ends with A and X. The list starting with 5 benefited most from changing both private factors together. Its new trees use 15 and 12 leaves. The diagram shows estimates for these five lists only. The [Graphviz source](routes.dot) renders with `neato -n2 -Tsvg routes.dot -o routes.svg`.

In total, [apply.py](apply.py) changes nine list assignments, affecting 26 ordinary choices in 23 policies and one paired request. It also changes the structure of private tree 20, keeping its eight leaves and its identifier. This affects 13 lists, including the first shared list. The 996-node graph, all custom product words, mode masses, variant masses and policy probabilities stay fixed. Only the trial numerator and the 72 entries of each balance vector $x,u$ change in [weights.json](weights.json).

Three additional X covers reuse the words of existing eight- and ten-part cuts on different subtrees. Their 36,608 words increase the audit from 41 to 44 covers. The new cuts undergo the full separation and coverage checks. A valid cover on one tree need not work on a different tree.

## Run the numerical screen

Run from the repository root with Python 3.11+ and NumPy.

```sh
python3 experiments/tree-search/screen.py
```

The [saved menu](menu.json) contains 383 profiles, including the 30 original identifiers in order, and 56 sets of row prices at the fitted baseline. Each profile gives a tree, a terminal rule and the X and Y weights. Each context gives the original list, a flag for a shared list, the original product words and their prices. The displayed profile indices are zero-based menu entries. The certificate assigns the winners to available tree identifiers.

| Menu entry | Assigned ID | Purpose |
|---:|---:|---|
| 69 | 20 | Rebuild the shared eight-leaf factor |
| 368 | 34 | New 15-leaf factor |
| 125 | 35 | New 12-leaf factor |
| 338 | 37 | Use tree 23 with AX |
| 47 | 38 | Use an existing six-leaf subtree |
| 319 | 39 | Use tree 21 with AX |

Entries 125 and 47 were scored without needing the helper labels J or K in their selected columns. Switching the terminal rule for those columns leaves the used weights unchanged. The verifiers check the assigned IDs directly.

### How the screen works

1. Evaluate the current schedule and compute how a small change in each request affects the total. The row price includes contributions from the public columns and all uses of the list. For a shared list, include its effect on the larger blocks that contain it.
2. Reuse a cover on a different cut by keeping its words and changing the subtrees. Cache the product of the tail weights for each first letter. Then a replacement in the first column requires a short dot product. Track the weights of B, X, J and K together because one can decrease when another improves.
3. Discard duplicate profiles and profiles dominated on all letters used in a column, subject to numerical tolerances. Include width in the comparison for the two shared lists. Mask assignments whose combined private width exceeds 40.
4. For a two-column search with fixed row prices $p_r$, compute $S_{ij}=\sum_r p_r A_{ir}B_{jr}$ as a single matrix product. For three columns, take the elementwise product of the first two sets of candidate rows before the last matrix multiplication. Check each winning score by direct summation.
5. Convert the score difference to an estimated change in rate using a local slope magnitude of 97.7488. Rebuild all affected tables, solve the 144 balance conditions, round the vectors to integers, then run the exact checks.

The search used three rounds. The first tested joint J and K packings on four trees. Sixteen smaller linear relaxations found no measurable improvement and four larger cases timed out. The second reused existing covers and scored 714,882 combinations across two terminal rules. The third scored **16,815,689 assignments** across the 56 contexts, including entries later masked for width. Ten estimates exceeded $10^{-15}$. The first two lists accounted for 88.2% of their sum.

The predicted increase was $1.473038019\times10^{-9}$. The checked increase was about 0.0324% smaller. This agreement is for one combined trial. The ranking is heuristic, with no optimality guarantee. The saved menu reproduces the third round. Generating the initial tree pool and fitting the balance vectors were separate exploratory steps. To extend the screen, append profiles with recomputed X and Y weights to a copy of the menu and pass that file as the argument to `screen.py`. Keep the first 30 entries in baseline order. Refresh the prices when changing the reference schedule.

### Timings

On the test host the third round took 0.73 seconds after setup in the discovery run. The packaged screen caches repeated column comparisons. A separate test on `(5,23,26)` scored the same 20,758 pairs with a Python loop and the matrix product. Median times were 49.8 ms and 0.0234 ms respectively using prepared arrays and one BLAS thread. Both chose entries 368 and 125. Run `python3 experiments/tree-search/test_screen.py` to repeat the comparison. The maximum absolute score difference was below $1.1\times10^{-17}$. These measurements exclude building the menu, refitting and certification.

The original Python primary check took 219 seconds. An extra check with a temporary GMP implementation of the same integer elimination took 55 seconds and returned an identical certificate. The standalone geometry check took 377 seconds. These timings are hardware dependent. The replay uses the upstream solver with gmpy2 when installed and falls back to the original Python solver.

## Verify the result

```sh
sh experiments/tree-search/replay.sh
```

Use Python 3.11+, NumPy, SciPy, a C11 compiler, Git, curl, tar, shasum, elan and Lean 4.36.0. Keep assertions enabled. The default run downloads pinned sources. For an offline run pass the path to a local Champagne checkout and a `file:///` URL for the directory holding the pinned `arxiv.tar.gz` and `search.py`. The script checks the archive, the raw search file and the patched search file by SHA-256. It runs in a temporary directory.

The [replay log](replay.log) records 44 covers on 25 trees, 190,164 product words and 500,141 legal cells. The standalone geometry checker tested 59 variants, 257 custom lists and 55,951 pair comparisons. The primary calculation, mode audit and block expansion agreed on the SHA-256 of the hexadecimal total.

```text
b9f9e23ac139763136bee7a56c8afc5e6a8406fd74cd2b261d969210e0725c33
```

The smallest of 1,045 gain floors was 489625956848397958449871 at `((3,1),(18,0))`, above $10^{23}$. The expansion checked 72 equalities, finite endpoints and 21 direct inequalities. The [Lean generator](../../matching-ten-rate/Lean/) checks the covers, balances, supplied arithmetic and strict margins. Coverage and balances use `native_decide`. The [new numerator comparison](Improved.lean) depends on no axioms. The programs share mathematical assumptions and inputs.

## Does the cosine suggest a lower bound?

Let $c=\cos(\pi/7)$ and $L=7c/(1+c)$. This is [Lovász’s upper bound](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf). Whether $\Theta(C_7)=L$ [remains open](https://teorth.github.io/optimizationproblems/constants/9a.html).

The seven-cycle adjacency matrix $A$ has eigenvalues $2\cos(2\pi k/7)$. Its least eigenvalue is $-2c$, so $K=I+A/(2c)$ is positive semidefinite. For a code of $M$ mutually distinguishable words of length $n$ with indicator vector $f$, distinct words have a zero factor in the kernel. Thus $f^\top K^{\otimes n}f=M$. The constant Fourier mode contributes $M^2/L^n$. The remaining contribution $M-M^2/L^n$ is nonnegative and identical for all valid codes with the same $M$ and $n$. That single spectral statistic cannot rank those codes.

No finite code attains $L$ exactly. The number $t=2c$ satisfies the irreducible cubic $t^3-t^2-2t+1=0$ by the seventh-root identity and the rational root test. Substituting the conjugate $2\cos(3\pi/7)$ into $7t/(2+t)$ gives a smaller positive conjugate of $L$. If $L^n$ were an integer for any positive $n$, the same power of the smaller conjugate would have to be that integer. This is impossible. A sequence of finite codes could still approach $L$.

This experiment builds on the matching framework of Nazeeh Abdul-Hadi, the v14 construction of Jason Champagne, and the ternary covers and combined refinement by Rethna Pulikkoonattu and Pavan Shivaram. OpenAI Codex assisted with the search, numerical refit, checks and documentation.
