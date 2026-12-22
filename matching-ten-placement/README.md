# Ten-part covers with revised private trees for the seven-cycle

**Rethna Pulikkoonattu and Pavan Shivaram**

Our provisional lower bound is

$$
\Theta(C_7)>\frac{3258852543814227000000000000000}{10^{30}}=3.258852543814227.
$$

We combined the [ten-part covers](../matching-ten-rate/) with the [private tree assignments](../matching-ternary-placement/) and solved for a new schedule. The matching and asymptotic counting arguments inherited from [Jason Champagne’s v14 trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14) still require independent review.

## Comparing the four schedules

| Covers | Private tree assignments | Exact trial |
|---|---|---:|
| Up to nine parts | Original | [3.2588525431500921](../matching-ternary-rate/) |
| Up to nine parts | Revised | [3.258852543473617](../matching-ternary-placement/) |
| Up to ten parts | Original | [3.2588525434921625](../matching-ten-rate/) |
| Up to ten parts | Revised | **3.258852543814227** |

The increase over the previous ten-part trial is $3.220645 \times 10^{-10}$. These are achieved thresholds for four fitted schedules. Adding the two separate improvements to the first row would overestimate the last row by $1.4604 \times 10^{-12}$. The calculation below checks the combined schedule directly.

## How the constructions interact

Each private factor is represented by a binary product tree. A cut exposes $m$ subtrees, and a product word specifies a box in their ternary state space. At a fork, a neutral right child preserves the left class. A neutral left child exchanges the two nonneutral right classes. Two nonneutral children give the neutral class. For either target, removing one forbidden root class leaves

$$
L_m=\frac{3^{m+1}+(-1)^m}{4}
$$

legal cells. The [41 covers](../matching-ten-rate/packings.json) on 22 trees contain 153,556 words. The covers partition 406,646 legal cells across the lists, including $7\cdot44{,}287$ cells in the seven width-ten covers.

Placement determines **where those factors are used**. For example, paired request 7 changes from $(2,7,29,21)$ to $(2,7,29,23)$. Its fourth coordinate now uses tree 23. The same 28 product words must satisfy the separation tests with the new factor. The corresponding changes in the two ordinary policies and seven paired requests use the following zero-based indices.

| Request | Original factors | Revised factors |
|---|---|---|
| Policy 40 | 20, 22, 3, 21 | 27, 24, 3, 21 |
| Policy 42 | 19, 22, 4, 21 | 27, 22, 4, 21 |
| Pair 7 | 2, 7, 29, 21 | 2, 7, 29, 23 |
| Pairs 13 and 27 | 3, 6, 24, 21 | 3, 6, 29, 21 |
| Pair 32 | 6, 8, 2, 25 | 6, 8, 2, 23 |
| Pairs 33 and 39 | 6, 9, 2, 25 | 6, 9, 2, 23 |
| Pair 40 | 7, 9, 1, 25 | 7, 9, 1, 23 |

All seven lists retain their 196 product words. The [placement map](../matching-ternary-placement/placements.svg) shows the shared assignments. The replay checks separation with the revised factors, including 59 variants and 257 custom lists.

## Numerical search and exact check

Starting from the placement schedule, we recomputed the private-factor weights using the ten-part packings. We estimated the equilibrium rate by secant iteration and optimized the ordinary, variant and paired-mode probabilities with L-BFGS-B. Two passes gave the same floating-point root to the displayed precision, about 3.25885254381424. We rounded the mixture to integer weights with policy budgets of $10^{42}$, kept the fixed offers, and tested a rational trial below that estimate.

The [weights](weights.json) and [refit](refit.py) specify the final trial. The minimum of 1,045 gain floors at scale $10^{35}$ is $112273072661979981941229>10^{23}$, attained at `((110, 1), (110, 1))`. The three computations agree on the SHA-256 digest of the hexadecimal total.

```text
0799dcd2fc5a38eae13b437f02727945ca85602d22f7e5c7155cce881b38ba3f
```

## Reproduce

From the repository root, run

```sh
sh matching-ten-placement/replay.sh
```

Use Python 3.11 or newer, NumPy, SciPy, Git, curl, tar, shasum, a C11 compiler and elan with Lean 4.36.0. Leave assertions enabled. The optional gmpy2 package speeds up the integer solve. Pass a local clone of [c7-matching-9a](https://github.com/champagnej/c7-matching-9a) as the first argument to reuse it. The script fetches the pinned matching inputs over the network.

The [replay](replay.sh) installs the ten-part covers, applies the [seven placement changes](../matching-ternary-placement/refit.py) and checks the intermediate schedule digest before the numerical refit. The three readers use the new base digest. The original geometry checker runs on a separate copy. The arithmetic readers use [indexed separation tests](../matching-ten-rate/bitcheck.py) by default. Set `DIRECT=1` to keep the quadratic pair loops.

The [replay log](replay.log) records geometry, two arithmetic checks, an independent expansion and Lean verification. The [Lean generator](../matching-ten-rate/Lean/generate.py) checks the cover formula, disjointness, coverage, 72 balances and 1,045 gain floors. [Improved.lean](Improved.lean) is appended to the generated file to compare the new numerator with the previous ten-part numerator. Coverage and balance use compiled native decisions. The strict margin test uses kernel reduction. Python and C reconstruct the graph and signature tables. The finite Lean checks leave the global matching and capacity argument outside the formalization.

Google Antigravity assisted with the packing search and numerical optimization tools. OpenAI Codex assisted with combining the constructions, refitting the schedule, verification, Lean replay and documentation.
