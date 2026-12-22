# Ten-part covers, private tree placements and a 996-node refinement

**Rethna Pulikkoonattu and Pavan Shivaram**

The provisional result for the seven-cycle is

$$
\Theta(C_7)>\frac{3258852544142089000000000000000}{10^{30}}=3.258852544142089.
$$

The three numerical computations agree. The step from the finite checks to a global family of separated partial words of sufficient weight remains conditional on the matching and counting argument.

## Construction

| Change | Checked trial | Increase over preceding row |
|---|---:|---:|
| [Ten-part covers](../matching-ten-rate/) | 3.2588525434921625 | |
| [Add seven revised list placements](../matching-ten-placement/) | 3.258852543814227 | 0.0000000003220645 |
| [Combine refinement tables and refit](first-trial.log) | 3.2588525441419 | 0.000000000327673 |
| [Increase only the trial numerator](replay.log) | **3.258852544142089** | 0.000000000000189 |

The [ten-part packings](../matching-ten-rate/packings.json) use 41 covers on 22 trees. Their 153,556 product words cover 406,646 legal cells across the lists. We keep the [placements](../matching-ternary-placement/refit.py) of two ordinary policies and seven paired requests. The new change concerns the graph of smaller factors used to test separation and compute row weights.

Each node of the refinement is an atomic code or a list of pairs of children. A pair stands for a Cartesian product. Each width has a table of root nodes indexed by labels. To combine the two graphs, [graph.py](graph.py) preserves nodes 0 through 339 of [Jason Champagne’s v14 trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14/trial60) and appends the [v8 refinement](../matching-v8-graph/graph.json), which has 72 atomic and 584 product nodes.

For every v8 child reference $j$ we use $j+340$ if $j\ge 0$ and retain $j$ if $j<0$. The negative values encode free intervals. We prefix the additional atom names with `v8_`. Widths 1 and 2 use the trial 60 roots. Widths 3 through 9 use the translated v8 roots. This preserves the original node indices used by the suffix construction. The replay checks 996 nodes and 207 root edges, then 1,050 nodes and 167 root edges after the auxiliary construction. It checks all 59 variants and 257 custom lists.

The new base has SHA-256 `299087f459ec069a2a9b8594d9ae519f853b6dfac0dcf1208ecf41e812f774d3`. The three readers are pinned to this input. Their arithmetic tests are unchanged.

## Rate and checks

The [weights](weights.json) specify the refitted prices, multipliers and probabilities. Holding these fixed, we raised the numerator by $189000000000000000$ at denominator $10^{30}$ and recomputed the integer solution. At scale $10^{35}$ the smallest gain floor changes from $2123468353144713428538930$ to $114082454108576660953088$. The latter occurs at `((110, 1), (110, 1))` and strictly exceeds $10^{23}$.

Run the following from the repository root with Python 3.11 or newer, NumPy, SciPy, a C11 compiler, Git, curl, tar, shasum, elan and Lean 4.36.0. The optional gmpy2 package accelerates the integer solve.

```sh
sh matching-ten-graph/replay.sh
```

The [script](replay.sh) downloads pinned inputs and rebuilds the graph, schedule and Lean tables in a temporary directory. The standalone geometry checker uses the original pair tests. The arithmetic readers use [indexed pair comparisons](../matching-ten-rate/bitcheck.py) by default. Set `DIRECT=1` to use the original quadratic loops throughout.

The primary calculation, independent mode audit and block expansion must give the same digest of the hexadecimal total.

```text
a10de90992ed786f4811bae6dabe922f8ba272405562882ebac8879ba8aa1655
```

The [Lean generator](../matching-ten-rate/Lean/generate.py) checks coverage, disjointness, the exported table arithmetic, 72 balances and 1,045 strict margins. The replay appends [Improved.lean](Improved.lean) to check the numerator against the first trial. The coverage and balance checks use compiled native decisions. The strict margins use kernel reduction. See the [complete replay log](replay.log) for the printed axiom dependencies. Python and C supply the graph and expanded tables. These finite checks do not establish the full Shannon capacity bound in Lean.

Google Antigravity assisted with the packing search, combined refinement and numerical fit. OpenAI Codex assisted with the placement experiment, graph reconstruction, rate increase, verification, Lean work and documentation.
