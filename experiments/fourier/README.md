# Fourier modes and a matching certificate for the seven-cycle

The [51-round partial code](../c7-two-tree/) supersedes the matching threshold below. It uses products from this study in a different construction. See [the cosine calculation](../c7-two-tree/cosine.md) for the distinction between the exact rate of a finite code and Shannon capacity.

The finite checks passed for the provisional threshold

$$
\Theta(C_7)>\frac{3258852560175694000000000000000}{10^{30}}
=3.258852560175694.
$$

This raises [the combined Kamieth v2 and private-tree threshold](../kamieth-tree/) of 3.25885255925 by **0.000000000925694**. It depends on the global matching and asymptotic counting argument of [Champagne’s v14 trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). That implication still needs independent review. The [upper-bound investigation](upper.md) found a strict improvement in a relaxation at length four and [an obstruction to extending it asymptotically](hierarchy.md). Lovász’s asymptotic upper bound remains $3.317667207394095\ldots$.

![The old and new thresholds and the width-two changes in odd-only counts.](before-after.svg)

[Explore the 55 modes](atlas.html) · [Kernel comparison](#which-modes-does-the-kernel-discard) · [Verify the result](#verify-the-result) · [Upper-bound tests](upper.md) · [Three-point certificate](slices.md#what-a-common-triple-table-changes-at-length-four)

## Which information helps?

| Task | What worked here | Limitation |
|---|---|---|
| Align codes | Use the phase of the first or second harmonic, then check the shift with integers. | Both recovered every hit for one blocking test. |
| Find partners | Order the first two codes by lower power in the $(1,3,0,0,0)$ orbit within equal swap counts. | Keep a fallback. Changing the exchange size changed recall. |
| Extend 359 words to 367 | Cache the blocked words and count legal eight-word extensions directly. | These residual graphs are small. |
| Improve the matching objective | Change several occurrences together, check separation and refit the balances. | The Fourier comparisons do not isolate the cause of the gain. |

Graphviz 2.40.1 drew the [comparison](before-after.dot). It has no role in the search or proof. Run `neato -n2 -Tsvg before-after.dot -o before-after.svg` to redraw it.

## Equal-size seed codes

All words have five base-seven digits. Two words conflict if their differences are $0,\pm1$ in every position. A code is an independent set. Start with the original [atoms](../../matching-split-9a/plan.json) $B+H$, $B+V$ and $A+D+N$, where $+$ denotes disjoint union. Each has 367 words. The first two have the same component under single-word replacements. The third is in an aligned copy.

In the first component, 357 words are fixed. The 20 open words form five disjoint four-vertex paths. Each path offers three independent pairs. This gives $3^5=243$ full codes and 175 partial codes of size 359 formed by adding any legal pair. There are 38 and 28 distinct distance profiles, respectively. The [interactive chart](atlas.html) runs offline in a browser. It uses all codes, including the reference seeds.

For the indicator of $S$, use the unnormalized Fourier transform

$$
F_S(k)=\sum_{x\in S}e^{-2\pi i\, k\cdot x/7},\qquad
P_m(S)=\frac{1}{|S||m|}\sum_{k\in m}|F_S(k)|^2 .
$$

Here $m$ is an orbit under signed permutations. A label such as `13` omits zeros. There are 55 nonconstant orbits. Real indicators give conjugate pairs. A translation changes phase and preserves every power. The least eigenvalue of the cycle is $2\cos(6\pi/7)=-2\cos(\pi/7)$. This explains why that cosine enters the upper bound. The [total kernel energy](../tree-search/#does-the-cosine-suggest-a-lower-bound) is fixed for equal-size codes. The mode powers can vary.

### Recover all 55 powers from 19 representatives

The [cosine calculation](../c7-two-tree/cosine.md#where-the-cosine-helps) expresses an orbit sum as $a+bu+du^2$ with integer coefficients and $u=2\cos(\pi/7)$. Doubling every frequency cycles the absolute digits $1\to2\to3\to1$. The new sum has coefficients $(a+2b+3d,d,-b-d)$. The normalization stays the same because the orbit size is unchanged. Keep all three integers for each representative. One rounded real value loses the information needed for this step.

There are 18 cycles of three orbits and one fixed orbit, `123`. Its power is rational. Try **Next conjugate** in the [chart](atlas.html) to go from `13` to `12` to `23` and back. Only `12` in this cycle has positive weight in the cosine kernel.

[orbits.py](orbits.py) groups ordered word pairs by their sorted absolute differences modulo seven. We checked the integer transform directly for every combination of the 56 distance classes and 55 nonconstant orbits. All [22,990 normalized powers](orbits.log) for the 175 partial and 243 full codes agreed with the FFT within $10^{-9}$.

| Method for the 418 codes | Median CPU seconds |
|---|---:|
| FFT and inverse FFT for each code, including the distance profile | 0.6592 |
| Reuse the 357 common words and build 55 columns directly | 0.0387 |
| Reuse the common words and build 19 columns directly | 0.0312 |

Most of the saving came from reusing pair counts for the common words. The symmetry saved another 19% of the time in this batch, including table setup. This measures the cost of producing profiles and powers for this family. It gives no estimate of the speed of the full lower-bound search. Use `python3 orbits.py --time` with single-threaded BLAS to repeat the five timed passes after warmup.

### Alignments from complex phases

For each of the ten outer edges of the paths, mark the words in the intersection of the endpoints’ closed neighborhoods. Let $g$ be the sum of these ten marks. Test whether a transformed 357-word core misses all marked words. This is a local alignment test. A hit still needs matching and separation checks.

For each signed permutation of the core, take the one-dimensional Fourier transforms $X_j,Y_j$ of the core and $g$ marginals along axis $j$. Independently choose the shift $s$ minimizing $\Re(\overline{X_j(h)}Y_j(h)e^{2\pi i h s/7})$ on each axis. Test the resulting five-coordinate shift directly. [phase.py](phase.py) compares this shortcut with exhaustive integer bitsets and full Fourier cross-correlation.

| Method | Transformations checked | Passing transformations |
|---|---:|---:|
| Exhaustive integer masks | 64,538,880 | 40 |
| Full cross-correlation | 64,538,880 | 40 |
| First harmonic | 3,840 | 40 |
| Second harmonic | 3,840 | 40 |
| Third harmonic | 3,840 | 0 |
| Random tie break for translation-invariant magnitudes | 3,840 | 0 |

The 40 hits give eight distinct images, including the second core. The full FFT was within $2.13\times10^{-14}$ of integers. On this host, the first harmonic took 0.103 CPU seconds after setup, versus 1.69 seconds for exhaustive masks and 2.56 seconds for the full FFT. These timings apply to this family and test. The shortcut was checked retrospectively against the exhaustive results.

### Why extension and matching differ

For the 175 partial codes, Spearman correlations with the number of completions were $-0.9285$ for $P_3$ and $+0.9020$ for $P_{22222}$. The pair $\pm(2,-2,2,-2,2)$ held 93.92% of the pooled power in the latter orbit. Yet **only ten of the forty seeds with 108 completions had any compatible triple** at exchange size eight. The original $B$ had 108 completions and 16 compatible triples.

For distinct ordered full codes $U,V$ in the first component let $h=|U\setminus V|$. Take $X$ from all eight images, each with 243 completions. Reject a triple if any word of $X$ conflicts with a word in $U\setminus V$ and a word in $V\setminus U$. The surviving triples pass a necessary local condition. For the reference codes, 19 words of $X$ touch only the second difference and 26 touch only the first.

At $h=8$, 30 of 243 choices of $U$ had compatible triples. The reference $B+H$ had 8, with a maximum of 20. In the image containing $A+D+N$, 21 choices of $X$ had compatible triples and the reference had 50. Correlations with $P_{13}$ had opposite signs for these roles, $-0.4258$ and $+0.4626$. In 1,620 comparisons at equal numbers of one-word swaps, lower $P_{13}$ always ranked a compatible first code ahead of one with no partners. This result uses the family on which the rule was selected.

[matching.py](matching.py) takes ten codes per swap count, retaining all ties at the cutoff. Lower $P_{13}$ selects 51 candidates each for $U,V$. Higher $P_{13}$ selects 57 for $X$ per image.

| $h$ | Compatible / all triples | Screen only $U,V$ | Screen all three |
|---:|---:|---:|---:|
| 8 | 340 / 2,954,880 | 340 / 213,840 | 320 / 50,160 |
| 7 | 4,800 / 8,709,120 | 1,600 / 388,800 | 1,080 / 91,200 |
| 6 | 38,480 / 17,573,760 | 7,480 / 641,520 | 3,800 / 150,480 |

At eight exchanges the first screen retained every hit while skipping 92.76% of triples. The second kept all ten hits with the 19/26 split. No triple passed at nine or ten exchanges. The smaller exchange sizes show why the score is useful for ordering and unsafe as a general exclusion rule.

## Held-out extension tests

[validate.py](validate.py) samples a full code, drops $k$ fixed words and $8-k$ movable words, and counts every extension back to 367. Each set has 512 examples for each $k=1,\ldots,8$. We fit eight ridge regressions on 4,096 codes with seed 704367. Within each $k$, center log completion counts and the 55 powers by opening count, standardize the feature residuals and use a unit ridge penalty. Each test excludes every distance profile seen among the original partial codes, training data and earlier test examples. This removes translated and signed-permuted duplicates. The test codes still come from one family.

Compare only pairs with equal $k$, equal numbers of open words and different exact completion counts. A score tie earns half credit. No pair qualified for $k=8$. Comparisons share codes, so the totals are descriptive. The first two samples informed the choice of controls. The final sample checked the frozen rules.

| Ranking rule | 704368 | 704370 | 704371 |
|---|---:|---:|---:|
| Comparisons | 126,683 | 132,281 | 130,071 |
| Higher $P_{22222}$ | 73.85% | 75.30% | 74.10% |
| Fitted orbit powers | 83.82% | 83.34% | 82.61% |
| Fewer conflicts among open words | 98.10% | 98.16% | 97.79% |
| Conflicts, then fitted powers | 99.00% | 99.16% | 98.96% |
| Conflicts, then more legal triples of open words | 99.52% | 99.60% | 99.55% |
| Conflicts, then legal triples, then fitted powers | 99.56% | 99.61% | 99.62% |

On the final sample, 5,460 pairs also tied on the number of conflicts. Powers alone ranked 77.88% correctly among those ties. Legal triples ranked 91.92% correctly and using powers for remaining ties gave 93.44%. Here a legal triple is an independent three-subset of the open words. If there are $v$ open words, $e$ conflicts, degrees $d_i$ and $a$ triangles in the conflict graph, its count is $\binom v3-e(v-2)+\sum_i\binom{d_i}2-a$ by inclusion-exclusion. These triples are separate from the matching triples $(U,V,X)$.

For these small graphs the exact answer is cheap. On 512 additional examples the median of three passes took 0.375 ms per code for cached opening masks, graph statistics and exact completion counts. Computing just the 55 orbit powers took 0.419 ms. Rebuilding the blocked sets from scratch took 2.73 ms for openings alone. The timing sample used seed 716222 and 64 examples per $k$, with warmed caches and single-threaded BLAS. See [signatures.py](signatures.py) and the [fitted coefficients and raw counts](validation.json).

### Which modes does the kernel discard?

The cosine kernel assigns zero weight to any orbit containing frequency $3$ up to sign. This removes 35 of the 55 nonconstant orbits. [Exact arithmetic](exact_modes.py) in $\mathbb Q(\cos(\pi/7))$ verifies the $P_3$ and $P_{13}$ rankings. The [1,620 strict comparisons](exact_modes.log) and all 340 matching hits at eight exchanges survive without floating-point ranking. Both of these orbits have zero kernel weight.

We repeated the extension test on 4,096 new codes with seed 704372. We reused the same training sample and excluded profiles seen in all three earlier tests. The [comparison](visibility.py) fits the same regression separately to four groups. Each column uses the same 133,999 eligible pairs. Each pair has equal opening counts and equal $k$. The graph-first rule counts conflicts, then legal triples, then uses the fitted powers only to break remaining ties.

| Orbit powers used | Orbits | Powers alone | Graph first |
|---|---:|---:|---:|
| No frequency 3 | 20 | 78.038% | 99.647% |
| At least one frequency 3 | 35 | 81.273% | 99.672% |
| All of 1, 2 and 3 present | 10 | 70.490% | 99.590% |
| All nonconstant orbits | 55 | 82.981% | 99.684% |

Conflicts alone scored 98.062%. Adding legal triples gave 99.628%. The [raw results](visibility.log) support keeping all modes available for ranking. The groups have different sizes and correlated features, so this comparison does not establish that any single mode causes better completion. In this family, the practical order is to use phase to align codes, count local conflicts and triples, then use the powers to break ties.

## How the certificate changed

The two aligned seed components have 30 movable words in their union. Their conflict graph has five connected components of six words each. These small components give tractable groups of changes in the refinement graph. A leaf can occur in many products. Replacing it everywhere at once would lose choices, so the search distinguishes individual occurrences.

At one five-symbol position, two occurrences in the same root or in roots required to be separate must avoid each other if their remaining factors do not already separate them. Eliminate each choice that conflicts with a fixed word in its own occurrence or in one of these neighbors. Keep the two helper roots fixed. Add a binary variable for each remaining choice. Conflicting choices cannot be selected together. The approximate objective prices a change in total weight and a change in the subset that supplies only odd parity. In the figure, the latter is the odd-only count. The final test uses the actual balances and gain inequalities.

[edit.py](edit.py) replays the first position of the two-factor products. It reads the original words and products from the tracked plan and the two helper products, separation obligations, local parity data and price estimates from [local.json](local.json). Two groups each change 15 occurrences and each contribute about $24.7574\times10^{-12}$ to the estimated rate. The other three groups have zero estimated gain. The example uses a five-second limit per group and verifies the selected words with integer neighborhoods.

### First trial on the 996-node graph

The initial search on [the private-tree certificate](../tree-search/) stopped after three passes. Each row is a cumulative first-order estimate relative to the previous private-tree certificate. The last column is in units of $10^{-12}$.

| Pass | Candidate changes | Estimated increase |
|---|---|---:|
| 1 | Reassign groups of six words jointly across occurrences. | 731.438 |
| 2 | Split small sibling factors by parity and preserve the word count per occurrence. | 994.688 |
| 3 | Also try splitting small factors by the phase of $(2,-2,2,-2,2)$. | 1,057.960 |

The first pass used up to 20 seconds per subproblem. Later passes used up to 12 seconds. In six comparisons on the last position at widths two through seven, shuffling the phase labels within each leaf while keeping bin sizes fixed gave the same estimated gain. There is no evidence from that control that the phase split itself raised the threshold. Widths three and four accounted for about 54% of the final first-order estimate.

After solving again for the balance vectors, the new graph with the earlier probabilities gave a numerical estimate of $3.258852546672648$. Changing only the probabilities and balances on the old graph gave $3.258852545617475$. Both are numerical controls. The first trial passed the finite checks at $3.258852546675572$, an increase of $1.060922 \times 10^{-9}$ over $3.25885254561465$. Most of that gain came from the coordinated edits.

### Combining the first trial with the newer graph

The [newer baseline](../kamieth-tree/) introduced at `8b754a5` already exceeded the first trial. It kept the original 996 nodes and added 274, changing the public X root at widths six through nine. Keeping those X roots and replacing the other roots wholesale failed separation at every one of these widths. At widths two through five the edits transferred directly.

We tried three levels of detail. First, we tested compatible combinations of whole roots. Next we separated products into their immediate alternatives. Finally we split each factor one level further. To combine two partitions at a fixed width, put the pieces from each trial on opposite sides of a bipartite graph. Join two pieces when their roots coincide or require separation and neither factor separates them. Each side is already internally compatible. Price each piece by its estimated contribution to the rate at the old balances. For the last cut, a price in units of $10^{-12}$ was multiplied by $10^8$, rounded and increased by one to give an integer capacity. A minimum weighted vertex cover removes conflicts at minimum estimated cost. The complementary independent set gives the pieces to keep.

The table shows the last cut at each width. Entries in the middle columns count pieces used out of pieces available. Estimated changes are relative to the newer baseline in units of $10^{-12}$. They do not include the final refit.

| Width | Newer baseline | First trial | Conflicts | Estimated change |
|---|---:|---:|---:|---:|
| 6 | 1,848 / 2,616 | 2,529 / 11,668 | 69,706 | 83.263 |
| 7 | 8,522 / 12,778 | 4,760 / 17,491 | 248,383 | 15.709 |
| 8 | 31,767 / 42,594 | 20,019 / 75,511 | 1,676,647 | 25.224 |
| 9 | 37,412 / 46,275 | 9,552 / 54,156 | 1,732,760 | 0.983 |

At width six the coarser split gained only $6.707 \times 10^{-12}$ in the same estimate. With fixed menu probabilities, transferring only widths two through five gave a numerical threshold of $3.258852560047785$. After all four cuts the estimate reached $3.258852560172964$. The final checked threshold also includes the refitted probabilities. Only the final number has been checked on this combined graph.

[apply.py](apply.py) applies the [graph changes](graph.json) and [schedule](weights.json) to the reconstructed baseline. After recombining products, the change adds 4,989 nodes and 500 named leaf sets. The 6,259-node graph requires 211,585 internal separation tests and 207 root-edge checks. The refit changes 77 ordinary weights in 16 menus, 57 variant weights and both 72-entry balance vectors. The seed atoms, private trees, covers and 46 mode masses stay fixed. Three reader files get the new input digest. Their verification logic stays fixed.

### An example from the width-six cut

![Four original products and the five selected alternatives, with all nine conflicts.](cut.svg)

Each box represents two factors after a common four-factor prefix in root H. The [example checker](cut.py) reconstructs the nine conflicts in the [diagram](cut.dot) and tries all 512 subsets. Only the two complete columns reach 2,025 suffixes. They share 2,017. Four of the eight replacements switch from odd-only to even-only, and the other four allow both parities before and after.

Why does this help? The common prefix has 105,415,968 odd-only words and 36,496,608 even-only words. An even-only suffix preserves the prefix parity. An odd-only suffix reverses it. The number of odd-only products therefore rises by $4(105{,}415{,}968-36{,}496{,}608)=275{,}677{,}440$ with no change in total size. This counts products in one component. The threshold depends on the entire construction and the schedule.

## Verify the result

Run from the repository root.

~~~sh
sh experiments/fourier/replay.sh
~~~

Use Python 3.11+, NumPy, SciPy, Git, curl, tar, shasum, a C11 compiler, elan and Lean 4.36.0. Keep assertions enabled. The default replay fetches pinned inputs and uses a temporary directory. For an offline replay, pass a local [Kamieth checkout](https://github.com/brainsandmolecules/shannon-c7-9a/tree/32e990195b273c6f06d80fec1907b44c5afac74e) and a `file:///` URL to the directory containing the pinned [archive and search script](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching). The replay verifies the saved construction. It does not rerun the time-limited search or the numerical optimizer.

The [verification log](replay.log) records a complete replay on the pinned inputs. It lists 44 covers on 25 trees, 190,146 product words and 500,141 legal cells. The original geometry checker tested all 59 variants, 261 custom lists and 56,215 pair comparisons. The schedule reader, mode audit and block expansion agreed on the digest of the total.

~~~text
4edf6486ab15d3447a71fdb5eb3407fa7031e8cbb49189e49665af2cf93e3a11
~~~

All 72 balance equalities held. The minimum of 1,045 gain floors was **157411389970029364216382** at `((14, 1), (104, 1))`, above $10^{23}$. The block expansion also checked the finite endpoints and 21 direct inequalities. The [Lean generator](../../matching-ten-rate/Lean/) checks the exported covers and arithmetic. Coverage and balance use `native_decide`. The gain margin check uses kernel reduction. The [comparison with the previous numerator](Improved.lean) depends on no axioms. These checks assume the supplied geometry and signature tables. They do not formalize the global matching or the upper-bound arguments.

To check the refitted probabilities with the pinned Mathlib dependencies, run the following command. An optional local Kamieth repository can follow `--front`.

~~~sh
sh experiments/fourier/replay.sh --front
~~~

[check_front.sh](check_front.sh) generates temporary Lean modules with the new schedule, the original [menu proof](../../C7Lean/Seven/Front.lean) and the [conditional theorem](../../C7Lean/Seven/FrontLayer.lean) specialized to the new rate. It checks 893 ordinary rows and 59 variants across 107 menus.

The numerical replay also regenerates the row manifest. It compares the export of 43 paired queries, 24 local classes and 46 mode records with [CoupledData.lean](../../C7Lean/Seven/CoupledData.lean). The manifest and catalog stay byte-identical to the combined trial. The schedule and graph have new digest pins. The Lean replay checks the [coupled reservations](../../C7Lean/Coupled.md) with the refitted menus. The [abridged log](front.log) includes the axiom reports and the kernel replay. The script leaves the earlier Lean files intact. The [global proof guide](../../C7Lean/GlobalMatching.md) describes the outstanding hypotheses on the proposal tree, separation and weight estimates.

The studies can be rerun independently without downloading any inputs.

~~~sh
cd experiments/fourier
python3 phase.py --full
python3 matching.py
python3 exact_modes.py
python3 orbits.py
python3 validate.py --output /tmp/c7-validation.json
python3 visibility.py
python3 edit.py
python3 cut.py
python3 check_blocks.py
python3 check_triples.py
python3 check_hierarchy.py
python3 check_fourth.py
python3 check_upper.py
~~~

The study used Python 3.11.4, NumPy 1.25.2 and SciPy 1.11.2. Only `edit.py` needs OR-Tools, tested with 9.10.4067. The four integer upper-bound checkers use only the standard library. The final script tests numerical examples for the proposed Schatten argument.

This experiment builds on Nazeeh Abdul-Hadi’s matching framework, Jason Champagne’s v14 construction, Felix Kamieth’s v2 refinements and the ternary covers and earlier refinements by Rethna Pulikkoonattu and Pavan Shivaram. OpenAI Codex assisted with the search, analysis, checks and documentation.
