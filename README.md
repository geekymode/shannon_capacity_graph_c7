# The Shannon capacity of the seven-cycle

How many messages can you send through a noisy channel if **even one possible decoding error is unacceptable**? With seven symbols arranged in a circle, suppose the receiver sees either the symbol you sent or its clockwise neighbor. One use can carry three perfectly distinguishable messages. Two uses can carry **ten**, beating the nine you get by repeating the best one-use strategy. How much better can longer blocks do?

That question leads to the Shannon capacity of the seven-cycle, $C_7$. Its exact value remains open. The [provisional lower bound](experiments/kamieth-tree-polish/) polishes six private ternary covers, upgrades two `AX` custom lists, refines the public `Y(w=6)` DAG, and refits the joint schedule on top of our [combined private-tree + Kamieth v2 trial](experiments/kamieth-tree/). The asymptotic matching argument still needs independent review. **László Lovász** proved the upper bound in 1979.

$$
\boxed{3.25885255932 < \Theta(C_7) \leq \frac{7\cos(\pi/7)}{1+\cos(\pi/7)} \approx 3.317667207394096}
$$

[Shannon and Lovász](#from-claude-shannon-to-lászló-lovász) · [Seven-cycle milestones](#seven-cycle-milestones) · [Our result](#the-result-in-this-repository) · [Run the verification](experiments/kamieth-tree-polish/#verification) · [Certificate and method](experiments/kamieth-tree-polish/) · [Current Lean checks](#what-lean-proves) · [Research documents](docs/2026-12-20/) · [Public tracker](https://teorth.github.io/optimizationproblems/constants/9a.html)

## From Claude Shannon to László Lovász

**1948 · How much information can a noisy channel carry?** In [*A Mathematical Theory of Communication*](https://web.mit.edu/6.441/spring05/reading/shannon1948.pdf), **Claude E. Shannon** showed that coding over long blocks can make the probability of error arbitrarily small at rates below channel capacity. A decoder may still be wrong on a sufficiently unlikely output.

**1956 · What if every possible output must decode correctly?** In [*The Zero Error Capacity of a Noisy Channel*](https://doi.org/10.1109/TIT.1956.1056798), **Shannon** turned this question into a graph problem. His pentagon example captures the surprise. One use of $C_5$ allows two messages. Two uses allow five: 00, 12, 24, 31 and 43. If two first symbols are adjacent, their second symbols differ by two modulo five. Thus every pair can be distinguished, giving $\Theta(C_5)\ge\sqrt{5}$. Could a longer block do better?

**1979 · A geometric answer.** In [*On the Shannon Capacity of a Graph*](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), **László Lovász** introduced the theta number $\vartheta(G)$. He proved that no block length can beat $\sqrt{5}$ for the pentagon. His method also gave the seven-cycle upper bound displayed above. [See how the proof works](#how-the-lovász-bound-works).

**1979 · A limit of the method.** [Willem H. Haemers](https://doi.org/10.1109/TIT.1979.1056027) used matrix rank to show that some graphs have capacity strictly below their Lovász number. For $C_7$ it remains open whether the two values coincide.

## From a channel to a graph

Label the inputs $0,1,\ldots,6$ and do arithmetic modulo seven. Sending 0 can produce 0 or 1. Sending 1 can produce 1 or 2. If the receiver sees 1, either input could have been sent. In contrast, sending 2 produces 2 or 3, so the receiver can always distinguish 0 from 2.

Draw a vertex for each input. Join **distinct** inputs by an edge whenever they share a possible output. This is the **confusability graph**. In this example the edges connect consecutive numbers, including 6 and 0, so the graph is a seven-cycle.

![Left, the seven-cycle with 0, 2 and 4 selected. Right, a seven-by-seven grid of two-symbol words with ten selected and the eight confusable neighbors of 00 shaded orange.](docs/seven-cycle.svg)

A collection of vertices with no edges between them is an **independent set**. Its largest possible size is the **independence number** $\alpha(G)$. On the left, the selected vertices $\{0,2,4\}$ work. Four would require at least four unselected vertices to separate them around the circle. Hence $\alpha(C_7)=3$.

## Ordinary channel capacity and zero-error capacity

Both quantities measure reliable communication. The difference is which errors the decoder may tolerate. For a discrete memoryless channel $W$ used without feedback, the two questions are as follows.

| | Ordinary Shannon capacity | Zero-error capacity |
|---|---|---|
| Reliability requirement | The probability of decoding error tends to zero as block length grows. | Every output that can occur must decode correctly for every codeword. |
| What matters | All transition probabilities $W(y\mid x)$ | Which inputs can produce a common output |
| Rate in bits per use | $C(W)=\max_{P_X} I(X;Y)$ | $C_0(W)=\log_2\Theta(G_W)$ |

Here $I(X;Y)$ is mutual information and $G_W$ is the confusability graph. Graph capacity $\Theta$ is a **growth factor**. Taking its base-two logarithm converts it to bits per channel use.

**Keep the graph fixed and change the noise.** In our example, let the clockwise shift have probability $p$ and the correct output probability $1-p$. For every $0<p<1$ the graph is still $C_7$. Ordinary capacity is $\log_2 7-h_2(p)$, where $h_2(p)=-p\log_2 p-(1-p)\log_2(1-p)$. The output entropy is at most $\log_2 7$ and uniform inputs attain it. The remaining uncertainty given the input is exactly $h_2(p)$.

| Shift probability | Ordinary capacity in bits per use | Zero-error capacity in bits per use |
|---|---:|---:|
| 50% | 1.8074 | $\log_2\Theta(C_7)$ |
| 1% | 2.7266 | $\log_2\Theta(C_7)$ |
| 0% | 2.8074 | $\log_2 7$ |

A rare shift is still possible. Only when its probability reaches zero do the confusability edges disappear.

### Which notes cover which question?

- **How small can the error probability become?** [Ankur Moitra’s MIT 18.200 lecture](https://ocw.mit.edu/courses/18-200-principles-of-discrete-applied-mathematics-spring-2024/mit18_200_s24_lec20.pdf#page=3) treats the binary symmetric channel and states the capacity formula $1-h_2(p)$. [Madhu Sudan’s MIT 6.895 *Essential Coding Theory*, Lecture 2](https://people.csail.mit.edu/madhu/FT04/scribe/lect02.pdf#page=1) (2004, notes by **Joungkeun Lim**) states the coding theorem and its converse in §2.1. Both are background for ordinary channel capacity.
- **What changes when errors are forbidden?** [Madhu Sudan’s Harvard CS 229r, Lecture 14, §5, pp. 2–3](https://people.seas.harvard.edu/~madhusudan/courses/Spring2019/scribe/plect14-3.pdf#page=2) (2019, notes by **Ben Chen**) briefly contrasts the two error criteria and connects zero-error communication to graph capacity. [Alec Sun’s preliminary notes](https://people.seas.harvard.edu/~madhusudan/courses/Spring2019/scribe/lect14-1.pdf#page=2) cover the same discussion.
- **Which way does the inequality go?** The Harvard §5 notes refer to lower bounds when discussing Lovász. For the direction of the theta inequality, use [László Lovász’s original paper](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf). It gives the **upper bound** $\Theta(G)\leq\vartheta(G)$. Explicit zero-error codes give lower bounds. For the original formulation, see [Claude Shannon’s 1956 paper](https://doi.org/10.1109/TIT.1956.1056798).

## Why two uses beat repetition

For independent uses of a memoryless channel, two distinct words are confusable exactly when their symbols are **equal or adjacent in every coordinate**. The graph on length-$n$ words with this adjacency rule is the **strong power** $G^{\boxtimes n}$. A single coordinate with distinct, nonadjacent symbols suffices to tell two words apart.

In the grid above, the row is the first symbol and the column is the second. A king can move one square in any direction, including diagonally, and both axes wrap around. The eight squares reachable from 00 in one move include 66. The ten selected squares form this code.

~~~text
00  02  14  20  22  34  41  46  53  65
~~~

For example, 02 and 14 have adjacent first symbols, but the second symbols 2 and 4 separate them. To see why ten is optimal, take any two consecutive rows. Their selected columns must all be distinct and pairwise nonadjacent, so together the rows contain at most three selections. Summing over seven consecutive row pairs counts every word twice. Thus $2M\le21$, giving $M\le10$.

## From finite codes to capacity

Write $M_n=\alpha(G^{\boxtimes n})$. Concatenating an $m$-use code and an $n$-use code gives $M_{m+n}\ge M_mM_n$. Applying Fekete’s lemma to $\log M_n$ yields

$$
\Theta(G)=\lim_{n\to\infty} M_n^{1/n}=\sup_{n\ge1} M_n^{1/n}.
$$

Every code with $M$ messages in $n$ uses proves $\Theta(G)\ge M^{1/n}$. For the grid, that gives $\sqrt{10}\approx3.1623$. A better construction at one length can improve the lower bound. An upper bound must control **every** length.

## Why seven is difficult

- **Finite search grows quickly.** The graph has $7^n$ vertices. At length five there are 16,807 words. At length ten there are 282,475,249. This makes even representing all pairs expensive.
- **The complexity claim needs care.** For arbitrary input graphs, deciding whether an independent set of size at least $k$ exists is NP-complete, and finding a maximum independent set is NP-hard. One way to see the connection is that cliques become independent sets in the complement graph. This general result alone proves no such hardness for the special family of powers of a fixed seven-cycle. It also gives no stopping rule for the supremum. See [Alexander R. Block’s UIC CS 505 lecture on NP-completeness](https://www.cs.uic.edu/~block/courses/cs505-spring2025/lecture-05.html).

## How the Lovász bound works

The **Lovász theta number** (also spelled *Lovasz theta*) is the optimum of a semidefinite program. Two properties explain its value for zero-error communication. It bounds the independence number from above and is multiplicative under strong products. Consequently, for every block length $n$,

$$
\alpha(G^{\boxtimes n})\le\vartheta(G^{\boxtimes n})=\vartheta(G)^n.
$$

Taking $n$th roots gives $\Theta(G)\le\vartheta(G)$. For odd cycles, [Corollary 5 of Lovász’s 1979 paper, p. 5](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5) gives the exact theta value

$$
\vartheta(C_m)=\frac{m\cos(\pi/m)}{1+\cos(\pi/m)}.
$$

| Cycle | Achievable rate | Lovász upper bound | What follows |
|---|---:|---:|---|
| Pentagon $C_5$ | $\sqrt{5}$ from Shannon’s five words | $\sqrt{5}$ | Exact capacity |
| Seven-cycle $C_7$ | $>3.25885255932$ from the provisional certificate | $\approx 3.317667207394096$ | The gap remains open |

<details>
<summary>Why a single geometric construction controls every block length</summary>

Let $A$ be the adjacency matrix of an odd cycle on $m$ vertices and set $c=\cos(\pi/m)$. The eigenvalues of $A$ are $2\cos(2\pi j/m)$ for $j=0,\ldots,m-1$. The smallest is $-2c$, so the matrix

$$
B=I+\frac{A}{2c}
$$

is positive semidefinite. It is therefore the Gram matrix of unit vectors $v_0,\ldots,v_{m-1}$. Two distinct nonadjacent vertices have inner product zero. In communication terms, distinguishable symbols get orthogonal vectors.

Let $h$ be the unit vector in the direction of $\sum_i v_i$. Every row of $B$ sums to $1+1/c$, so each squared projection is the same:

$$
\langle h,v_i\rangle^2=\frac{1+1/c}{m}.
$$

Represent a word by the tensor product of its symbol vectors. Any two codewords have a distinguishing coordinate, so their tensor products are orthogonal. For a code of size $M$, Bessel’s inequality applied to the unit vector $h^{\otimes n}$ gives

$$
M\left(\frac{1+1/c}{m}\right)^n\le 1.
$$

Taking roots yields $M^{1/n}\le mc/(1+c)$ for every $n$. This proves the upper bound directly. Proving that a code attains it is a separate question.

</details>

## Seven-cycle milestones

The numbers below compare different block lengths on the same scale. A code of size $M$ at length $n$ contributes $M^{1/n}$. For example, 108 words in four uses beat 343 words in five uses once we account for the length.

| Year | Researchers and construction | Lower bound on $\Theta(C_7)$ |
|---|---|---:|
| 1971 | Leonard D. Baumert, Robert J. McEliece, Eugene Rodemich, H. C. Rumsey Jr., Richard Stanley and Herbert Taylor, *A combinatorial packing problem*. Their packings include 33 words at length three and 343 at length five. | $343^{1/5}\approx3.214096$ |
| 2002 | Aleksander Vesel and Janez Žerovnik constructed 108 words at length four. | $108^{1/4}\approx3.223710$ |
| 2017 | K. Ashik Mathew and Patric R. J. Östergård used symmetry and stochastic search to find 350 words at length five. | $350^{1/5}\approx3.227109$ |
| 2018 preprint, 2019 journal | [Sven Polak and Alexander Schrijver](https://arxiv.org/abs/1808.07438) used circular graphs to reach 367 words at length five. | $367^{1/5}\approx3.257866$ |
| 2026 | [Nathaniel Itty, Christopher D. Rosin, Chase Carstensen and Daniel Reichman](https://arxiv.org/abs/2607.21517) constructed 134,753 words at length ten, beating $367^2=134{,}689$. | $134753^{1/10}\approx3.258021$ |
| 2026 | [Yu Gao](https://arxiv.org/abs/2607.27869) developed a recursive construction. [Pjotr Buys, Sven Polak and Jeroen Zuiddam](https://arxiv.org/abs/2607.29681) refined the approach and formalized their bounds in Lean. | $3.258805369885\ldots$ for the latter construction |

[Polak and Schrijver’s historical summary and bibliography](https://arxiv.org/pdf/1808.07438#page=2) document the earlier packings. The [constant 9a tracker](https://teorth.github.io/optimizationproblems/constants/9a.html) records the longer sequence of improvements and flags provisional claims.

### From finite packings to matching

[Mira’s marked-product construction](https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/combinatorics/shannon-capacity) reserves positions where one part of a code can use space in another. The challenge is to allocate that space while keeping every pair of messages distinguishable. [Nakul Tiruviluamala’s second certificate](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_9a_v2) reached $>3.2588494081150236$.

[Nazeeh Abdul-Hadi](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching) developed the matching construction used here. A block can offer positions to its children while requesting positions at its parent. His archived plan reached $>3.258852124626$. Our contribution is a refinement of that plan.

## The result in this repository

The ternary packing construction is joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

The [polished combined certificate](experiments/kamieth-tree-polish/) gives the provisional threshold **$3.25885255932$**, exactly $7.0 \times 10^{-11}$ above our [previous combined trial](experiments/kamieth-tree/) ($3.25885255925$) and $1.531349 \times 10^{-9}$ above [Felix Kamieth’s v2 threshold](https://github.com/teorth/optimizationproblems/pull/1403) ($3.258852557788651$). Building on the private-tree transfers and Kamieth v2 refinements, it improves six `m=10` private covers (`priv 34, 21, 23/37, 30, 26, 35`) via on-the-fly coordinate-slice LNS, upgrades `pol 48[0]` and `pol 45[0]` from tree 23 (`YD`) to tree 37 (`AX`), compresses public `Y(w=6)` into 24 additional DAG nodes (`1270 → 1294`), and refits the joint schedule weights and 72-entry balance vectors `x, u`.

The [replay](experiments/kamieth-tree-polish/replay.sh) verifies all six independent zero-float paths (`scope.py`, `audit.py`, `geometry.py`, `verify.py --slow`, `audit_modes.py`, `expand_modes.py`) with matching total SHA-256 `8a7bd35ec81096b76fbb8198788aa0f93eea8053ae09080ec7a952e225f8f8a3` and least relative gain floor `131065691717344980513086350` at scale $10^{35}$. The [Lean menu proof](C7Lean/Front.md), [coupled request proof](C7Lean/Coupled.md), and [end-to-end bridge modules](C7Lean/EndToEnd.md) specialize the conditional layer theorem to $3.25885255932$, prove ternary box soundness, non-asymptotic Stirling-to-entropy bounds, and multi-layer `CoupledTree` compilation to `Shannon.capacity C_7`, and pass independent `leanchecker -v` replay across all 22 modules with standard axioms only.

### Previous combined Kamieth v2 + private-tree certificate

The [combined certificate](experiments/kamieth-tree/) gives the provisional threshold $3.25885255925$, exactly $1.461349 \times 10^{-9}$ above [Felix Kamieth’s v2 threshold](https://github.com/teorth/optimizationproblems/pull/1403). We retain his public refinements and apply our private-tree choices to nine product lists. We then refit the balance vectors and mixture weights on this combined construction.

The [replay](experiments/kamieth-tree/replay.sh) checks 44 covers on 25 trees with 190,146 product words covering 500,141 legal cells. All 1,045 gain floors clear the required threshold. The [Lean menu proof](C7Lean/Front.md) verifies all 107 distributions and specializes the conditional theorem to this threshold. The [36-pool proof](C7Lean/Reservations.md) counts passing permutations for a fixed sequence of reservations and bounds the average over successive draws. The [coupled request proof](C7Lean/Coupled.md) constructs the reservation masks from selected requests and proves feasibility when the role totals agree. The [Lean proof guide](C7Lean/GlobalMatching.md) explains the remaining steps from the finite checks to an asymptotic code.

### Previous private-tree search

The [private-tree search certificate](experiments/tree-search/) gives the provisional lower bound $\Theta(C_7)>3.25885254561465$, an increase of $1.472561 \times 10^{-9}$ over the [996-node certificate](matching-ten-graph/). Reusing three additional X covers expands the audit to 44 covers on 25 trees (190,164 product words covering 500,141 legal cells). Nine list assignments change (affecting 26 ordinary choices in 23 policies and one paired request) alongside a rebuilt eight-leaf private tree 20, while keeping the 996-node graph, custom product words, mode masses, variant masses and policy probabilities fixed and refitting the trial numerator and the 72 entries of each balance vector $x,u$. The [replay](experiments/tree-search/replay.sh) checks the geometry, three arithmetic paths and finite Lean checks. The global matching argument still needs independent review.

![Before, 21 lists used tree 23. After, one takes a new pair, four switch terminal rule, and 16 keep the original tree.](experiments/tree-search/routes.svg)

### Combined 996-node refinement and placements

The [996-node certificate](matching-ten-graph/) gives the provisional lower bound $\Theta(C_7)>3.258852544142089$. It keeps the ten-part packing and seven revised list placements. The smaller factors of widths 3 through 9 now use roots from the [v8 graph](matching-v8-graph/), while widths 1 and 2 keep the trial 60 roots. After refitting the schedule and increasing the numerator, the threshold rises by $3.27862 \times 10^{-10}$. The [replay](matching-ten-graph/replay.sh) checks the graph and exact arithmetic. The global matching argument still needs independent review.

### Combining the placements with the ten-part covers

The [combined certificate](matching-ten-placement/) gives the provisional lower bound $\Theta(C_7)>3.258852543814227$. It places the ten-part covers on the revised private trees and refits the schedule. Seven lists change the factors used by two ordinary policies and seven paired requests. Their 196 product words stay fixed. The resulting threshold is $3.220645 \times 10^{-10}$ above the previous ten-part trial. The [replay](matching-ten-placement/replay.sh) checks the combined construction directly. The matching and scheduling assumptions still require independent review.

### Ten-part covers with the original tree assignments

The [ten-part certificate](matching-ten-rate/) gives the provisional lower bound $\Theta(C_7)>3.2588525434921625$. It changes eight covers on eight product trees relative to the [nine-part certificate](matching-ternary-rate/), while keeping the original private tree assignments from [Jason Champagne’s v14 trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). Seven cuts now have ten parts. Across 41 lists on 22 trees, 153,556 product words cover 406,646 legal cells exactly once. Refitting the schedule gives 3.258852543492. Increasing just the trial numerator adds $1.625 \times 10^{-13}$. The matching and scheduling assumptions still require independent review.

### Revised private tree assignments with nine-part covers

The [private tree certificate](matching-ternary-placement/) raises the provisional threshold from [3.2588525431500921](matching-ternary-rate/) to **3.258852543473617**, a gain of $3.235249 \times 10^{-10}$. Nine requests now use different private trees in seven product lists. The probability refit keeps all [41 ternary packings](matching-ternary/) unchanged. These packings use 69,351 product words to cover 180,289 legal cells on 22 trees. The construction builds on [Champagne v14](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14). Its mathematical assumptions still require independent review.

![Before and after the private tree changes. Two ordinary policies now use tree 27 and five paired requests now use tree 23.](matching-ternary-placement/placements.svg)

### Previous numerical refit

The numerical refit is joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

The [v14 refit](matching-v14-refit/) increases Champagne’s trial 60 threshold of 3.25885254044938 by $1.0762 \times 10^{-10}$. It keeps the same product geometry and request options. The schedule extension still needs mathematical review. The earlier Lean checks do not cover v14.

### Previous v8 results

The earlier graph result gave $\Theta(C_7)>3.25885216409935619$.

The [improved-graph certificate](matching-v8-graph/) raises the v8-rate threshold by $4.1966024 \times 10^{-10}$. It keeps Jason Champagne’s v8 schedule and changes the product graph and the 72 prices. The linked instructions reproduce the v8 graph result.

The preceding [rate certificate](matching-v8-rate/) raises Jason Champagne’s v8 threshold by $1.8095 \times 10^{-13}$ with the same geometry and schedule. The Lean checks below cover earlier certificates.

### Previous product-split construction

Joint work by **Rethna Pulikkoonattu and Pavan Shivaram**. The conditional product-split certificate gives the provisional lower bound $\Theta(C_7)>3.25885212735487616$. The increase over the preceding 42-tree certificate is exactly $21923810/10^{17}$. See the [plan and verification notes](matching-split-9a/) and the [preceding certificate](matching-lift-9a/).

### Earlier two-query construction

**Rethna Pulikkoonattu**, with [AI assistance](#ai-assistance). The earlier two-query plan reached **3.25885212577686563**. This raises the bound recorded in [merged PR #1319](https://github.com/teorth/optimizationproblems/pull/1319) by exactly **0.00000000011601573**.

The earlier plan keeps the 202-node construction and all 46 groups of coupled requests. In groups 35 and 43 we changed which component codes are combined in a joint request. We then reoptimized the ordinary policies and both parameter vectors. The [method notes](matching-split-9a/README.md) list both changes and explain how to check them.

All three local verification programs passed. The result depends on Abdul-Hadi’s matching theorem and awaits independent review.

### Reproduce the earlier product-split certificate

Run the following from the repository root with Python 3.11+, a C11 compiler, curl, tar and cmp.

```sh
./matching-split-9a/replay.sh
```

The script checks the pinned source archive’s SHA-256 digest, runs the original verifier on the [product-split plan](matching-split-9a/plan.json), compares the regenerated [certificate](matching-split-9a/proof.json) byte for byte and runs two more audits. See the [verification log](matching-split-9a/replay.log).

## What Lean proves

The [global matching proof and remaining hypotheses](C7Lean/GlobalMatching.md) explain how to count a uniform permutation with group constraints and spare places, how to average over shared schedule instructions, and how to pass from local extension estimates to a capacity bound. The [conditional theorem](C7Lean/Seven/LayerBound.lean) leaves three tasks for the concrete schedules. Construct the proposal tree, prove separation for compatible histories, and establish the weight estimates at its boundaries and each extension step. To check the six matching modules, run `sh C7Lean/check_matching.sh` with the pinned dependencies installed.

[RoleMatching.lean](matching-ternary/Lean/RoleMatching.lean) proves that if every request may use any supply of its type and each type has equal demand and supply, the number of labelled bijections is the product of the factorials of the type counts. Shared instructions impose further constraints. The [20-leaf experiment](matching-ternary/Twenty/) uses separate local weights and does not contribute to the rate.

The [Lean 4.36.0 checks](matching-ten-rate/Lean/) and [numerator comparison](experiments/kamieth-tree/Improved.lean) cover the increase over Kamieth’s v2 threshold, the admissible-cell formula, exact coverage and disjointness of all 44 exported lists, 72 balances and 1,045 gain floors. The coverage and balance checks use compiled Lean. The strict margin check uses kernel reduction. Python and C produce the geometry and signature tables. The global matching and counting implication remains conditional.

The [product-split checks](SplitLean/) cover the earlier 330-node graph and its arithmetic. No Lean proof here covers the v8 schedule. The original C7Lean project below concerns the [earlier two-query plan](matching-coupled-9a/). Its conditional theorem uses the earlier target.

The [Lean 4 supplement](C7Lean/) proves the five-use benchmark and checks parts of the earlier two-query construction. **The decimal bound above remains a computer-assisted result.**

| Scope | What was checked |
|---|---|
| Unconditional theorem | [Seven.Five.rate](C7Lean/Seven/Five.lean) proves $367^{1/5} \leq \Theta(C_7)$ by showing that each pair of the 367 words can be distinguished in at least one of five coordinates. |
| Components of the coupled plan | [Dag](C7Lean/Seven/Dag.lean) certifies 202 exported nodes and 207 specified root separations. [Balance](C7Lean/Seven/Balance.lean) checks 295 signatures, 36 balance equations and the gain floors using Lean’s kernel. |
| Conditional theorem | [Seven.of_matching_count](C7Lean/Seven/Result.lean) derives the two-query threshold assuming an expected-weight estimate for a family of separated partial codes. |

The open step in the formalization is to build those codes from the actual scheduling policies and prove that their multiplicities give the required estimate. The [proof guide](C7Lean/README.md) explains the calculation and the boundary between the Python extraction and Lean verification.

To reproduce the [Lean build and axiom report](C7Lean/verified.log), install [elan](https://github.com/leanprover/elan) and run the following from the repository root.

```sh
cd C7Lean
lake exe cache get
lake build
```

The build uses the checked-in Lean sources. To regenerate and compare the exported data separately, run `./C7Lean/check_exports.sh` from the repository root.

### Research documents

Read the [15-page survey](docs/2026-12-20/C7-survey.pdf) for an overview, the [technical paper](docs/2026-12-20/C7-paper.pdf) for the construction details, or the [slides](docs/2026-12-20/C7-talk.pdf) for a visual presentation. The [reading guide](docs/2026-12-20/) includes the LaTeX excerpts supplied with these drafts.

## Earlier result · matching-9a

The [previous certificate](matching-9a/) gives **3.2588521256608499**. It introduced a 19-word component, redirected 18 roots and retuned the numerical parameters. Run `./matching-9a/replay.sh` to reproduce that result separately.

## Earlier result · retune-9a

The earlier refinement gains 867/10^19 over Tir2026-9a-v2 by changing nine anchor
prices and nine left batch frequencies. It uses a separate construction and checker.

### Reproduce the earlier result

Requires Python 3.11 or later (standard library only), `curl` and `shasum`.

    cd retune-9a
    ./fetch_upstream.sh
    python3 -B -W error verify_c9a_v2.py   # upstream result, 3.2588494081150236
    python3 -B -W error check_gain.py      # this refinement, 3.2588494081150236867

`fetch_upstream.sh` downloads the upstream checker, layout, side data and seed data at pinned commits and
verifies their SHA-256 digests. Those files are not redistributed here. `check_gain.py` verifies the digest of the
upstream checker, confirms that `retuned.json` differs from the upstream layout only in `prices` and the
frequencies of `left`, substitutes the new target rate, and runs the full upstream verification, including its eight
negative controls. The expected output is in `gain.log` (unmarked surplus 13650433783502548392935064279 in units
of 10⁻⁴⁵). All acceptance tests use integer and rational arithmetic.

With the same parameters the checker rejects the next grid value 3.2588494081150236868, and the upstream parameters
are rejected at the new rate.

`probe.py` and `tune.py` (NumPy) regenerate the parameter proposal; they are not part of the proof.

### Dependencies of the earlier result

1. Mira's anchor-allocation proposition
   ([paper source](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/combinatorics/shannon-capacity/paper/paper.tex)).
   The inequalities tested by the checker were compared with the hypotheses of that proposition and agree.
   The proof of the proposition itself has not been independently refereed here.
2. The correctness of Nakul Tiruviluamala’s checker for the Tir2026-9a-v2 entry
   ([pinned source](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_9a_v2)),
   in particular its finite separation tests. This is the same dependency as the Tir2026-9a-v2 row of the
   [tracker page](https://teorth.github.io/optimizationproblems/constants/9a.html).

### Attribution for the earlier result

The baseline, its history and all prior contributions are recorded on the
[optimization constants tracker, constant 9a](https://teorth.github.io/optimizationproblems/constants/9a.html). The marked construction and its checker, layout, frame codes,
side books and seed data are the work of the contributors listed there; the upstream files are fetched from their
pinned public sources by `fetch_upstream.sh` and are not redistributed here.

## AI assistance

- **Google DeepMind Antigravity (Gemini)** assisted with the 10-core OTF LNS private-cover optimization, `AX` list upgrades, public `Y(w=6)` DAG refinement, constrained L-BFGS-B refitting, the four new Lean bridge modules (`TernarySoundness`, `StirlingBridge`, `AdaptiveCapacity`, `EndToEnd`), verification, and documentation for the `3.25885255932` trial.
- **OpenAI ChatGPT and Codex** assisted with combining the private-tree substitutions with Kamieth v2, numerical refitting, Lean matching/reservation/coupled-request formalization, replay and documentation.

- **OpenAI Codex** assisted with ternary packing, optimization, replay, Lean formalization and documentation.
- **OpenAI Codex** assisted with the v14 numerical refit, computational checks and documentation.

- OpenAI Codex assisted with policy optimization, decoupling, component refinement and replay for the paired substitution result, building on Felix Kamieth’s MIT-licensed certificate.

The findings in this repository were obtained with substantial help from AI systems, and this is part of the
record of every result reported here:

- **OpenAI Codex** integrated the Lean supplement, checked the build and regenerated exports, and prepared the proof and document guides.
- **OpenAI Codex** assisted with the coupled-query search, policy optimization, replay and documentation of the two-query result.
- **OpenAI Codex** assisted with the v8 rate search, exact checks and documentation.
- **Anthropic Claude** assisted with the v8 graph search, price refit, exact checks and documentation.
- For the previous matching certificate, **OpenAI Codex** searched for the modified component codes, retuned and tested the matching threshold, illustrated the introduction, ran the upstream checks, and prepared the replay script and documentation.
- For the earlier result, **OpenAI Codex** carried out the mathematical exploration, numerical tuning and programming that produced the
  retuned parameter file, and drafted the original notes.
- **Anthropic Claude** (Claude Code) independently replayed the earlier retuning certificate, compared the checker with the
  hypotheses of Mira's proposition, tested the sharpness of the bound, prepared the original repository, and investigated structural changes.

Rethna Pulikkoonattu directed the work. The new computational results
await independent review. Any later result added here will state which AI systems contributed to it.
