# The Shannon capacity of the seven-cycle

**Our best provisional lower bound and the Lovász upper bound**

$$
\small\boxed{3.25885888350982 < \Theta(C_7) < 3.3176672074}
$$

The [2,247-round certificate](experiments/c7-cascade/ocean_325885888350982/) improves the provisional lower bound by 0.00000000242638 over Dune (`3.25885888108344`) and 0.00000008005842 over Corona (`3.25885880345140`). Building on the four-sign iterated partial-code framework, it adds successive grouped public-factor replacements on three to seven blocks (`846,286` selections of options 1033–1073), competing public replacements and relay/width-8–10 projections (`352,307` selections of options 801–1032), and Estuary/Fjord/two-block slice edits (`11,295` selections of options 641–664), with every intermediate table checked via explicit public-cell and call-parity coverage. All 36 `SHA256SUMS` digests, all 42 structural tests, the exact $10^{50}$ integer check, and the 80-digit downward decimal check passed on independent offline replay (`terminal weight >= 1.00002500712438941`). Both arithmetic checks share the separation construction; independent third-party review and end-to-end formalization remain open.

**Previous certificate (3,256-round Dune)**

$$
\small\boxed{3.25885888108344 < \Theta(C_7) < 3.3176672074}
$$

The [3,256-round certificate](experiments/c7-cascade/dune_325885888108344/) improves the provisional lower bound by 0.00000000044833 over Reef (`3.25885888063511`) and 0.00000000251725 over 3,683-round Parity (`3.25885887856619`). The one-block tables change private triples assigned to paths or trees of public words (`7` selections). The integer and directed decimal checks share a separation construction. All 42 structural tests passed. Independent review and end-to-end formalization remain open.

**Previous certificate (1,732-round Reef)**

$$
\small\boxed{3.25885888063511 < \Theta(C_7) < 3.3176672074}
$$

The [1,732-round certificate](experiments/c7-cascade/reef_325885888063511/) improves the provisional lower bound by 0.00000000003000 over Ripple (`3.25885888060511`) and 0.00000000206892 over 3,683-round Parity (`3.25885887856619`). New exchanges change the private triples of public products over two to five blocks (`238` selections). The integer and directed decimal checks share a separation construction. All 42 structural tests passed. Independent review and end-to-end formalization remain open.

**Previous certificate (987-round Ripple)**

$$
\small\boxed{3.25885888060511 < \Theta(C_7) < 3.3176672074}
$$

The [987-round certificate](experiments/c7-cascade/ripple_325885888060511/) improves the provisional lower bound by 0.00000000133331 over Reflex (`3.25885887927180`) and 0.00000000203892 over 3,683-round Parity (`3.25885887856619`). The two-block prefix takes groups from both the initial and the reassigned products (`5,926` selections). The integer and directed decimal checks share a separation construction. All 42 structural tests passed. Independent review and end-to-end formalization remain open.

**Previous certificate (266-round Reflex)**

$$
\small\boxed{3.25885887927180 < \Theta(C_7) < 3.3176672074}
$$

The [266-round certificate](experiments/c7-cascade/reflex_325885887927180/) improves the provisional lower bound by 0.00000000070561 over Parity. Some one-block choices replace a pair of recursive calls with explicit public sets. The integer and directed decimal checks share a separation construction. All 42 structural tests passed. Independent review and end-to-end formalization remain open.

**Previous certificate (3,683-round Parity)**

$$
\small\boxed{3.25885887856619 < \Theta(C_7) < 3.3176672074}
$$

The [3,683-round certificate](experiments/c7-cascade/parity_325885887856619/) improves the provisional lower bound by 0.00000000001937 over Parity. It uses short chains with independent public leaf choices. The integer and directed decimal checks share a separation construction. All 42 structural tests passed. Independent review and end-to-end formalization remain open.

**Previous certificate (Parity)**

$$
\small\boxed{3.25885887854682 < \Theta(C_7) < 3.3176672074}
$$

The [831-round certificate](experiments/c7-cascade/parity_325885887854682/) improves the provisional lower bound by 0.00000000250798 over Initial. It uses short chains with independent public leaf choices. The integer and directed decimal checks share a separation construction. All 42 structural tests passed. Independent review and end-to-end formalization remain open.

**Previous certificate (Initial)**

$$
\small\boxed{3.25885887603884 < \Theta(C_7) < 3.3176672074}
$$

The [2,287-round certificate](experiments/c7-cascade/initial_325885887603884/) improves the provisional lower bound by 0.00000007258744 over Corona. It uses a separate assignment of private labels at the first public position. The integer and directed decimal checks share a separation construction. All 42 structural tests passed. Independent review and end-to-end formalization remain open.

**Previous certificate (Corona)**

$$
\small\boxed{3.25885880345140 < \Theta(C_7) < 3.3176672074}
$$

**Lower bound.** The [corona extension](experiments/c7-cascade/corona/) (483 rounds, 686 retained options across 170 active slots, terminal widths `[15, 18, 21]`) raises the provisional lower bound to **3.25885880345140** (`+5.1372 × 10⁻¹⁰` over [ascend_325885880293768](experiments/c7-cascade/ascend_325885880293768/) at `3.25885880293768`, `+1.097035 × 10⁻⁸` over [zenith](experiments/c7-cascade/zenith/) at `3.25885879248105`, `+2.3648997 × 10⁻⁷` over [surge](experiments/c7-cascade/surge/) at `3.25885856696143`, `+6.8212843 × 10⁻⁷` over [cascade](experiments/c7-cascade/cascade/) at `3.25885812132297`, `+7.8248664 × 10⁻⁷` over [c7-horizon](experiments/c7-horizon/horizon/) at `3.25885802096476`, `+1.1112445 × 10⁻⁶` over [VOID2026-9a-isolated](https://github.com/voidsolana/c7-isolated-groups/tree/da335c8264fdc8c6a2490181e4c622296610ffd6), `+1.1323546 × 10⁻⁶` over [Champagne2026-9a-sixty](https://github.com/champagnej/c7-matching-9a/tree/57c1bb18934af4b8b1a687f8e63d58e58edd6140/sixty), and `+1.2180553 × 10⁻⁶` over our [180-row Lean-formalized certificate](experiments/c7-retuned-180/) at **3.25885758539609**). Building through the full verified chain `cascade -> prism -> facet -> surge -> crest -> peak -> summit -> apex -> zenith -> ascend -> corona`, it combines VOID's globally isolated pair `{700, 11554}` (applied last as length-13 common prefixes), 30 private escapes, 30 public isolated words with dotted continuations, two-column public blocks (`d`), round-dependent reverse-mode Pontryagin option routing, **two additional valid 1-for-1 `public[0]` local leaf exchanges** (`8601 -> 6494`, `1321 -> 15685`), and **two-sided free-block completions** (`fill` for `+1`, `fill_neg` for `-1`). Three exact Python verifiers — integer scale `10^50` (`verify_corona.py integer`), 80-digit directed decimal (`verify_corona.py decimal`), and an independent clean-room verifier at scale `10^60` sharing **zero code** with the compiler (`clean_audit_corona.py`, 8/8 negative tamper controls rejected) — agree to **40 significant digits** (`diff = 5.49 × 10⁻⁴⁰`), alongside 18/18 unit tests and 2/2 ablation controls (`compare_corona.py`). The final conversion and witness-extraction lemmas build and pass `leanchecker -v` with standard axioms only ([proof/lean.log](experiments/c7-horizon/proof/lean.log)). Independent third-party review and a full end-to-end Lean formalization of the `cascade`–`corona` combinatorial extensions remain open.

An earlier threshold in this repository, **3.25885319782917**, is the [joint dual-arm optimization](experiments/dual-joint/) by Rethna Pulikkoonattu and Pavan Shivaram, conditional on the [remaining steps of the matching argument](experiments/dual-joint/#proof-scope).

**Upper bound.** [László Lovász](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5) proved $\Theta(C_7)\leq\vartheta(C_7)=\frac{7\cos(\pi/7)}{1+\cos(\pi/7)}$. The decimal above is rounded up.

For comparison, [G. Du’s 700-use construction](https://github.com/math-optimization-problems/c9a-shannon-capacity-c7/tree/9094aa7458e4204f431032444358efefb14e436b/lower-bound-lean) establishes $\Theta(C_7)\gt 3.258840794799$. The [public tracker](https://teorth.github.io/optimizationproblems/constants/9a.html) marks provisional results with an asterisk.

A sender has seven symbols, numbered 0 through 6. A noisy channel delivers either the symbol sent or the next one around the circle. After 6 comes 0. The receiver must recover the message **with zero error, whatever the channel does**.

One use of this channel can carry **three** messages. Choosing among those three symbols twice gives nine messages. By choosing pairs of symbols together, the sender can carry **ten messages in two uses**. How fast can the number of messages grow if the sender plans a whole block at once?

The best long-run growth factor per use is the **Shannon capacity of the seven-cycle graph**, written $\Theta(C_7)$. Its exact value is open.

**Tutorial** · [One use](#from-a-channel-to-a-graph) · [Two uses](#why-two-uses-beat-repetition) · [Capacity](#from-finite-codes-to-capacity) · [Information theory](#ordinary-channel-capacity-and-zero-error-capacity) · [Geometry](#packing-cubes-on-a-torus) · [Lovász’s bound](#how-the-lovász-bound-works) · [History](#from-claude-shannon-to-lászló-lovász)

**Research** · [Seven-cycle milestones](#seven-cycle-milestones) · [Our result](#the-result-in-this-repository) · [Certificate and method](experiments/c7-cascade/ocean_325885888350982/) · [Run the verification](experiments/c7-cascade/ocean_325885888350982/#replay) · [What Lean proves](#what-lean-proves) · [Research documents](docs/2026-12-20/)

## From a channel to a graph

Imagine that the receiver sees **1**. The sender might have sent 1 and the channel left it alone, or the sender might have sent 0 and the channel advanced it. If both 0 and 1 stand for messages, no decoder can always be right. The sender can prevent that ambiguity by agreeing with the receiver beforehand which symbols are allowed.

| Sent symbol | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| Possible outputs | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 4, 5 | 5, 6 | 6, 0 |

For example, assign messages A, B and C to inputs 0, 2 and 4. The receiver decodes 0 or 1 as A, 2 or 3 as B, and 4 or 5 as C. Output 6 cannot occur with this code. A fourth message would need two more outputs, and only one is free.

### The confusability graph

A finite channel has an input alphabet $\mathcal X$, an output alphabet $\mathcal Y$ and transition probabilities $W(y\mid x)$. For each input $x$, its **support** is the set of outputs it can produce,

$$
S(x)=\lbrace y\in\mathcal Y: W(y\mid x)>0\rbrace.
$$

The **confusability graph** $G_W=(V,E)$ has one vertex for each input, so $V=\mathcal X$. For distinct vertices $x,x'$, the edge rule is

$$
\lbrace x,x'\rbrace\in E \quad\Longleftrightarrow\quad S(x)\cap S(x')\ne\varnothing.
$$

An edge means a possible decoding conflict. The graph is undirected even though the noise moves clockwise. Both 6 and 0 can produce 0, so the edge between them closes the cycle. In symbols,

$$
\begin{aligned}
V(C_7)&=\mathbb Z/7\mathbb Z,\\
E(C_7)&=\bigl\lbrace \lbrace i,i+1\rbrace:i\in V(C_7)\bigr\rbrace.
\end{aligned}
$$

Here $\mathbb Z/7\mathbb Z$ means the seven labels with arithmetic wrapping around modulo seven. An **independent set** is a set of vertices containing no edge. The largest possible size of such a set is the **independence number** $\alpha(G)$. Our three messages give an independent set $\lbrace 0,2,4\rbrace$. Around a cycle each selected vertex needs an unselected successor, so four selections would need at least eight vertices. Thus $\alpha(C_7)=3$.

![The seven-cycle highlights inputs 0, 2 and 4. The grid highlights ten two-symbol inputs. Orange squares show the eight words confusable with 00, including 66 across the boundary.](docs/seven-cycle.svg)

## Why two uses beat repetition

The sender and receiver can agree on a list of allowed words, called a **codebook**. Each word represents one message. The sender chooses the entire word before transmission, with no feedback from the receiver.

Assume the channel is **memoryless**. Given the inputs, the noise acts independently on each use. For an input word $x=(x_1,\ldots,x_n)$, its possible output words form the Cartesian product

$$
S_n(x)=S(x_1)\times\cdots\times S(x_n).
$$

Two words are distinguishable with certainty if **at least one coordinate** has disjoint output sets. For example, the first symbols of `02` and `14` could both produce 1. Their second symbols produce either $\lbrace 2,3\rbrace$ or $\lbrace 4,5\rbrace$, so the receiver can always tell these words apart.

### A ten-message code you can decode by hand

Read the highlighted squares in the right panel as row first, column second. The following ten words form a codebook.

~~~text
00  02  14  20  22  34  41  46  53  65
~~~

The figure shows **inputs**. The table below shows **outputs**. Look up the first received symbol in the left column and the second across the top. The entry tells you which word was sent. A dot marks an output that cannot occur with this codebook.

| First ↓ / second → | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| **0** | 00 | 00 | 02 | 02 | · | 65 | 65 |
| **1** | 00 | 00 | 02 | 02 | 14 | 14 | · |
| **2** | 20 | 20 | 22 | 22 | 14 | 14 | · |
| **3** | 20 | 20 | 22 | 22 | 34 | 34 | · |
| **4** | 46 | 41 | 41 | · | 34 | 34 | 46 |
| **5** | 46 | 41 | 41 | 53 | 53 | · | 46 |
| **6** | · | · | · | 53 | 53 | 65 | 65 |

**Try decoding `50`.** The first input was 4 or 5. The second was 6 or 0. Of `46`, `40`, `56` and `50`, only `46` is in the codebook. Its four possible outputs occupy rows 4 and 5 and columns 6 and 0. The little square wraps across the edge of the table.

### Why an eleventh word cannot fit

Return to the **input** grid. Two words conflict if a chess king can move from one to the other in one step, including diagonally. Both axes wrap around, so `66` is a neighbor of `00`.

Take any two consecutive rows. All first symbols there are equal or adjacent. Every pair of chosen words in these rows must therefore be separated by its second symbol. At most three columns can be used, since $\alpha(C_7)=3$. There are seven consecutive row pairs, including rows 6 and 0. Each chosen word belongs to exactly two pairs. For $M$ chosen words,

$$
2M\leq 7\cdot3=21,\qquad M\leq 10.
$$

The codebook proves that ten is possible. The counting argument proves it is optimal. The same two tasks recur at every length. We need constructions that work and upper bounds that apply to all constructions.

## From finite codes to capacity

### The strong graph product

For graphs $G$ and $H$, the **strong product** $G\boxtimes H$ has vertices $(u,v)\in V(G)\times V(H)$. Two distinct pairs $(u,v)$ and $(u',v')$ are adjacent exactly when

- $u=u'$ or $u$ and $u'$ are adjacent in $G$, **and**
- $v=v'$ or $v$ and $v'$ are adjacent in $H$.

Repeating this construction gives the **strong power** $G^{\boxtimes n}$. Its vertices are words of length $n$. Two distinct words are adjacent when their symbols are equal or adjacent in **every** coordinate. This follows directly from the product formula for $S_n(x)$. A common output word exists precisely when a common output can be chosen in each coordinate.

For any finite graph $G$ with at least one vertex, no loops and no repeated edges, define

$$
M_n(G)=\alpha(G^{\boxtimes n}).
$$

For a channel with confusability graph $G$, this is exactly the maximum number of messages in a zero-error code of length $n$. We have just proved $M_1(C_7)=3$ and $M_2(C_7)=10$.

### Why take an nth root?

A block code with $M$ messages in $n$ uses has a **per-use growth factor** $M^{1/n}$. Repeat that code independently $k$ times and it carries $M^k$ messages in $nk$ uses. The root puts codes of different lengths on a common scale.

| Strategy | Uses | Messages | Growth factor per use | Bits per use |
|---|---:|---:|---:|---:|
| Choose one of 0, 2, 4 | 1 | 3 | 3 | 1.5850 |
| Make two independent choices | 2 | 9 | 3 | 1.5850 |
| Choose one of the ten words | 2 | 10 | $\sqrt{10}\approx3.1623$ | 1.6610 |
| Concatenate two ten-word blocks | 4 | 100 | $\sqrt{10}\approx3.1623$ | 1.6610 |

The gain comes from designing the symbols together. Concatenation preserves the gain at longer lengths.

### The Shannon capacity of a graph

The **Shannon capacity** of $G$ is the best per-use growth factor over all block lengths,

$$
\boxed{\begin{aligned}
\Theta(G)&=\sup_{n\geq 1}M_n(G)^{1/n}\\
&=\lim_{n\to\infty}M_n(G)^{1/n}.
\end{aligned}}
$$

The supremum is the least upper bound of all the finite-length values. It allows for the possibility that no one block length attains the answer.

**Why does the limit exist?** Concatenate each word of an optimal code of length $m$ with each word of an optimal code of length $n$. Distinct concatenations differ in at least one block, and that block already guarantees separation. Thus $M_{m+n}\geq M_mM_n$. Taking logarithms gives a superadditive sequence, so Fekete’s lemma gives the equality above.

<details>
<summary>A direct proof using only repeated blocks</summary>

Fix a block length $k$ and write $n=qk+r$ with $0\leq r\lt k$. Use $q$ independent copies of the best $k$-block code and pad the remaining $r$ positions with a fixed symbol. Then $M_n^{1/n}\geq M_k^{q/n}$.

As $n$ grows, $q/n$ approaches $1/k$. The limiting lower bound is therefore at least $M_k^{1/k}$ for every $k$. The supremum of those values bounds every term from above. The two bounds meet, even though successive roots need not increase at every step.

</details>

For $C_7$ the ten-word code already proves $\Theta(C_7)\geq\sqrt{10}$. An upper bound on $M_2$ settles only the two-use problem. An upper bound on capacity has to work for **every** block length.

## Ordinary channel capacity and zero-error capacity

In both settings a sender encodes one of $M$ messages into $n$ input symbols. A receiver observes the $n$ outputs and estimates the message. The rate is $R=(\log_2 M)/n$ **bits per channel use**. In both settings longer blocks let an encoder exploit structure across coordinates. For either guarantee, the capacity in bits per use is the supremum of achievable rates. The distinction lies in what counts as reliable decoding.

| | Ordinary Shannon capacity | Zero-error capacity |
|---|---|---|
| Reliability | The decoding error probability tends to zero as block length grows. | Every possible output of each codeword must decode correctly. |
| Channel information needed | The full transition probabilities | Which pairs of inputs share an output |
| Capacity in bits per use | $C(W)=\max_{P_X} I(X;Y)$ | $C_0(W)=\log_2\Theta(G_W)$ |

For a finite memoryless channel without feedback, $C_0(W)\leq C(W)$ because every zero-error code also satisfies the ordinary reliability criterion. The logarithm matters. A growth factor of 3 means three choices per use, or $\log_2 3\approx1.585$ bits per use.

### Where mutual information enters

For a random input $X$ and output $Y$, **entropy** measures uncertainty in bits. An outcome with probability $p$ carries $-\log_2 p$ bits of surprise. Entropy is the average surprise,

$$
H(Y)=-\sum_{y: P_Y(y)>0}P_Y(y)\log_2 P_Y(y).
$$

The conditional entropy $H(Y\mid X)$ averages the uncertainty in the output when the input is known. **Mutual information** measures how much observing one symbol tells us about the other,

$$
\begin{aligned}
I(X;Y)&=H(Y)-H(Y\mid X)\\
&=H(X)-H(X\mid Y).
\end{aligned}
$$

[Claude Shannon’s coding theorem](https://web.mit.edu/6.441/spring05/reading/shannon1948.pdf) gives an operational meaning to maximizing this number over input distributions $P_X$. At any rate below the maximum there are long block codes whose error probability tends to zero. At a higher rate the error probability cannot tend to zero.

### The same graph can describe different channels

Let the clockwise shift occur with probability $p$ independently on each use. Thus $Y=X+Z\bmod 7$, where $Z$ is independent of $X$, takes value 1 with probability $p$ and otherwise equals 0.

Given $X$, all the uncertainty in $Y$ comes from the binary choice $Z$. This contributes $h_2(p)=-p\log_2 p-(1-p)\log_2(1-p)$ bits, with $0\log_2 0=0$. The output entropy is at most $\log_2 7$. Choosing $X$ uniformly makes $Y$ uniform too, attaining that maximum. Consequently,

$$
C(W)=\log_2 7-h_2(p).
$$

| Probability of a clockwise shift | Ordinary capacity in bits per use | Zero-error capacity in bits per use |
|---|---:|---:|
| 50% | 1.8074 | $\log_2\Theta(C_7)$ |
| 1% | 2.7266 | $\log_2\Theta(C_7)$ |
| 0% | 2.8074 | $\log_2 7$ |

For every $0\lt p\lt 1$, even a sequence of $n$ consecutive shifts is possible. Its probability $p^n$ can be tiny, but a zero-error decoder must still handle it. The graph stays fixed throughout this range. At $p=0$ the channel copies every symbol. At $p=1$ it always advances, and the receiver can undo that shift. Both endpoints give seven distinguishable inputs.

There is an even sharper example. On a binary symmetric channel with a 1% crossover probability, **every** output word can arise from **every** input word. The graph is the complete graph $K_2$. Zero-error capacity is zero bits per use, while ordinary capacity is $1-h_2(0.01)\approx0.9192$ bits per use.

## Packing cubes on a torus

The decoder table suggests another way to attack the problem. Each input word claims a set of output cells. Two codewords can coexist precisely when their claimed cells are disjoint.

For $x\in(\mathbb Z/7\mathbb Z)^n$ the claimed set is

$$
B(x)=x+\lbrace 0,1\rbrace^n\pmod 7.
$$

For one use this is a pair of consecutive points. For two uses it is a $2\times2$ square of cells. For three uses it is a $2\times2\times2$ cube. Wrapping around in every coordinate makes the grid a **discrete torus**. The ten codewords claim 40 of the 49 output cells in the decoder table.

### A distance test for any proposed code

For representatives $a,b\in\lbrace 0,\ldots,6\rbrace$, let $\delta(a,b)=\min(\lvert a-b\rvert,7-\lvert a-b\rvert)$ be the shorter distance around the cycle. For words, take the largest coordinate distance,

$$
d_\infty(x,x')=\max_{1\leq i\leq n}\delta(x_i,x'_i).
$$

Two output boxes are disjoint exactly when $d_\infty(x,x')\geq 2$. Equivalently, the difference $x-x'$ must have some coordinate in $\lbrace 2,3,4,5\rbrace$ modulo seven. The usual Hamming distance only counts unequal coordinates. It misses the circular spacing. Words `00` and `66` differ in both positions and can both produce `00`.

<details>
<summary>Check the ten-word construction in plain Python</summary>

The first check tests all 45 pairs of inputs. The second builds the decoder by assigning each possible received word to its sender. A repeated key would exhibit an ambiguous output.

~~~python
from itertools import combinations, product

words = "00 02 14 20 22 34 41 46 53 65".split()
code = [tuple(map(int, word)) for word in words]

for x, y in combinations(code, 2):
    assert any((a - b) % 7 in {2, 3, 4, 5} for a, b in zip(x, y))

decoder = {}
for x in code:
    for noise in product((0, 1), repeat=len(x)):
        y = tuple((a + z) % 7 for a, z in zip(x, noise))
        assert y not in decoder
        decoder[y] = x

assert len(decoder) == 40
assert decoder[5, 0] == (4, 6)
~~~

</details>

### What counting alone can prove

Each box contains $2^n$ cells, and the torus has $7^n$ cells. Disjointness implies

$$
M_n(C_7)\cdot 2^n\leq 7^n,\qquad \Theta(C_7)\leq 7/2.
$$

At $p=1/2$ every one of a codeword’s $2^n$ outputs is equally likely. The counting bound in bits is $\log_2(7/2)=\log_2 7-1$, exactly the ordinary channel capacity in this case. Zero-error communication also has to respect the shapes and placement of these boxes.

At length two, counting cells alone permits up to 12 boxes. The row argument reduced that to ten. At every length the same issue arises. Having enough free cells does not guarantee that another box fits.

For an **even** cycle $C_{2k}$, choosing every other input partitions the outputs into $k$ disjoint pairs. Taking all products of these pairs fills the output grid at every length, so $\Theta(C_{2k})=k$ for $k\geq2$. For an odd cycle, alternating inputs leaves a gap. A central question is how efficiently a joint code can use the space left over in many dimensions.

## Why seven is difficult

The triangle has capacity 1 because every pair of inputs conflicts. Even cycles are settled by the packing argument. The pentagon has capacity $\sqrt5$, as we will see below. This makes $C_7$ the smallest cycle whose exact Shannon capacity remains open.

**The finite problem grows rapidly.** The graph $C_7^{\boxtimes n}$ has $7^n$ vertices. Every vertex has $3^n-1$ neighbors, since each coordinate of a confusable word can stay put or move one step in either direction, and we exclude the word itself. At length ten this gives 282,475,249 vertices with 59,048 neighbors each.

**Checking and finding a code are different tasks.** A proposed code with $M$ words can be checked in $O(nM^2)$ time by the distance test. Searching for a largest code requires ruling out every larger one. Rotations, reflections and permutations of coordinates preserve conflicts. Search algorithms can exploit these symmetries to avoid examining equivalent choices.

**Where NP-hardness enters.** Given an arbitrary graph $H$ and integer $k$, deciding whether $\alpha(H)\geq k$ is NP-complete. A proposed set is easy to check. To see the connection with the classical clique problem, form the complement graph by exchanging edges and nonedges between distinct vertices. A clique, a set in which every pair is adjacent, becomes an independent set of the same size. Finding a maximum independent set is NP-hard. See [Alexander R. Block’s lecture on NP-completeness](https://www.cs.uic.edu/~block/courses/cs505-spring2025/lecture-05.html) for the independent-set problem. This general hardness result does not settle the complexity of the special family $C_7^{\boxtimes n}$. Even exact answers for the first several powers would still leave the question of what happens at larger lengths.

## How the Lovász bound works

An upper bound needs a way to control words of **every** length. László Lovász found one by assigning vectors to symbols. The geometry here plays a different role from the output boxes. Boxes describe what the channel can produce. Vectors give a mathematical test that every code must pass.

### Orthogonality and a common direction

Give each vertex $i$ a unit vector $v_i$. Require $v_i$ and $v_j$ to be perpendicular whenever $i$ and $j$ are distinct **nonadjacent** vertices. This is an *orthonormal representation* in Lovász’s convention. Adjacent vertices have no prescribed inner product. The physical signals need no vector structure.

Now choose a unit vector $h$, called the **handle**. The squared projection $\langle h,v_i\rangle^2$ measures how much of the direction $h$ lies along $v_i$. Suppose every squared projection is at least $p\gt 0$.

- An independent set gives mutually perpendicular unit vectors. The sum of the squared projections of $h$ onto them is at most 1 by Bessel’s inequality. Thus an independent set of size $M$ satisfies $Mp\leq1$.
- For a word $x$, use the tensor product $v_{x_1}\otimes\cdots\otimes v_{x_n}$. The key fact is that the inner product of two such vectors is the **product** of the coordinate inner products. One distinguishing coordinate makes that product zero.
- Use $h^{\otimes n}$ as the new handle. Every squared projection is at least $p^n$, so an $n$-use code satisfies $Mp^n\leq1$. Taking roots gives $M^{1/n}\leq1/p$ for every $n$.

The **Lovász theta number** (also spelled *Lovasz theta*) is the smallest such upper bound,

$$
\vartheta(G)=\min_{\lbrace v_i\rbrace,h}\ \max_{i\in V(G)}
\frac{1}{\langle h,v_i\rangle^2}.
$$

The minimum ranges over the representations and handles just described. A zero projection gives an infinite reciprocal. Theta measures how well a common direction can project onto all the vectors under the orthogonality constraints. Its value can be nonintegral. Putting the one-use, asymptotic and geometric bounds together gives

$$
\alpha(G)\leq\Theta(G)\leq\vartheta(G).
$$

### Why the pentagon is solved

With five symbols and the same clockwise noise, consider the code $(i,2i\bmod5)$ for $i=0,\ldots,4$.

~~~text
00  12  24  31  43
~~~

If two first symbols are adjacent, the second symbols differ by two modulo five and separate the words. Otherwise the first symbols already do the job. This proves $\Theta(C_5)\geq\sqrt5$.

[Corollary 5 of Lovász’s 1979 paper](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5) gives the exact theta value for every odd cycle with $m\geq3$ vertices,

$$
\vartheta(C_m)=\frac{m\cos(\pi/m)}{1+\cos(\pi/m)}.
$$

For $m=5$ the expression is $\sqrt5$. The five-word code and the geometric bound meet. For $m=7$ the expression is about $3.3176672074$. The analogous seven words $(i,2i\bmod7)$ are still distinguishable, but even the nine words from two independent choices beat them. The ten-word code is optimal in two uses and still falls short of theta after taking the square root.

<details>
<summary>Derive the odd-cycle upper bound with a matrix</summary>

Let $A$ be the adjacency matrix of $C_m$ for odd $m$ and put $c=\cos(\pi/m)$. Each vertex has two neighbors. The circular Fourier modes give eigenvalues $2\cos(2\pi j/m)$ for $j=0,\ldots,m-1$. The smallest is $-2c$, so $B=I+A/(2c)$ is positive semidefinite. This means $B$ is a Gram matrix, with entries $B_{ij}=\langle v_i,v_j\rangle$ for some real vectors. Its diagonal entries are 1 and its entries at distinct nonadjacent pairs are zero. These vectors meet exactly the conditions we need.

Write $u=\sum_i v_i$ and $h=u/\lVert u\rVert$. Every row of $B$ sums to $1+1/c$, so $\langle u,v_i\rangle=1+1/c$ and $\lVert u\rVert^2=m(1+1/c)$. Consequently $\langle h,v_i\rangle^2=(1+1/c)/m$.

The projection argument gives $\Theta(C_m)\leq mc/(1+c)$. This construction suffices for the capacity upper bound. Lovász also proved optimality among theta representations.

</details>

<details>
<summary>How the semidefinite program encodes the graph</summary>

Equivalently, $\vartheta(G)$ is the maximum of $\sum_{i,j} X_{ij}$ over real symmetric matrices $X$ indexed by the vertices, subject to three constraints.

- $X\succeq0$ means the matrix is positive semidefinite.
- $\operatorname{tr}(X)=1$ means its diagonal entries sum to 1.
- $X_{ij}=0$ whenever $\lbrace i,j\rbrace\in E(G)$.

If $z$ is the zero-one indicator vector of an independent set of size $k\gt 0$, then $X=zz^\mathsf{T}/k$ is feasible with objective $k$. Allowing all feasible matrices gives an upper bound on $\alpha(G)$. In this maximization the zeros are on **edges**. The handle formulation above requires orthogonality on **nonedges**.

Theta is multiplicative under the strong product. This gives another way to see the all-length bound since $\alpha(G^{\boxtimes n})\leq\vartheta(G^{\boxtimes n})=\vartheta(G)^n$.

</details>

**Back to information theory.** In the equally likely stay-or-shift channel, ordinary capacity is $\log_2(7/2)\approx1.8074$ bits per use. The geometric argument gives $C_0(W)\leq\log_2\vartheta(C_7)\approx1.7302$ bits per use. We know that demanding zero error costs a positive rate here, even though we do not know its exact cost.

## From Claude Shannon to László Lovász

**1948 · Reliable communication.** In [*A Mathematical Theory of Communication*](https://web.mit.edu/6.441/spring05/reading/shannon1948.pdf), **Claude E. Shannon** explained how long blocks allow reliable communication over a noisy channel. The allowed error probability can be made arbitrarily small.

**1956 · Zero error.** In [*The Zero Error Capacity of a Noisy Channel*](https://homepages.cwi.nl/~schaffne/courses/infcom/2014/Shannon_zeroerror.pdf) ([DOI](https://doi.org/10.1109/TIT.1956.1056798)), **Shannon** asked how much could be transmitted with perfect certainty. His pentagon code showed that optimizing one symbol at a time can miss the best rate. The five-word construction gave a lower bound that stood without a matching proof of optimality for more than two decades.

**1979 · Geometry settles the pentagon.** In [*On the Shannon Capacity of a Graph*](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), **László Lovász** introduced the theta number, proved the pentagon result and established the odd-cycle formula. His vector method turns one finite geometric calculation into an upper bound valid for arbitrarily long words.

**1979 · A different upper bound.** [Willem H. Haemers](https://doi.org/10.1109/TIT.1979.1056027) showed that some graphs have capacity strictly below theta. His idea uses a matrix with nonzero diagonal and zeros on distinct nonadjacent pairs. An independent set picks out a nonsingular diagonal submatrix, so its size is at most the matrix rank. Tensor powers extend that bound to all block lengths. For $C_7$ it remains open whether $\Theta(C_7)=\vartheta(C_7)$.

### A reading guide to the lecture notes

- **How small can the error probability become?** [Ankur Moitra’s MIT 18.200 lecture](https://ocw.mit.edu/courses/18-200-principles-of-discrete-applied-mathematics-spring-2024/mit18_200_s24_lec20.pdf#page=3) treats the binary symmetric channel and states the capacity formula $1-h_2(p)$. [Madhu Sudan’s MIT 6.895 *Essential Coding Theory*, Lecture 2](https://people.csail.mit.edu/madhu/FT04/scribe/lect02.pdf#page=1) (2004, notes by **Joungkeun Lim**) states the coding theorem and its converse in §2.1. Both are background for ordinary channel capacity.
- **What changes when errors are forbidden?** [Madhu Sudan’s Harvard CS 229r, Lecture 14, §5, pp. 2–3](https://people.seas.harvard.edu/~madhusudan/courses/Spring2019/scribe/plect14-3.pdf#page=2) (2019, notes by **Ben Chen**) briefly contrasts the two error criteria and connects zero-error communication to graph capacity. [Alec Sun’s preliminary notes](https://people.seas.harvard.edu/~madhusudan/courses/Spring2019/scribe/lect14-1.pdf#page=2) cover the same discussion.
- **Which way does the inequality go?** The Harvard §5 notes refer to lower bounds when discussing Lovász. For the direction of the theta inequality, use [László Lovász’s original paper](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf). It gives the **upper bound** $\Theta(G)\leq\vartheta(G)$. Explicit zero-error codes give lower bounds. For the original formulation, see [Claude Shannon’s 1956 paper](https://doi.org/10.1109/TIT.1956.1056798).

## Seven-cycle milestones

The numbers below compare different block lengths on the same scale. A code of size $M$ at length $n$ contributes $M^{1/n}$. For example, 108 words in four uses beat 343 words in five uses once we account for the length.

| Year | Researchers and construction | Lower bound on $\Theta(C_7)$ |
|---|---|---:|
| 1971 | Leonard D. Baumert, Robert J. McEliece, Eugene Rodemich, H. C. Rumsey Jr., Richard Stanley and Herbert Taylor, *A combinatorial packing problem*. Their packings include 33 words at length three and 343 at length five. | $343^{1/5}\approx3.214096$ |
| 2002 | [Aleksander Vesel and Janez Žerovnik](https://doi.org/10.1016/S0020-0190(01)00229-0) constructed 108 words at length four. | $108^{1/4}\approx3.223710$ |
| 2017 | [K. Ashik Mathew and Patric R. J. Östergård](https://arxiv.org/abs/1504.01472) used symmetry and stochastic search to find 350 words at length five. | $350^{1/5}\approx3.227109$ |
| 2018 preprint, 2019 journal | [Sven Polak and Alexander Schrijver](https://arxiv.org/abs/1808.07438) used circular graphs to reach 367 words at length five. | $367^{1/5}\approx3.257866$ |
| 2026 | [Nathaniel Itty, Christopher D. Rosin, Chase Carstensen and Daniel Reichman](https://arxiv.org/abs/2607.21517) constructed 134,753 words at length ten, beating $367^2=134{,}689$. | $134753^{1/10}\approx3.258021$ |
| 2026 | [Yu Gao](https://arxiv.org/abs/2607.27869) developed a recursive construction. [Pjotr Buys, Sven Polak and Jeroen Zuiddam](https://arxiv.org/abs/2607.29681) refined the approach and formalized their bounds in Lean. | $3.258805369885\ldots$ for the latter construction |
| 2026 | [Ravi Tandon](https://arxiv.org/abs/2608.30273) combined different shorter constructions in a 500-use code. | $3.25883262\ldots$ |
| 2026 | [G. Du](https://github.com/math-optimization-problems/c9a-shannon-capacity-c7/tree/9094aa7458e4204f431032444358efefb14e436b/lower-bound-lean) formalized a 700-use independent set with a 360-digit cardinality (Palomar-registered). | $\gt 3.258840794799$ |
| 2026 | [Felix Kamieth](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000022&version=2) formalized an extended bilateral matching construction unconditionally in Lean 4.37.1 + Mathlib (101 modules, zero `native_decide`, Palomar-registered), building on Abdul-Hadi, Champagne, and Pulikkoonattu–Shivaram. | $\gt 3.258852557788651$ |
| 2026 | [Jason Champagne](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) introduced the iterated partial-code construction (15 rounds, `3.25885684*`) and later extended it to [60 rounds](https://github.com/champagnej/c7-matching-9a/tree/57c1bb18934af4b8b1a687f8e63d58e58edd6140/sixty) (`3.2588576710968*`). | $\gt 3.2588576710968$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-retuned-180/) refined the iterated partial-code construction via two-tree tables and 180-row schedule retuning, with a 14-module end-to-end Lean 4.36.0 proof (`seven_cycle_witness`, `leanchecker -v`). | $\gt 3.25885758539609$* |
| 2026 | [VOID](https://github.com/voidsolana/c7-isolated-groups/tree/da335c8264fdc8c6a2490181e4c622296610ffd6) removed two isolated pool groups from Champagne's 60-round code and restored them via Shannon's disjoint-union bound (with Lean 4.37.1 proof). | $\gt 3.2588576922069$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-horizon/horizon/) extended the two-tree partial-code framework to 85 rounds with 79 multi-list options, public-projection spines, public prefixes, and row-dependent leaf replacements (provisional). | $\gt 3.25885802096476$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/) introduced 4-sign parity projections under the order-4 $C_7^{\boxtimes 5}$ alignment (`orbit`, `3.25885804167644*`) and allowed public calls in both public branches (`cascade`, 85 rounds, 122 options, up to 3 public calls per term; provisional). | $\gt 3.25885812132297$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/surge/) extended `cascade` via unrotated/suffix-switched calls and local leaf exchanges (`prism`, `3.25885813396862*`), two-column public blocks and isolated-word continuations (`facet`, `3.25885820364636*`), and `{700, 11554}` common prefixes (crediting VOID's isolation observation) with free-block completions (`surge`, `3.25885856696143*`; `crest`, `3.25885875361915*`; provisional). | $\gt 3.25885875361915$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/ascend_325885880293768/) introduced round-dependent option routing and 81-moment reverse-mode Pontryagin trajectory optimization (`peak`, `3.25885878532148*`; `summit`, `3.25885878888542*`; `apex`, `3.25885879042356*`; `zenith`, `3.25885879248105*`; `ascend`, `3.25885879526581*` and `3.25885880293768*`; provisional). | $\gt 3.25885880293768$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/corona/) added two further valid `public[0]` local leaf exchanges (`8601 -> 6494`, `1321 -> 15685`) and two-sided negative free-block completions (`fill_neg`) with 5 reverse-mode Pontryagin passes (`corona`, 483 rounds, 686 options, independently verified at scale $10^{60}$ with zero shared code; provisional). | $\gt 3.25885880345140$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/initial_325885887603884/) introduced separate first-position private-label assignments at widths 5 through 8 across a 2,287-round schedule (641 slots/round, 1,463 table entries, 279,539 first-position option selections, 42/42 structural tests, integer scale $10^{50}$ and 80-digit downward decimal checks; provisional). | $\gt 3.25885887603884$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/parity_325885887854682/) introduced orientation- and position-dependent public leaf choices at widths 3 and 4 alongside first-position assignments at widths 5 through 8 across an 831-round schedule (641 slots/round, 2,512 table entries, 42/42 structural tests, integer scale $10^{50}$ and 80-digit downward decimal checks; provisional). | $\gt 3.25885887854682$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/parity_325885887856619/) extended the short public chains ("parity") schedule to 3,683 rounds (641 slots/round, 2,605 table entries, 654,490 selections of additional private-label assignments, 42/42 structural tests, integer scale $10^{50}$ and 80-digit downward decimal checks; provisional). | $\gt 3.25885887856619$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/reflex_325885887927180/) replaced pairs of recursive calls with explicit public sets in one-block prefix choices across a 266-round schedule (641 slots/round, 2,476 table entries, 42/42 structural tests, integer scale $10^{50}$ and 80-digit downward decimal checks; provisional). | $\gt 3.25885887927180$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/ripple_325885888060511/) combined groups from both initial and reassigned products in two-block prefixes across a 987-round schedule (641 slots/round, 4,224 table entries, 5,926 selections, 42/42 structural tests, integer scale $10^{50}$ and 80-digit downward decimal checks; provisional). | $\gt 3.25885888060511$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/reef_325885888063511/) added new private-triple exchanges for public products over two to five blocks across a 1,732-round schedule (641 slots/round, 4,096 table entries, 238 selections, 42/42 structural tests, integer scale $10^{50}$ and 80-digit downward decimal checks; provisional). | $\gt 3.25885888063511$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/dune_325885888108344/) changed private triples assigned to paths or trees of public words in one-block tables across a 3,256-round schedule (641 slots/round, 4,830 table entries, 7 selections, 42/42 structural tests, integer scale $10^{50}$ and 80-digit downward decimal checks; provisional). | $\gt 3.25885888108344$* |
| 2026 | [Rethna Pulikkoonattu and Pavan Shivaram](experiments/c7-cascade/ocean_325885888350982/) applied successive public-factor changes on three to seven blocks (checked at each intermediate table using public cells) across a 2,247-round schedule (641 slots/round, 4,240 table entries, 846,286 selections, 42/42 structural tests, integer scale $10^{50}$ and 80-digit downward decimal checks; provisional). | $\gt 3.25885888350982$* |

[Polak and Schrijver’s historical summary and bibliography](https://arxiv.org/pdf/1808.07438#page=2) document the earlier packings. The [constant 9a tracker maintained by Terence Tao and contributors](https://teorth.github.io/optimizationproblems/constants/9a.html) records the longer sequence of improvements and flags provisional claims.

The ten-use result illustrates how slowly a lower bound can move. Repeating a 367-word code twice gives 134,689 words. The construction by Itty, Rosin, Carstensen and Reichman fits 64 more words. The growth factor rises from about 3.257866 to 3.258021. Once long blocks are available, comparing the raw sizes of the codebooks can hide the scale of an improvement.

### From finite packings to matching

A code can be far too large to list and still have a short description. Think of building a long word from shorter blocks. If one block already separates two messages, the rest of the word has more freedom. If that block leaves them confusable, another block must supply the separation. Recursive constructions keep track of which pairs still need to be separated.

[Mira’s marked-product construction](https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/combinatorics/shannon-capacity) reserves positions where one part of a code can use space in another. The challenge is to allocate that space while keeping every pair of messages distinguishable. [Nakul Tiruviluamala’s second certificate](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_9a_v2) reached $\gt 3.2588494081150236$.

[Nazeeh Abdul-Hadi](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching) developed the matching construction used here. A block can offer positions to its children while requesting positions at its parent. His archived plan reached $\gt 3.258852124626$. Our contribution is a refinement of that plan.

In the experiments below, a **pool** is a collection of positions available for a particular kind of request. A **matching** assigns requests to compatible positions without using a position twice. Totals alone can be misleading. If two requests both need the same one position, a second unused position elsewhere cannot help them. A valid construction must also show that the resulting words remain pairwise distinguishable.

This is why the repository includes both [finite packing checks](experiments/dual-right-arms/) and [proofs about assigning positions](C7Lean/Reservations.md). The checks address local conflicts and the arithmetic of the proposed schedule. The [remaining proof obligations](C7Lean/EndToEnd.md) concern how legal choices across the whole construction produce a zero-error code of the claimed size.

## The result in this repository

The [2,247-round three-to-seven-block public-factor ("ocean") certificate](experiments/c7-cascade/ocean_325885888350982/) reaches the provisional threshold **3.25885888350982** (`+2.42638 × 10⁻⁹` over [dune_325885888108344](experiments/c7-cascade/dune_325885888108344/), `+2.87471 × 10⁻⁹` over [reef_325885888063511](experiments/c7-cascade/reef_325885888063511/), `+2.90471 × 10⁻⁹` over [ripple_325885888060511](experiments/c7-cascade/ripple_325885888060511/), `+4.23802 × 10⁻⁹` over [reflex_325885887927180](experiments/c7-cascade/reflex_325885887927180/), `+4.94363 × 10⁻⁹` over [parity_325885887856619](experiments/c7-cascade/parity_325885887856619/), `+7.47098 × 10⁻⁹` over [initial_325885887603884](experiments/c7-cascade/initial_325885887603884/), `+8.005842 × 10⁻⁸` over [corona](experiments/c7-cascade/corona/), and `+7.6218685 × 10⁻⁷` over [cascade](experiments/c7-cascade/cascade/)). In 2,247 rounds (641 slots per round, 4,240 table entries `{'base': 235, 'small': 67, 'p': 1163, '0': 1580, '1': 992, 'd': 203}`, terminal widths `[15, 18, 21]`), successive grouped changes affect public factors on three to seven blocks (`846,286` selections of options 1033–1073), alongside relay/width-8–10 and competing public-replacement options (`352,307` selections) and Estuary/Fjord/two-block slice options (`11,295` selections). Run `python3 -B -I experiments/c7-cascade/ocean_325885888350982/replay.py` (offline, Python 3.10+ stdlib only) to check all 36 `SHA256SUMS` digests, all 42 structural tests (`2219.0s`), exact integer arithmetic at scale `10^50` (`32m 04s`), and 80-digit downward decimal arithmetic (`1h 04m 13s`), both giving terminal weight $\ge 1.00002500712438941$ at `325885888350982/10^14`. Both arithmetic checks share the separation construction; independent clean-room review and full end-to-end Lean formalization remain open (Corona's separate audit and earlier Lean proofs do not cover this schedule).

### Mathematical formulation of the iterated four-sign partial-code construction

The progression from `horizon` through `corona`, `initial`, `parity`, `reflex`, `ripple`, `reef`, `dune`, and `ocean` uses a recursive **partial-code** construction over $\mathcal{C}_7^{\boxtimes 5}$ (16,807 vertices) rather than the earlier bilateral matching framework:

1. **Kraft-type weight criterion.** A *partial word* fixes $d(w)$ coordinates in $\mathbb{Z}_7$ and leaves the remaining coordinates wild (`*`), with two partial words *separated* if they differ by $\notin \{-1, 0, +1\} \pmod 7$ in at least one common fixed coordinate. For a finite pairwise-separated partial code $\mathcal{P}$ padded to length $m$, recursively filling free coordinates yields at least $t^{n-m} W(t)^{\lfloor n/m \rfloor}$ ordinary separated words in $\mathcal{C}_7^{\boxtimes n}$, where
   $$W(t) = \sum_{w \in \mathcal{P}} t^{-d(w)}.$$
   Hence $W(t) > 1$ for a rational $t$ implies $\Theta(\mathcal{C}_7) > t$. This conversion and finite independent-set extraction are formally proved with standard axioms only in [experiments/c7-horizon/proof/](experiments/c7-horizon/proof/).
2. **Order-4 alignment isometry and four-sign parity vectors.** On 5-letter public blocks in $\mathcal{C}_7^{\boxtimes 5}$, the map
   $$f(a,b,c,d,e) = (4 - a,\; c + 5,\; 4 - e,\; -b,\; d + 2) \pmod 7$$
   is an order-4 graph automorphism ($f^4 = \mathrm{id}$) that preserves the globally isolated pair $\mathrm{EXITS} = \{700, 11554\}$ as a set (building on VOID's disjoint-union observation; these two words are stripped during the recursion and reattached last as length-13 common prefixes). Relative to the even and odd parity references $E, O$, each occupied public tuple $w$ carries a four-sign vector $x(w) = (x_0, x_1, x_2, x_3) \in \{-1, 0, +1\}^4$, where $x_i = +1$ (resp. $-1$, $0$) means $f^i(w)$ separates from $O$ (resp. separates from $E$, or intersects both). Concatenating disjoint public blocks multiplies sign vectors coordinatewise, and applying $f^q$ ($q \in \{0,1,2,3\}$) rotates the signs cyclically:
   $$x\bigl(u \cdot f^q(v)\bigr)_i = x(u)_i \, x(v)_{(i+q)\bmod 4}.$$
3. **Four-sign continuation and recursive calls.** Before completion, every option table emits a separated family of products whose occupied public blocks reserve the full declared width of any recursive call. If $n > 0$ public blocks remain free, the certificate assigns a single continuation indexed by $(n, x)$ (encoded in base 3 via digits $x_i + 1$): leave wild, insert the reduced width-$n$ initial product, or insert the separated union of a previous-round active slot rotated by $f^q$ (with fresh private coordinates). Distinct pre-completion words already separate on fixed positions, and distinct continuations of the same pre-completion word come from a single separated family, so no cross-continuation separation is required. Partitioning each completed slot into $Q = \{w : x_0(w) = -1\}$ and $P = \mathcal{U} \setminus Q$ guarantees $Q \perp E$, hence $f(Q) \perp f(E)$ for rotated calls $j$ (emitting signs $(x_1, x_2, x_3, x_0)$), while unrotated calls $[j]$ split on $x_3 = -1$ so $f^3(w) \perp E \implies w \perp f(E)$ (emitting signs $(x_0, x_1, x_2, x_3)$).
4. **Pairwise table verification and Ocean's post-Dune extensions (`options 641–1073`).** Across the 2,247 rounds × 641 slots (`1,440,327` total route selections) of `ocean_325885888350982`, `2,886` of the `4,240` table entries (`1,209,888` selections, 84.0%) use post-Dune option families:
   - **Estuary (`641–648`, 103 entries / 11,250 selections)**: reassigns private label triples uniformly at the 30 isolated public words in one-block prefixes.
   - **Fjord (`649–653`, 6 entries / 16 selections)**: replaces the entire symbolic call list in one-block prefixes (`p`: `GHB, GGH`; `q`: `GHR, GVJ, GGV`; unrestricted: `ILV, IRV, GTH`).
   - **Two-block $S/T$ slices (`654–664`, 7 entries / 29 selections)**: edits private triples on $U \times S$, $V \times S$, $U \times T$, and $V \times T$, where $U = \{15910, 12277\}$, $V = \{15953, 14328\}$, and $W = \mathrm{leaf}_3 \cap \mathrm{leaf}_5 = S \sqcup T$ splits into $|S| = 204$ positive-sign and $|T| = 114$ neutral words.
   - **Wider projections and relay products (`801–815`, 431 entries / 204,098 selections)**: applies the cardinality-preserving public-word group replacement $\{16388, 8601, 1321\} \to \{16046, 6494, 15685\}$ from right to left on relay projections (widths 5–7) and balanced/generated projections (widths 8–10), leaving switched calls fixed.
   - **Competing public replacements and extra pair (`816–1032`, 421 entries / 148,209 selections)**: chooses on widths 2–7 between the two mutually conflicting triples $\{16388 \to 16046,\, 8601 \to 6494,\, 1321 \to 15685\}$ (beside $q$) and $\{13016 \to 13358,\, 3660 \to 6110,\, 11283 \to 13677\}$ (beside $s$), plus the two-word exchange $\{14328 \to 12277,\, 15953 \to 15910\}$.
   - **Successive grouped public-factor choices (`1033–1073`, 1,918 entries / 846,286 selections)**: starting from unmodified 3-to-7-block balanced tables, applies the competing triple $\{13016 \to 13358,\, 3660 \to 6110,\, 11283 \to 13677\}$ as a group, then optionally the first triple $\{16388 \to 16046,\, 8601 \to 6494,\, 1321 \to 15685\}$ on seven selected parent codes (widths 3: `137, 140, 141`; width 4: `140, 141`; width 6: `121, 130`), and finally $\{14328 \to 12277,\, 15953 \to 15910\}$ as a group (right to left, switched calls fixed). At every intermediate step, every changed product is checked against the entire resulting table for full coverage by one of four certificates: (i) separating private labels, (ii) disjoint explicit public cells in a shared coordinate, (iii) complementary opposite calls $(p, q)$ or $(r, s)$ on an identical span, or (iv) an explicit span of even parity opposite a $q$ or $s$ call. Structural tests independently repeat each intermediate coverage check using explicit public cells and verify packed vs. expanded plans in both orientations.

### Previous 3,256-round one-block path/tree private-triple certificate (`dune_325885888108344`)

The [3,256-round one-block path/tree private-triple ("dune") certificate](experiments/c7-cascade/dune_325885888108344/) reaches the provisional threshold **3.25885888108344** (`+4.4833 × 10⁻¹⁰` over [reef_325885888063511](experiments/c7-cascade/reef_325885888063511/), `+4.7833 × 10⁻¹⁰` over [ripple_325885888060511](experiments/c7-cascade/ripple_325885888060511/), `+1.81164 × 10⁻⁹` over [reflex_325885887927180](experiments/c7-cascade/reflex_325885887927180/), `+2.51725 × 10⁻⁹` over [parity_325885887856619](experiments/c7-cascade/parity_325885887856619/), `+5.04460 × 10⁻⁹` over [initial_325885887603884](experiments/c7-cascade/initial_325885887603884/), `+7.763204 × 10⁻⁸` over [corona](experiments/c7-cascade/corona/), and `+7.5976047 × 10⁻⁷` over [cascade](experiments/c7-cascade/cascade/)). In 3,256 rounds (641 slots per round, 4,830 table entries, terminal widths `[15, 18, 21]`), the one-block tables change private triples assigned to paths or trees of public words (`7` selections). Run `python3 -B -I experiments/c7-cascade/dune_325885888108344/replay.py` (offline, Python 3.10+ stdlib only) to check all 36 `SHA256SUMS` digests, all 42 structural tests, exact integer arithmetic at scale `10^50`, and 80-digit downward decimal arithmetic (both giving terminal weight $\ge 1.00005559659196919$ at `325885888108344/10^14`). Both arithmetic checks share the separation construction; independent clean-room review and full end-to-end Lean formalization remain open (Corona's separate audit and earlier Lean proofs do not cover this schedule).

### Previous 1,732-round two-to-five-block private-triple certificate (`reef_325885888063511`)

The [1,732-round two-to-five-block private-triple exchange ("reef") certificate](experiments/c7-cascade/reef_325885888063511/) reaches the provisional threshold **3.25885888063511** (`+3.000 × 10⁻¹¹` over [ripple_325885888060511](experiments/c7-cascade/ripple_325885888060511/), `+1.36331 × 10⁻⁹` over [reflex_325885887927180](experiments/c7-cascade/reflex_325885887927180/), `+2.06892 × 10⁻⁹` over [parity_325885887856619](experiments/c7-cascade/parity_325885887856619/), `+4.59627 × 10⁻⁹` over [initial_325885887603884](experiments/c7-cascade/initial_325885887603884/), `+7.718371 × 10⁻⁸` over [corona](experiments/c7-cascade/corona/), and `+7.5931214 × 10⁻⁷` over [cascade](experiments/c7-cascade/cascade/)). In 1,732 rounds (641 slots per round, 4,096 table entries, terminal widths `[15, 18, 21]`), new exchanges change the private triples of public products over two to five blocks (`238` selections). Run `python3 -B -I experiments/c7-cascade/reef_325885888063511/replay.py` (offline, Python 3.10+ stdlib only) to check all 36 `SHA256SUMS` digests, all 42 structural tests, exact integer arithmetic at scale `10^50`, and 80-digit downward decimal arithmetic (both giving terminal weight $\ge 1.00007082823616503$ at `325885888063511/10^14`). Both arithmetic checks share the separation construction; independent clean-room review and full end-to-end Lean formalization remain open (Corona's separate audit and earlier Lean proofs do not cover this schedule).

### Previous 987-round two-block hybrid-prefix certificate (`ripple_325885888060511`)

The [987-round two-block hybrid-prefix ("ripple") certificate](experiments/c7-cascade/ripple_325885888060511/) reaches the provisional threshold **3.25885888060511** (`+1.33331 × 10⁻⁹` over [reflex_325885887927180](experiments/c7-cascade/reflex_325885887927180/), `+2.03892 × 10⁻⁹` over [parity_325885887856619](experiments/c7-cascade/parity_325885887856619/), `+4.56627 × 10⁻⁹` over [initial_325885887603884](experiments/c7-cascade/initial_325885887603884/), `+7.715371 × 10⁻⁸` over [corona](experiments/c7-cascade/corona/), and `+7.5928214 × 10⁻⁷` over [cascade](experiments/c7-cascade/cascade/)). In 987 rounds (641 slots per round, 4,224 table entries, terminal widths `[15, 18, 21]`), two-block prefixes take groups from both the initial and the reassigned products (`5,926` selections). Run `python3 -B -I experiments/c7-cascade/ripple_325885888060511/replay.py` (offline, Python 3.10+ stdlib only) to check all 36 `SHA256SUMS` digests, all 42 structural tests, exact integer arithmetic at scale `10^50`, and 80-digit downward decimal arithmetic (both giving terminal weight $\ge 1.00003568326246374$ at `325885888060511/10^14`). Both arithmetic checks share the separation construction; independent clean-room review and full end-to-end Lean formalization remain open (Corona's separate audit and earlier Lean proofs do not cover this schedule).

### Previous 266-round one-block explicit-set certificate (`reflex_325885887927180`)

The [266-round one-block explicit-set ("reflex") certificate](experiments/c7-cascade/reflex_325885887927180/) reaches the provisional threshold **3.25885887927180** (`+7.0561 × 10⁻¹⁰` over [parity_325885887856619](experiments/c7-cascade/parity_325885887856619/), `+3.23296 × 10⁻⁹` over [initial_325885887603884](experiments/c7-cascade/initial_325885887603884/), `+7.58204 × 10⁻⁸` over [corona](experiments/c7-cascade/corona/), and `+7.5794883 × 10⁻⁷` over [cascade](experiments/c7-cascade/cascade/)). In 266 rounds (641 slots per round, 2,476 table entries, terminal widths `[15, 18, 21]`), selected one-block choices replace pairs of recursive calls with explicit public sets. Run `python3 -B -I experiments/c7-cascade/reflex_325885887927180/replay.py` (offline, Python 3.10+ stdlib only) to check all 36 `SHA256SUMS` digests, all 42 structural tests, exact integer arithmetic at scale `10^50`, and 80-digit downward decimal arithmetic (both giving terminal weight $\ge 1.00002561373294398$ at `325885887927180/10^14`). Both arithmetic checks share the separation construction; independent clean-room review and full end-to-end Lean formalization remain open (Corona's separate audit and earlier Lean proofs do not cover this schedule).

### Previous 3,683-round short public chains certificate (`parity_325885887856619`)

The [3,683-round short public chains ("parity2") certificate](experiments/c7-cascade/parity_325885887856619/) reaches the provisional threshold **3.25885887856619** (`+1.937 × 10⁻¹¹` over [parity_325885887854682](experiments/c7-cascade/parity_325885887854682/), `+2.509917 × 10⁻⁹` over [initial_325885887603884](experiments/c7-cascade/initial_325885887603884/), `+7.511479 × 10⁻⁸` over [corona](experiments/c7-cascade/corona/), and `+7.5724322 × 10⁻⁷` over [cascade](experiments/c7-cascade/cascade/)). It extends the short public chains schedule to 3,683 rounds (641 slots per round, 2,605 table entries, 654,490 selections of the additional private-label assignments, terminal widths `[15, 18, 21]`). Run `python3 -B -I experiments/c7-cascade/parity_325885887856619/replay.py` (offline, Python 3.10+ stdlib only) to check all 36 `SHA256SUMS` digests, all 42 structural tests, exact integer arithmetic at scale `10^50`, and 80-digit downward decimal arithmetic (both giving terminal weight $\ge 1.00034026342589408$ at `325885887856619/10^14`). Both arithmetic checks share the separation construction; independent clean-room review and full end-to-end Lean formalization remain open (Corona's separate audit and earlier Lean proofs do not cover this schedule).

### Previous 831-round short public chains certificate (`parity_325885887854682`)

The [short public chains ("parity") certificate](experiments/c7-cascade/parity_325885887854682/) reaches the provisional threshold **3.25885887854682** (`+2.50798 × 10⁻⁹` over [initial_325885887603884](experiments/c7-cascade/initial_325885887603884/), `+7.509542 × 10⁻⁸` over [corona](experiments/c7-cascade/corona/), and `+7.5722385 × 10⁻⁷` over [cascade](experiments/c7-cascade/cascade/)). It uses an 831-round fixed partial-code schedule (641 slots per round, 2,512 table entries, terminal widths `[15, 18, 21]`) where each public leaf at widths 3 and 4 can take either orientation with position- and orientation-dependent private label assignments, combined with separate first-position assignments at widths 5 through 8. Run `python3 -B -I experiments/c7-cascade/parity_325885887854682/replay.py` (offline, Python 3.10+ stdlib only) to check all 36 `SHA256SUMS` digests, all 42 structural tests, exact integer arithmetic at scale `10^50`, and 80-digit downward decimal arithmetic (both giving terminal weight $\ge 1.00002922695381617$ at `325885887854682/10^14`). Both arithmetic checks share the separation construction; independent clean-room review and full end-to-end Lean formalization remain open (Corona's separate audit and earlier Lean proofs do not cover this schedule).

### Previous first-position exchange certificate (`initial_325885887603884`)

The [first-position exchange certificate](experiments/c7-cascade/initial_325885887603884/) reaches the provisional threshold **3.25885887603884** (`+7.258744 × 10⁻⁸` over [corona](experiments/c7-cascade/corona/) and `+7.5471587 × 10⁻⁷` over [cascade](experiments/c7-cascade/cascade/)). It uses a 2,287-round fixed partial-code schedule (641 slots per round, 1,463 table entries, terminal widths `[15, 18, 21]`) where the first public position at widths 5 through 8 admits a separate assignment of private labels from later positions (`279,539` selections of options 120–129). Run `python3 -B -I experiments/c7-cascade/initial_325885887603884/replay.py` (offline, Python 3.10+ stdlib only) to check all 36 `SHA256SUMS` digests, all 42 structural tests, exact integer arithmetic at scale `10^50`, and 80-digit downward decimal arithmetic (both giving terminal weight $\ge 1.00002838087254887$ at `325885887603884/10^14`). Both arithmetic checks share the separation construction; independent clean-room review and full end-to-end Lean formalization remain open (Corona's separate audit and earlier Lean proofs do not cover this schedule).

### Previous corona certificate

The [corona certificate](experiments/c7-cascade/corona/) reaches the provisional threshold **3.25885880345140** at the end of a fully replayed progression inside [experiments/c7-cascade/](experiments/c7-cascade/):
- [cascade](experiments/c7-cascade/cascade/): `3.25885812132297` (85 rounds, 122 options, calls in both public branches)
- [prism](experiments/c7-cascade/prism/): `3.25885813396862` (85 rounds, unrotated calls, suffix-conditioned `[j, l]` calls, 4 local leaf exchanges)
- [facet](experiments/c7-cascade/facet/): `3.25885820364636` (85 rounds, two public columns `d`, 32 isolated public last-block words with dotted continuations, 32 private escapes)
- [surge](experiments/c7-cascade/surge/): `3.25885856696143` (110 rounds, strips the `align`-invariant globally isolated pair `EXITS = {700, 11554}` — crediting VOID's isolation observation — applied last as length-13 common prefixes, plus free public block completions for `sign == +1`)
- [crest](experiments/c7-cascade/crest/): `3.25885875361915` (256 rounds, 170 options, public prefix options up to width 5, revised 2-child join ranking)
- [peak](experiments/c7-cascade/peak/): `3.25885878532148` (225 rounds, 417 options across 170 round-dependent active slots)
- [summit](experiments/c7-cascade/summit/): `3.25885878888542` (360 rounds, 592 options, 81-moment Perron-Frobenius sensitivity ranking)
- [apex](experiments/c7-cascade/apex/): `3.25885879042356` (445 rounds, 753 options, two-phase 81-moment sensitivity switch)
- [zenith](experiments/c7-cascade/zenith/): `3.25885879248105` (585 rounds, 1,185 options, per-round C++17 reverse-mode Pontryagin trajectory selection)
- [ascend_325885879526581](experiments/c7-cascade/ascend_325885879526581/) (`3.25885879526581`, 784 rounds, 697 options) and [ascend_325885880293768](experiments/c7-cascade/ascend_325885880293768/) (`3.25885880293768`, 483 rounds, 732 options)
- [corona](experiments/c7-cascade/corona/): **3.25885880345140** (483 rounds, 686 options, terminal widths `[15, 18, 21]`, adding two additional valid `public[0]` local leaf exchanges `8601 -> 6494` and `1321 -> 15685` plus two-sided negative free-block completions `fill_neg = [-1, -1, 22, 25, 18, -1, -1, -1, -1, -1, -1]`)

Run `python3 -B -I experiments/c7-cascade/corona/replay.py`, `precision.py`, `compare_corona.py`, and `clean_audit_corona.py` (offline, Python 3.10+ stdlib only) to verify exact integer bounds at scale `10^50` (`+1.959018 × 10⁻⁷` at `3.25885880345140`, `-8.184116 × 10⁻⁸` at `3.25885880345141`), 80-digit directed decimal (`1.0000001959018235548563069383575143826668...`), 18/18 unit tests, 2/2 ablation controls, and the zero-shared-code clean-room `10^60` verifier (agreeing to 40 significant digits, `diff = 5.49 × 10⁻⁴⁰`, and rejecting 8/8 negative tamper controls). Independent third-party review and full end-to-end Lean formalization remain open.

### Previous cascade certificate

The [cascade certificate](experiments/c7-cascade/) reaches the provisional threshold **3.25885812132297** through a six-stage progression building on the 208-row base ([c7-pair-trades](experiments/c7-pair-trades/), `3.25885763677835`): multiple list pairs per width (`multilist`, 65 rounds, `3.25885767862812`), projected public spines (`spine`, 85 rounds, `3.25885793668075`), public prefixes with row-dependent leaf replacements (`horizon`, 85 rounds, `3.25885802096476`), four-sign parity histograms under the order-4 $C_7^{\boxtimes 5}$ alignment automorphism (`orbit`, 85 rounds, 129 options, `3.25885804167644`), and public calls in both public branches (`cascade`, 85 rounds, 122 options `{'base': 13, 'small': 3, 'p': 7, '0': 34, '1': 65}`, terminal widths `[15, 18, 22]`, up to 3 public calls per term). Run `python3 -B -I experiments/c7-cascade/replay.py` to check all 68 `SHA256SUMS` digests, both exact evaluations (`check_cascade.py` scale `10^50` and `decimal_cascade.py` 80-digit directed decimal) byte-for-byte against recorded logs, and 4/4 formal-polynomial regression tests. In addition, the standalone clean-room verifier [clean_audit_cascade.py](experiments/c7-cascade/cascade/clean_audit_cascade.py) ([clean_audit_cascade.log](experiments/c7-cascade/cascade/clean_audit_cascade.log)) shares zero code with `graph.py`, verifies the order-4 $C_7^{\boxtimes 5}$ automorphism on all 16,807 vertices, evaluates exact directed integer bounds at scale `10^60` (agreeing to 36 significant digits: surplus $> 2.662075 \times 10^{-13}$ at `325885812132297 / 10^14`, deficit $< -2.569171 \times 10^{-12}$ at `325885812132298 / 10^14`), and rejects 8/8 planted negative tamper controls. Independent third-party review and a full end-to-end Lean formalization of the `cascade` combinatorial extension remain open.

### Previous horizon certificate

The [horizon certificate](experiments/c7-horizon/horizon/) reaches the provisional threshold **3.25885802096476** through a four-stage extension ([START_HERE.md](experiments/c7-horizon/START_HERE.md)): a 208-row 51-round base (`pairpass3`, `3.25885763677835`), multiple list pairs per width (`multilist`, 65 rounds, `3.25885767862812`), projected public spines via a $C_7^{\boxtimes 5}$ automorphism (`spine`, 85 rounds, `3.25885793668075`), and public prefixes with row-dependent leaf replacements (`horizon`, 85 rounds, 79 options `{'base': 11, 'small': 3, 'p': 3, '0': 19, '1': 43}`, terminal widths `[15, 18, 22]`). Three exact stdlib-Python evaluations pass — integer scale `10^50` (`check.py`), 80-digit directed decimal (`decimal_audit.py`), and the standalone clean-room verifier (`clean_audit.py` at scale `10^60`, sharing zero code with `geometry.py`, proving `align` is an exact automorphism on all 16,807 vertices of $C_7^{\boxtimes 5}$, and rejecting 8/8 planted negative tamper controls) — agreeing to 39 significant digits on the terminal surplus (`> 2.102974 × 10⁻¹²` at `325885802096476 / 10^14`, deficit `< -4.578986 × 10⁻¹³` at `325885802096477 / 10^14`), alongside five unit tests (`test_horizon.py`) and an ablation control (`compare.py`). Run `./experiments/c7-horizon/replay_all.sh` to verify `SHA256SUMS`, all six stages, and the clean-room audit together. Independent third-party review and a full end-to-end Lean formalization of the `horizon` combinatorial extension remain open.

### Previous 180-row retuned 51-round certificate

The [180-row retuned 51-round certificate](experiments/c7-retuned-180/) raises the provisional lower bound to **3.25885758539609** (`+9.263081 × 10⁻⁸` over [c7-two-tree](experiments/c7-two-tree/)). Using 180 intermediate rows (vs. 174) on the 4,057-node public graph and refitting 47 private tree positions across rounds 7–51 into 19 schedule blocks with 160 distinct tree nodes, both unchanged upstream verifiers pass with terminal weight above $1 + 1.48578 \times 10^{-12}$ while `3.25885758539610` fails. An accompanying exact rational certificate ([check_groups.py](experiments/c7-retuned-180/check_groups.py)) proves a `3.2798` ceiling for this restricted template family.

### Previous two-tree refinement

The [two-tree construction](experiments/c7-two-tree/) adapts the width-four table to widths two and three. Each of these widths now uses 14 rows with two private trees. The previous version used 34 rows with three private trees. Across all widths there are 174 rows. The [replay](experiments/c7-two-tree/#replay) checks the public products, the 51-round schedule and the final weight. A smaller control retains 98.43% of the gain with 274 public nodes.

![The change in the threshold and the contribution of each step.](experiments/c7-two-tree/before-after.svg)

The [Fourier study](experiments/fourier/) compares equal-size seed codes. The [interactive chart](experiments/fourier/atlas.html) shows which modes predict useful extensions and partners. The [cosine calculation](experiments/c7-two-tree/cosine.md) rules out rational functions of $\cos(\pi/7)$ for this finite construction's exact rate. Whether the true capacity equals the Lovász bound [remains open](experiments/fourier/upper.md).

### Previous 51-round partial-code certificate

The [51-round partial-code certificate](experiments/c7-iter51/) gives the provisional threshold **3.25885710741**. It starts from [Jason Champagne's pinned fifteen-round iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated), improving the `3.25885684` cutoff of [his PR #1421](https://github.com/teorth/optimizationproblems/pull/1421) by $2.6741\times10^{-7}$ and our previous [52-round certificate](experiments/c7-iter52/) (**3.25885710244**) by $4.97\times10^{-9}$ ($+1.569\times10^{-8}$ over the initial `3.25885709172` 52-round revision). The seed sets, 294 public nodes, 214 rows, first table, threshold `yz = 5` and 18 terminal product labels are unchanged. The new schedule uses 5 table blocks of counts `40, 1, 6, 2, 1` after the initial round (51 rounds total, 153 unique tree nodes, 21,210 bytes — 4.5× smaller than `c7-iter52`'s 95,644 bytes). At $t=3.25885710741$ the terminal weight exceeds $1.000000000006684130$ in both the integer and the directed decimal evaluation. The next 11-digit numerator, `325885710742`, fails. The [replay](experiments/c7-iter51/#replay) fetches Champagne's inputs and verifiers by SHA-256 and runs them unchanged.

### Previous 52-round partial-code certificate

The [52-round partial-code certificate](experiments/c7-iter52/) gives the provisional threshold **3.25885710244**. It starts from [Jason Champagne's pinned fifteen-round iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and improves the 3.25885684 cutoff of [his PR #1421](https://github.com/teorth/optimizationproblems/pull/1421) by $2.6244\times10^{-7}$. The seed sets, 294 public nodes, 214 rows, first table and 18 terminal product labels are unchanged. The later table schedule and the three terminal trees are new, for 52 rounds in total. The [replay](experiments/c7-iter52/#replay) fetches Champagne's inputs and verifiers by SHA-256 and runs them unchanged. The construction and verifiers are Champagne's work.

### Previous joint dual-arm optimization

The ternary packing construction is joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

Our [joint optimization of the dual-arm schedule](experiments/dual-joint/) raises the provisional threshold to **3.25885319782917**. The words and their separation rules stay fixed. We redistribute probability among existing choices and refit the two balance vectors. This increases the threshold by exactly $3.80137\times10^{-9}$ over the previous dual-arm construction. The [verification log](experiments/dual-joint/evidence.txt) records agreement across all three arithmetic evaluations.

### Previous dual right-branch arm construction

Our [dual right-branch arm construction](experiments/dual-right-arms/) gives the provisional threshold **3.2588531940278**, an exact increase of $1.3374779\times10^{-7}$ over [Jason Champagne’s right-branch threshold of 3.25885306028001](https://github.com/champagnej/c7-matching-9a/tree/77c94e0da00b95dc0ab53ecc6358930acce7bb32/right-branches) (and $+1.282878\times10^{-7}$ over our earlier [right-branch refit](experiments/right-refit/) at $3.25885306574$). Staying within the exact same 4-region / 24,020-letter allocation and 8,704-bit radix (`max degree = 432`), we introduce width-$k=3$ right-branch prefixes, dual right-branch arms on 2-edited-column Level-2 lists ($e + r \le 4$), full 3-level `[10, 11, 78]` adjoint-DP + HiGHS MILP optimization (`93` arm records, `152,920` right-subtree comparisons, `5,626` operations), and a joint constrained L-BFGS-B refit of all 41 request policies, all 59 variants, and the 72 balance vectors. [Six exact zero-float checks](experiments/dual-right-arms/replay.log) agree on the total digest and the least margin across 1,045 signatures.

### Previous polished combined trial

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

For **3.25885888350982** (`ocean_325885888350982`), **3.25885888108344** (`dune_325885888108344`), **3.25885888063511** (`reef_325885888063511`), **3.25885888060511** (`ripple_325885888060511`), **3.25885887927180** (`reflex_325885887927180`), **3.25885887856619** (`parity_325885887856619`), **3.25885887854682** (`parity_325885887854682`), and **3.25885887603884** (`initial_325885887603884`), the same general [Lean 4.36.0 conversion package](experiments/c7-horizon/proof/) (`Seven/Capacity.lean`, `Seven/Conversion.lean`, `Bridge.lean`, `leanchecker -v`, standard axioms only) formalizes the final weight-to-capacity conversion (`Shannon.Partial.capacity_gt`) and finite independent-set extraction (`extract_words`) once a separated partial code of weight $> 1$ is given. However, full end-to-end Lean formalization of their combinatorial separation rules (including independent public leaf orientations at widths 3–4, joint four-word-path and separate first-position private-label assignments across widths 5–8, one-to-five-block private-triple exchanges, Estuary/Fjord/two-block slice edits, relay/width-8–10 projections, successive grouped public-factor replacements with intermediate public-cell/parity coverage checks, and four-sign routed schedule evaluation) remains open, and Corona's separate clean-room audit does not cover these schedules; verification currently rests on their `SHA256SUMS` digests, 42/42 structural tests, exact integer (`10^50`) check, and 80-digit downward decimal check (which share the separation construction in `witness/`).

For **3.25885880345140** (`corona`, along with `prism`–`ascend`), **3.25885812132297** (`c7-cascade`), and **3.25885802096476** (`c7-horizon`), the self-contained [Lean 4.36.0 conversion package](experiments/c7-horizon/proof/) (`Seven/Capacity.lean`, `Seven/Conversion.lean`, `Bridge.lean`) builds (`4,210` jobs) and replays all three modules through `leanchecker -v` ([proof/lean.log](experiments/c7-horizon/proof/lean.log)) with **standard axioms `[propext, Classical.choice, Quot.sound]` only** (zero `sorry`, zero `native_decide`). It formalizes the final weight-to-capacity conversion (`Shannon.Partial.capacity_gt`) and finite independent-set extraction (`extract_words`) directly in `SimpleGraph.cycleGraph 7`. Full end-to-end Lean formalization of the `cascade`–`corona` combinatorial schedules (4-sign parity histograms, calls in both public branches, unrotated/suffix-switched calls, two-column `d` blocks, `{700, 11554}` common prefixes, isolated-word continuations, 6 local leaf exchanges, two-sided free-block completions, and 483-round routed evaluation) remains open; that part currently rests on the three independent Python checks (`verify_corona.py integer`, `verify_corona.py decimal`, and the zero-shared-code clean-room `clean_audit_corona.py` at scale `10^60`, agreeing to 40 significant digits).

For **3.25885758539609**, the [14-module Lean 4.36.0 package](experiments/c7-retuned-180/final/) proves both `Iter52.unconditional_c7_capacity_gt` and `seven_cycle_witness` ([Words.lean](experiments/c7-retuned-180/final/Words.lean), via [Bridge.lean](experiments/c7-retuned-180/final/Bridge.lean), expressing the bound directly as a finite independent set in `SimpleGraph.cycleGraph 7` with no custom capacity definition). Both theorems use the 3 standard axioms plus 13 `native_decide` finite checks (zero `sorry`), and all 14 modules replay through `leanchecker -v` ([final.log](experiments/c7-retuned-180/final.log), [checker.log](experiments/c7-retuned-180/checker.log)).

For **3.25885749276528**, we [specialized the previous proof](experiments/c7-two-tree/prepare_lean.py) to the 4,057 public nodes, 174 rows and 134 private tree nodes of the new certificate. The [Lean log](experiments/c7-two-tree/lean.log) records the closed theorem, 13 native computations in its axiom report and the replay of all 12 modules.

For **3.25885710741**, the [Lean 4.36.0 package](experiments/c7-iter51/lean/) proves the closed theorem `Iter52.unconditional_c7_capacity_gt : (325885710741 : ℝ) / 100000000000 < Shannon.capacity (SimpleGraph.cycleGraph 7)` with **zero `sorry`**. Specifically, `Shannon.Partial.capacity_gt` proves (with standard axioms only) that a separated partial code of weight above one gives a strict capacity bound; `Iter52.assemble` derives the bound from three terminal-tree realizations; and [Soundness52.lean](experiments/c7-iter51/lean/Soundness52.lean) discharges all three realization hypotheses end-to-end by formalizing the 294-node public DAG, base/join/call-bit placement, the 153-node private tree library, the 214 intermediate rows, and the 51-round iteration induction (terminal weight $1.000000000006684130917\ldots > 1$ in units of $10^{-60}$). Concrete finite ground checks use `native_decide` (13 finite-computation axioms alongside the 3 standard axioms; see [lake.log](experiments/c7-iter51/lean/lake.log) and [fresh.log](experiments/c7-iter51/lean/fresh.log)), and independent third-party review remains pending.

For **3.25885710244** / **3.25885709172**, the earlier [Lean 4.36.0 package](experiments/c7-iter52/lean/) checks the same structure at 52 rounds.

For **3.25885319782917**, the [verification script](experiments/dual-joint/#verification) generates a separate 22-module Lean 4.36.0 instance with the new schedule and the full 24,020-letter allowance (all 22 modules replayed via `leanchecker -v` in [matching.log](experiments/dual-joint/matching.log)). The [proof scope](experiments/dual-joint/#proof-scope) distinguishes the finite arithmetic checks from the hypotheses needed for the capacity theorem.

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

- For **`ocean_325885888350982` (`3.25885888350982`)**, **OpenAI Codex** assisted with the construction search (2,247-round schedule with successive public-factor changes on three to seven blocks), verification code (`verify_compass.py`), local checks, and documentation; **Google DeepMind Antigravity (Gemini)** independently re-ran the 36 `SHA256SUMS` digests, 42/42 structural tests, exact `10^50` integer check, and 80-digit downward decimal check (all matching recorded logs byte-for-byte), integrated the bundle into the repository, and updated the pinned tracker PR.
- For **`dune_325885888108344` (`3.25885888108344`)**, **OpenAI Codex** assisted with the construction search (3,256-round schedule changing private triples assigned to paths or trees of public words in one-block tables), verification code (`verify_compass.py`), local checks, and documentation; **Google DeepMind Antigravity (Gemini)** verified the 36 `SHA256SUMS` digests, integrated the bundle into the repository, and prepared the pinned tracker PR update.
- For **`reef_325885888063511` (`3.25885888063511`)**, **OpenAI Codex** assisted with the construction search (1,732-round schedule adding new private-triple exchanges for public products over two to five blocks), verification code (`verify_compass.py`), local checks, and documentation; **Google DeepMind Antigravity (Gemini)** independently re-ran the 36 `SHA256SUMS` digests, 42/42 structural tests, exact `10^50` integer check, and 80-digit downward decimal check (all matching recorded logs byte-for-byte), integrated the bundle into the repository, and updated the pinned tracker PR.
- For **`ripple_325885888060511` (`3.25885888060511`)**, **OpenAI Codex** assisted with the construction search (987-round schedule combining groups from both initial and reassigned products in two-block prefixes), verification code (`verify_compass.py`), local checks, and documentation; **Google DeepMind Antigravity (Gemini)** independently re-ran the 36 `SHA256SUMS` digests, 42/42 structural tests, exact `10^50` integer check, and 80-digit downward decimal check (all matching recorded logs byte-for-byte), integrated the bundle into the repository, and updated the pinned tracker PR.
- For **`reflex_325885887927180` (`3.25885887927180`)**, **OpenAI Codex** assisted with the construction search (one-block prefix choices replacing recursive call pairs with explicit public sets across a 266-round schedule), verification code (`verify_compass.py`), local checks, and documentation; **Google DeepMind Antigravity (Gemini)** independently re-ran the 36 `SHA256SUMS` digests, 42/42 structural tests, exact `10^50` integer check, and 80-digit downward decimal check (all matching recorded logs byte-for-byte), integrated the bundle into the repository, and updated the pinned tracker PR.
- For **`parity_325885887856619` (`3.25885887856619`)**, **OpenAI Codex** assisted with the construction search (3,683-round schedule using independent public leaf orientations at widths 3 and 4 and first-position assignments at widths 5 through 8), verification code (`verify_compass.py`), local checks, and documentation; **Google DeepMind Antigravity (Gemini)** independently re-ran the 36 `SHA256SUMS` digests, 42/42 structural tests, exact `10^50` integer check, and 80-digit downward decimal check (all matching recorded logs byte-for-byte), integrated the bundle into the repository, and updated the pinned tracker PR.
- For **`parity_325885887854682` (`3.25885887854682`)**, **OpenAI Codex** assisted with the construction search (short public chains with independent leaf orientations at widths 3 and 4, combined with first-position assignments at widths 5 through 8 across an 831-round schedule), verification code (`verify_compass.py`), local checks, and documentation; **Google DeepMind Antigravity (Gemini)** independently re-ran the 36 `SHA256SUMS` digests, 42/42 structural tests, exact `10^50` integer check, and 80-digit downward decimal check (all matching recorded logs byte-for-byte), integrated the bundle into the repository, and updated the pinned tracker PR.
- For **`initial_325885887603884` (`3.25885887603884`)**, **OpenAI Codex** assisted with the construction search (joint four-word-path and separate first-position private-label assignments across widths 5 through 8, 2,287-round schedule), verification code (`verify_compass.py`), local checks, and documentation; **Google DeepMind Antigravity (Gemini)** independently re-ran the 36 `SHA256SUMS` digests, 42/42 structural tests, exact `10^50` integer check, and 80-digit downward decimal check (all matching recorded logs byte-for-byte), integrated the bundle into the repository, and prepared the pinned tracker PR.
- For **`corona` (`3.25885880345140`) and the preceding `prism -> facet -> surge -> crest -> peak -> summit -> apex -> zenith -> ascend` chain (`3.25885813396862` through `3.25885880293768`)**, **OpenAI Codex** developed and verified `prism` through `ascend_325885880293768` (unrotated/suffix-switched calls, 4 leaf exchanges, two-column `d` blocks, isolated-word continuations, `{700, 11554}` common prefixes building on VOID's isolated-group observation, free-block completions, 81-moment sensitivity ranking, and the C++17 reverse-mode Pontryagin kernel `tape.cpp`); **Google DeepMind Antigravity (Gemini)** independently verified every stage (`prism` through `ascend_325885880293768`), discovered and verified the two additional `public[0]` local leaf exchanges (`8601 -> 6494`, `1321 -> 15685`) and two-sided negative completions (`fill_neg`), ran the Pontryagin polish producing `corona` (`3.25885880345140`), built its verification suite (`corona_graph.py`, `corona_eval.py`, `verify_corona.py`, `compare_corona.py`) and zero-shared-code `10^60` clean-room audit (`clean_audit_corona.py`, 40-digit agreement, 8/8 tamper controls rejected), integrated everything into the repository, and updated the consolidated tracker PR.
- For **`c7-cascade` (`3.25885812132297`, including intermediate `orbit` at `3.25885804167644`)**, **OpenAI Codex** performed the 4-sign parity projection (`orbit`) and dual-branch public-call (`cascade`) construction search, expression-DAG compiler, verification, regression tests, and documentation extending `c7-horizon`, `c7-two-tree`, and Jason Champagne's `iterated` construction; **Google DeepMind Antigravity (Gemini)** audited `orbit/profiles.py`, `cascade/graph.py`, and the numerical verifiers, wrote the independent clean-room verifier `cascade/clean_audit_cascade.py` (scale $10^{60}$, zero shared code, 16,807-vertex order-4 automorphism check, 8/8 planted negative tamper controls), verified all `orbit` and `cascade` replays and `SHA256SUMS` digests, integrated the patch into the repository, and updated the consolidated tracker PR.
- For **`c7-horizon` (`3.25885802096476`)**, **OpenAI Codex** performed the four-stage construction search (`pairpass3`, `multilist`, `spine`, `horizon`), implementation, verification, and documentation extending `c7-two-tree` and Jason Champagne's `iterated` construction; **Google DeepMind Antigravity (Gemini)** audited `horizon/geometry.py` and the checkers, wrote the independent clean-room verifier `horizon/clean_audit.py` (with 8/8 planted negative tamper controls), verified the self-contained Lean 4.36.0 conversion proof (`experiments/c7-horizon/proof/`, `leanchecker -v`), independently re-ran all six stages, and prepared the repository integration and tracker consolidation.
- For **`c7-retuned-180` (`3.25885758539609`)**, **OpenAI Codex** assisted with the 180-row schedule retuning, `Bridge.lean`/`Words.lean` word-set extraction, `3.2798` template ceiling, verification, and documentation (reusing the end-to-end `Soundness52.lean` formalization); **Google DeepMind Antigravity (Gemini)** independently re-ran `verify.sh` and the 14-module Lean 4.36.0 + `leanchecker -v` rebuild and updated the tracker submission.
- For **`c7-two-tree` (`3.25885749276528`)**, **OpenAI Codex** assisted with the public-product transfer, two-tree table adaptation, private-tree refit, verification, Lean replay, and documentation; **Google DeepMind Antigravity (Gemini)** independently re-ran the Python and Lean/`leanchecker` replays and updated the tracker submission.
- For **`c7-iter51` (`3.25885710741`)**, **Google DeepMind Antigravity (Gemini)** assisted with fixed-point adjoint policy iteration, subtree/tree-rotation polish, upstream SHA-256 verification, and the end-to-end Lean 4.36.0 soundness formalization (`Soundness52.lean`, zero `sorry`).
- For **`c7-iter52` (`3.25885710244`)**, **OpenAI Codex** and **Anthropic Claude** assisted with the 52-round schedule search, upstream replay verification, Lean packaging, and documentation.
- OpenAI Codex assisted with the joint optimization of the dual-arm schedule, arithmetic verification, Lean replay and documentation.
- For the right-branch refit, Google DeepMind Antigravity (Gemini) assisted with testing combinations and the equilibrium model. OpenAI Codex assisted with the refit, exact replay, Lean checks and documentation.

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
