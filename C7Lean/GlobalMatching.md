# From local matching tests to a seven-cycle code

**Rethna Pulikkoonattu and Pavan Shivaram**

The new Lean theorems prove an exact counting formula for a pool, an averaging identity for a finite schedule, and a conditional capacity theorem. **We have not constructed the required tree of proposals for the exported C7 data.** The provisional lower bounds still require independent review.

The proof follows the permutation and averaging argument in [Nazeeh Abdul-Hadi’s matching construction](https://github.com/nazeeh111/open-mathematics/blob/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching/count.tex). It builds on the repository’s [typed bijection proof](../matching-ternary/Lean/RoleMatching.lean), [alignment theorem](Seven/Alignment.lean) and [partial-code conversion](Seven/Conversion.lean). The 36-pool endpoint uses the constants in [Jason Champagne’s trial 60 verifier](https://github.com/champagnej/c7-matching-9a/blob/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14/trial60/verify.py).

## 1. Count full permutations, including the unused ranks

Let $r$ label the ranks in one pool. Let $g$ partition the receiving places into groups, and let $c$ be one feasible labeling of these places. Its aggregate histogram must agree with that of $r$. Write $n_a$ for the number of ranks of role $a$, $n_{ja}$ for the required count of role $a$ in group $j$, and $n_j=\sum_a n_{ja}$.

For a uniformly chosen permutation $e$, the labels on the destination places are $r\circ e^{-1}$. Each admissible word has exactly $\prod_a n_a!$ preimages. Indeed, a permutation producing it is equivalent to a separate bijection on every role fibre. The number of destination words is the product of the within-group multinomials. [Seven.PoolLaw.hypergeometric](Seven/PoolLaw.lean) proves the resulting equality in natural numbers with denominators cleared. The probability is

$$
\Pr(\text{success}) =
\frac{\prod_j \binom{n_j}{(n_{ja})_a}}
     {\binom{\sum_a n_a}{(n_a)_a}}.
$$

Give the unused ranks one additional role and give the spare places their own group. With $m$ spares and $b$ active ranks, `spare_split` factors the denominator into $\binom{b+m}{m}$ times the active-role multinomial. This retains the cost of avoiding the spare places.

[Seven.MatchingExamples.two_groups](Seven/MatchingExamples.lean) checks a five-position example. Two groups must each receive one rank of each active role and the fifth place must remain unused. There are $2\cdot2$ admissible words, each with $2!2!$ preimages. Exactly 16 of the 120 permutations pass.

## 2. Charge one instruction per address

A history $h$ is a complete proposal. It specifies a partial word $f_h$ and a set $B_{hi}$ of permitted outcomes at each physical schedule address $i$. A single address may be read repeatedly. Its tests must be intersected before evaluating the probability. Two reads requiring the same fair bit to be true have joint probability $1/2$. Conflicting reads have probability zero. Both examples are checked in Lean.

In [Seven.GlobalMatching.expected](Seven/GlobalMatching.lean) we sum over the entire finite schedule space. With independent draws **between addresses**, normalized law $p_i$, and any proposal weight $w_h$, this gives

$$
\mathbb E_s\left[\sum_{h:\,s_i\in B_{hi}\ \forall i}w_h\right]
= \sum_h w_h\prod_i\sum_{a\in B_{hi}}p_i(a).
$$

The formula permits overlapping proposal events. An unrestricted address contributes one. For the capacity argument, the separate theorem `liveCode` requires a comparison proof for any two proposals whose allowed sets overlap at every address. This prevents two simultaneously successful descriptions of the same word from increasing its weight. If different schedules yield the same word, their probabilities contribute to the average.

The theorem `drop_mask` proves that evaluating any payoff on retained ranks has the same sum over all permutations for any two injective placements of those ranks. The proof extends the change of injection to a permutation and reindexes the sum. This applies to a fixed mask chosen before that permutation is revealed. It does not authorize a mask chosen by inspecting the permutation.

### Overlapping tests on one permutation

[Seven.SharedDraw.shared_mass](Seven/SharedDraw.lean) treats several tests on the **same** draw. Suppose a feasible fine profile has groups $g$ and counts $n_{ga}$ of role $a$. Test $i$ groups these via $q_i$ and requests counts $m^{(i)}_{ja}$. If

$$
m^{(i)}_{ja}=\sum_{g:q_i(g)=j} n_{ga}
\quad\text{for every }i,j,a,
$$

then every permutation realizing the fine profile passes all tests. Writing $E_i$ for the event of passing test $i$, Lean proves

$$
\Pr\!\left(\bigcap_i E_i\right)\ \geq
\frac{\prod_g \binom{\sum_a n_{ga}}{(n_{ga})_a}}{\binom{\sum_a n_a}{(n_a)_a}}.
$$

For example, one test can prescribe row counts and another column counts on the same grid of receiving places. A feasible table of role counts in each intersection gives a common fine profile. The bound counts only permutations realizing that table. Other tables may also pass both tests, so the inequality can be strict.

The proof uses `regroup` to split a coarse fiber into fine fibers, `merge` to add their counts, and `shared_subset` to obtain simultaneous acceptance. The theorem `physical_compatible` transfers a compatibility witness to physical tests whenever every permitted profile outcome passes the corresponding physical tests. Both histories retain the same instruction and permutation at each address.

## 3. Pass from proposals to capacity

[Seven.MatchedSchedule.capacity_of_profiles](Seven/MatchedSchedule.lean) takes one instruction and one uniform permutation per address. The permitted group profile can depend on the history and instruction. The theorem derives normalization, substitutes the exact pool law and uses the alignment comparison to construct a separated partial code at each schedule. If the resulting explicit proposal sum at $t$ exceeds one, then $\Theta(C_7)>t$.

[Seven.LayerBound.capacity_of_layers](Seven/LayerBound.lean) replaces that last total-sum hypothesis with local inequalities. Every child belongs to exactly one parent, so summing the inequalities over a layer counts each child once. With $L=10^{24}-1$ the theorem uses

$$
\epsilon=\frac{4+2100(2+294912)(7/5)+294912\cdot124}{10^{40}},
\qquad B=12+4\cdot2100(7/5)+1.
$$

For a scale $S>0$, level-zero mass must be at least $\exp(-SB)$. At each parent the total child weight must dominate its weight times $\exp(S(\log(1+10^{-12})-\epsilon))$. The leaves must be in bijection with the proposed histories, with each leaf weight bounded by the corresponding tested contribution. Lean proves the sum grows above one, including the numerical endpoint comparison. It does not assume independent success of successive layers.

### Instantiation for the combined trial

[Front.capacity_of_front](Seven/FrontLayer.lean) specializes the layer theorem to the exact combined target $3.25885255925$ and the exported menus. [The menu proof](Front.md) verifies normalization and proves a rank invariance result for one fixed masked template in one pool. The address assignment, physical realization and layer estimates remain hypotheses.

### Reservations and conditional probabilities

The [36-pool proof](Reservations.md) takes the sequence of masks for one step as input. It proves that unused ranks return to the queue, counts passing permutations with spares and bounds adaptive sequences of such draws. For the combined trial, the [coupled request proof](Coupled.md) constructs these masks from catalog selections, preserves repeated requests and proves existence of a passing tuple given the role totals. Deriving the selections, labels and totals from legal histories and proving that each physical address is sampled once remain open.

## 4. What remains for the tracker entries

| Entry | Remaining connection to the construction |
|---|---|
| PS2026-9a-rate | Instantiate the address space, legal histories and layer charges for the v8 schedule. Its rate change leaves the scheduling argument in place. |
| Champagne2026-9a-v14 | Prove that a physical address receives one instruction, that reservations and releases implement the proposed rank assignments, and that compatible histories admit the required alignment comparison. |
| PS2026-9a-refit | Transport the v14 realization through the changed probabilities and prove the weighted local extension inequalities. |
| PS2026-9a-ternary and the [996-node trial](../matching-ten-graph/) | Connect the exported trees and signature tables to the same physical model, including the new factor choices. Prove the initial and terminal charges and the extension inequalities for the resulting schedule. |

In particular, the interface requires every independent permutation to appear only once. A reused permutation must retain all tests on that single draw. The numerical balance equalities alone do not construct such an address map. If an outcome imposes several group constraints, one must justify their representation as a single permitted profile or use the more general `capacity_of_tests` theorem. The shared-draw result supplies a sufficient condition. For the [combined Kamieth v2 trial](../experiments/kamieth-tree/), we still need to construct feasible fine counts for the actual histories, prove that they imply all physical tests, and justify the layer estimates.

## Reproduce

From the repository root with elan installed, use Lean and Mathlib 4.36.0 as pinned by the project.

```sh
cd C7Lean
lake exe cache get
sh check_matching.sh
```

The [check script](check_matching.sh) builds all four entry points and runs `leanchecker` on each of the 18 matching modules separately. A full `lake build` also checks the earlier modules. The new theorems report only `propext`, `Classical.choice` and `Quot.sound`. The separate finite certificate uses compiled decisions for some checks. Those checks are not premises imported by the general matching proof.

OpenAI Codex assisted with formalization, testing and documentation.
