# Counting 36 pools with reservations and releases

**Rethna Pulikkoonattu and Pavan Shivaram**

The [menu proof](Front.md) checks how to choose an instruction before exposing the ranks. The next question is what happens when several children reserve positions in the same pool and return unused ones. Lean proves the allocation rule, the exact fraction of successful draws for a fixed trace, and a bound for a finite tree of successive draws. Applying these theorems to the [combined trial](../experiments/kamieth-tree/) still requires a construction of its traces and histories.

## 1. Reserve a prefix and return unused ranks

In [Reservations.lean](Seven/Reservations.lean), a trace specifies a Boolean mask for each child and each of 36 pools. Within a step these masks are fixed before the pool permutations are drawn. For $n$ copies the template provides $6\cdot192\cdot3n=3456n$ slots, corresponding to six sites, up to 192 policies per site and three positions per policy. Padding with false bits brings the reserved width to $s=4096n$.

A true bit consumes the corresponding rank. A false bit returns it ahead of the untouched suffix, preserving order. As a small [kernel-checked example](Seven/MatchingExamples.lean), consider two children with the same mask of width four.

| Child | Reserved prefix | Consumed | Queue after release |
|---|---|---|---|
| First | 0, 1, 2, 3 | 0, 2 | 1, 3, 4, 5, 6, 7 |
| Second | 1, 3, 4, 5 | 1, 4 | 3, 5, 6, 7 |

If $d_i$ is the total number of true bits in pool $i$, start with $d_i+s$ ranks. After each child the queue length equals the remaining demand plus $s$. Thus every reservation fits, no rank is consumed twice, and exactly $s$ ranks remain. Theorems `allocation`, `ranks_ok` and `enough` prove these statements.

The theorem `compress` shows that replacing the consumed positions by consecutive positions preserves the sum of **any joint payoff** over the tuples of permutations. It extends each injective placement to a relabeling and reindexes the sum once per pool. Several tests may inspect the same draw.

## 2. Count passing permutations

Each consumed rank carries one of two roles. A spare has label $\bot$. Write $r_{i0},r_{i1}$ for the supplied role counts, with $r_{i0}+r_{i1}=d_i$. For each destination group $j$, let $m_{ij0},m_{ij1},m_{ij\bot}$ be its requested counts and $m_{ij}$ their sum. The hypothesis is that $\sum_j m_{ijt}=r_{it}$ for both active roles $t$. The spare count then follows by subtraction.

For the uniform draw of one full permutation per pool, [step_count](Seven/StepLaw.lean) and [probability](Seven/Adaptive.lean) give

$$
\Pr(\mathrm{pass})=
\prod_{i=1}^{36}
\frac{\displaystyle\prod_j \binom{m_{ij}}{m_{ij0},m_{ij1},m_{ij\bot}}}
{\displaystyle\binom{d_i+s}{s}\binom{d_i}{r_{i0},r_{i1}}}.
$$

The denominator chooses spare positions, then distributes the active roles. The numerator counts assignments within each prescribed group. If the physical model requires a separate spare group, its profile must prescribe only spares there. That group contributes a factor of one.

## 3. Allow later steps to depend on earlier outcomes

[Tree and adaptive](Seven/Adaptive.lean) model nested conditional averages. A failed draw contributes zero. Each successful draw may have a different continuation, including different masks and profiles for the next step. If the conditional pass fraction is at least $q_k\geq 0$ at every node of level $k$ and each leaf contributes at least $b\geq 0$, induction gives

$$
\text{root average}\ \geq\ b\prod_k q_k.
$$

This uses a uniform lower bound at each level. It allows the success events at different levels to be dependent.

## Remaining hypotheses

The [coupled request proof](Coupled.md) now constructs masks from selected catalog requests. We still need to derive those selections and their role labels from legal histories, prove that the physical pool sizes and role totals agree, and show that the schedule implements these averages without resampling a shared address. We must also prove separation for compatible histories and the initial, growth and terminal estimates in the [conditional layer theorem](Seven/FrontLayer.lean). The new counting lemmas do not by themselves discharge those hypotheses.

## Reproduce

From the repository root with Lean and Mathlib 4.36.0, run

```sh
cd C7Lean
lake exe cache get
lake build Seven.Adaptive Seven.FrontLayer
sh check_matching.sh
lake build
```

The check script replays each of the 18 matching modules with `leanchecker`. The new counting theorems report only `propext`, `Classical.choice` and `Quot.sound`. The menu checks use kernel reduction. The separate finite packing and balance certificate still uses compiled decisions.

OpenAI ChatGPT and Codex assisted with formalization, checks and documentation.
