# Lean 4 verification of seven-cycle codes

The formalization has two distinct conclusions. [Seven.Five.rate](Seven/Five.lean) proves the unconditional benchmark $\Theta(C_7)\ge 367^{1/5}$. For the stronger [coupled matching certificate](../matching-coupled-9a/), Lean checks components and proves a **conditional** reduction to a counting estimate. The bound $\Theta(C_7)>3.25885212577686563$ remains computer-assisted. A successful build does not prove this decimal inequality end to end.

## Matching schedules

[Global matching in Lean](GlobalMatching.md) covers the exact one-pool law, uniform rank restrictions, the joint probability of shared instructions, a [lower bound for overlapping tests on one permutation](Seven/SharedDraw.lean), and a local extension criterion for the seven-cycle. The conditional theorem [Seven.LayerBound.capacity_of_layers](Seven/LayerBound.lean) requires a concrete proposal tree with comparison and weight bounds. The [combined trial](Front.md) instantiates the rate (`3.25885255932`) and all 107 menu distributions. The [36-pool argument](Reservations.md) counts passing permutations for a supplied reservation trace and bounds successive conditional averages. The [coupled request proof](Coupled.md) compiles reservation masks, counts repeated requests and proves feasibility given matching role totals. The [end-to-end bridge modules](EndToEnd.md) (`TernarySoundness`, `StirlingBridge`, `AdaptiveCapacity`, `EndToEnd`) prove ternary box-packing soundness, non-asymptotic Stirling/multinomial entropy bounds (`log_chance_ge`), multi-layer `CoupledTree` compilation to `Shannon.capacity C_7`, and ternary-box-to-`Shannon.Partial` soundness. The numerical certificates still need the concrete proposal history and physical weight estimates. Run `sh check_matching.sh` from this directory to build and replay all 22 matching modules via `leanchecker -v`.

## Build and inspect

Install [elan](https://github.com/leanprover/elan), then run these commands from the repository root.

~~~sh
cd C7Lean
lake exe cache get
lake build
~~~

[lean-toolchain](lean-toolchain) selects Lean 4.36.0. [lake-manifest.json](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and its dependencies. All generated Lean files are checked in. The build requires no Python or certificate download. [Seven.lean](Seven.lean) imports the results and prints their axiom dependencies. See the [build log](verified.log).

## What the theorems say

| Question | Result and scope |
|---|---|
| What is a zero-error code? | [Capacity](Seven/Capacity.lean) defines a safe code by requiring each pair of different messages to differ in at least one coordinate by two nonadjacent symbols. Capacity is the supremum of all positive-length code rates $M^{1/n}$. |
| Can five uses carry 367 messages? | [Five](Seven/Five.lean) verifies separation of the explicit words from the upstream BPZ seed and derives the capacity bound. It makes no optimality claim. |
| Do the exported components separate? | [Dag](Seven/Dag.lean) proves safety of 202 nodes and separation of 207 specified root pairs. It also checks the count of 987 internal comparisons. Python selects the obligations. |
| Do the supplied counts balance? | [Balance](Seven/Balance.lean) checks 295 distinct signatures, their total mass, 36 positive supply-demand equalities, and the exact gain floors. [Margin](Seven/Margin.lean) and [Checked](Seven/Checked.lean) turn these inequalities into a weighted log-gain estimate. |
| How are words distinguished and counted? | [Alignment](Seven/Alignment.lean) constructs separated partial codes given pairwise replay proofs. [Independent](Seven/Independent.lean) factors probabilities for independent choices. [Types](Seven/Types.lean), [Collapse](Seven/Collapse.lean), [Entropy](Seven/Entropy.lean) and [Loss](Seven/Loss.lean) prove counting identities and bounds on finite-size losses. |
| What would finish the proof? | [Result](Seven/Result.lean) states the remaining hypotheses explicitly in `Seven.of_matching_count`. [Schedule](Seven/Schedule.lean) and [Conversion](Seven/Conversion.lean) provide the averaging and recursive filling arguments. |

### From a local inequality to a global code

For each signature $r$, the verifier compares positive integers $A_r$ and $B_r$ by cross multiplication. Its recorded gain $g_r$ satisfies

$$
g_r=\left\lfloor 10^{35}(A_r/B_r-1)\right\rfloor,\qquad
\min_r g_r=104119154380185826751050>10^{23}.
$$

Thus $A_r/B_r>1+10^{-12}$. For row weights $w_r$ and $Z=\sum_r w_r$, `Shannon.Balance.weighted_margin` gives

$$
\sum_r w_r\log(A_r/B_r)\ge Z/10^{13}.
$$

The missing step is to relate these table weights to actual separated codes. A partial code fixes some coordinates of each message and leaves the rest available for further coding. For a schedule $s$, let $d_{s,i}$ count the fixed coordinates of message $i$. At target $t=325885212577686563/10^{17}$ its weight is $W_s(t)=\sum_i t^{-d_{s,i}}$.

The final theorem assumes a finite family of separated partial codes, a probability distribution $p_s$, numerical side conditions and the explicit lower estimate named `count` on $\log(\sum_s p_s W_s(t))$. The loss estimates make this logarithm positive. Some schedule must therefore have weight above one, and recursive filling gives $\Theta(C_7)>t$.

**Remaining work.** Construct this family from the coupled policies, prove all required pairwise replays, count compatible assignments and prove the `count` estimate with the stated losses. The correspondence between the Python extraction and the mathematical construction also needs a proof. The final theorem does not infer those facts from the signature table.

## Trust and data provenance

The five-coordinate theorem and the exported separation certificate use kernel-checked proofs. Lean’s kernel also checks the integer arithmetic in `Balance.lean`. The theorem `Shannon.Balance.certificate` uses no axioms. The checks use `decide +kernel` in place of `native_decide`. Each of the 36 balance equations is checked separately, then the results are combined. [Checked.lean](Seven/Checked.lean) also proves that the recursive lookup and sum used here agree with zero-default list indexing and summing a mapped list.

The axiom-free result concerns the integer certificate. The real-valued theorem `Shannon.Balance.weighted_margin` uses the standard axioms `propext`, `Classical.choice` and `Quot.sound`. A first build may take several minutes. An axiom listing alone does not reveal a theorem’s premises, so read the statement of [Result](Seven/Result.lean) alongside the log.

To check data provenance, run the following separately from the repository root. Use Python 3.11+, a POSIX shell, tar, curl and cmp.

~~~sh
./C7Lean/check_exports.sh
~~~

The [script](check_exports.sh) checks the SHA-256 digest of [Abdul-Hadi’s pinned source archive](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching), then runs the three generators in a temporary directory. Pass the archive path as its first argument for offline use. The script compares all three generated modules (`Five.lean`, `Dag.lean` and `Balance.lean`) byte for byte, including the proof code.

For the full computational replay, run `./matching-coupled-9a/replay.sh` separately. It requires a C11 compiler and checks the geometry and counts with the upstream programs. These reproducibility tests complement the Lean results. They do not certify that the Python translation is complete.
