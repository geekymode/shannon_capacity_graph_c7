# From coupled requests to pool reservations

**Rethna Pulikkoonattu and Pavan Shivaram**

The [36-pool counting argument](Reservations.md) starts with a sequence of Boolean masks. Where do the masks come from? For the [combined trial at 3.25885255925](../experiments/kamieth-tree/), Lean now constructs them from selected catalog requests and proves that the number of reserved ranks consumed in each pool equals the requested multiplicity. The proof takes the choices of requests and their role labels as inputs. Deriving them from legal channel words remains open.

## 1. Check the choices and weights

[CoupledData.lean](Seven/CoupledData.lean) adds 43 paired queries, 24 local classes and 46 mode records to the [107 menus](Front.md). The 107 menus and 43 pairs give 150 catalog entries. Together with 24 local classes they fit within the 192 available policy indices. [Coupled.manifest](Seven/Coupled.lean) checks the size limit and verifies that each catalog request uses at most three public parents.

Some offers split into several modes. Suppose an ordinary offer has mass $w$ and the modes charged to it have masses $v_1,\ldots,v_k$. The residual mass is $w-\sum_j v_j$. Lean checks that the charge never exceeds $w$ and that each resulting distribution has total mass $10^{42}$. [ModeLaw.lean](Seven/ModeLaw.lean) proves that summing by **source pool** restores each of the 36 original marginal masses. The 172 paired row IDs and 480 local row IDs are disjoint. These are integer IDs in the export. Their distinctness alone does not establish distinct physical addresses.

## 2. Compile the reservation masks

Each copy has six sites. At each site the input is either absent or one catalog request. For ordinary rows with a distinguished position, remove that position. For a pair, remove both distinguished positions, starting with the larger index. For a variant, omit starred parents. Keep public pool IDs 1–18 and 101–118 and preserve repeated occurrences.

Two [kernel-checked examples](Seven/MatchingExamples.lean) use zero-based indices.

| Choice | Factors | Removed | Public demand |
|---|---|---|---|
| Menu 6, row 1 | `[1,110,110]` | Position 0 | `[110,110]` |
| Paired query 32 | `[6,8,2,23]` | Positions 1 and 0, then private tree 23 | `[2]` |

For each pool, [Compile.lean](Seven/Compile.lean) encodes a copy, site, policy and ordinal as one of $n\cdot6\cdot192\cdot3$ positions. A bit is set exactly when its policy is selected and its ordinal is below the pool’s multiplicity in the request. Padding brings the width to $4096n$ per child.

Let $X$ be the list of children, $P_{xas}$ the public demand list for child $x$, copy $a$ and site $s$, and $k_i$ the public ID of pool $i$. Theorems `exact_load` and `demand_eq` give

$$
d_i=\sum_{x\in X}\sum_{a=1}^{n}\sum_{s=1}^{6}
\operatorname{count}(k_i,P_{xas}).
$$

Thus the first example consumes two ranks in pool 110. The theorem `reserve` proves that starting with $d_i+4096n$ ranks suffices, that no consumed rank repeats and that exactly $4096n$ ranks remain.

## 3. Match the roles

[RoleTrace.lean](Seven/RoleTrace.lean) takes a role in $\{0,1\}$ for each consumed occurrence. The theorem `histogram` sums these labels in child order. If each destination profile requests exactly those two totals in its pool, `realizable` proves that at least one tuple of permutations passes all the prescribed group tests.

Let $E$ be the passing tuples, $\Omega$ all tuples, and $f$ a continuation value. If $f(e)\geq b$ for every $e\in E$, then `extension_mass` gives

$$
\frac{1}{|\Omega|}\sum_{e\in E} f(e)\ \geq\ \Pr(E)b.
$$

The [step law](Seven/StepLaw.lean) computes the fraction $\Pr(E)$ with the spares included. The continuation bound $b$ is a hypothesis.

## Remaining work

The construction must show how a legal history selects requests and role labels, emits each paired query once and fixes its choices before the draws it constrains. It must identify the physical addresses, enforce reuse of shared draws and prove the profile counts from the actual layer multiplicities. The proofs of separation and of the initial, continuation and terminal estimates are still needed for the [conditional capacity theorem](Seven/FrontLayer.lean).

## Reproduce

From the repository root with the pinned Lean and Mathlib 4.36.0 dependencies, run

```sh
sh experiments/kamieth-tree/replay.sh
cd C7Lean
lake exe cache get
sh check_matching.sh
lake build
```

The numerical replay regenerates the row manifest before comparing [CoupledData.lean](Seven/CoupledData.lean) byte for byte. With an existing audited trial, run `python3 generate_coupled.py --check TRIAL` from `C7Lean`. Omit `--check` to regenerate the file. The [exporter](generate_coupled.py) verifies SHA-256 digests for the schedule, base and row manifest. The JSON translation remains external to Lean.

The catalog and mode checks use `decide +kernel`. The separate numerical certificate uses compiled decisions for the packing and balance checks. OpenAI ChatGPT and Codex assisted with formalization, verification and documentation.
