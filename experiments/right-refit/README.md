# Refining Champagne’s right branches for the seven-cycle

**Rethna Pulikkoonattu and Pavan Shivaram · 22 December 2026**

We propose the provisional lower bound

$$
\Theta(C_7)>\frac{3258853065740000000000000000000}{10^{30}}=3.25885306574.
$$

The decimal is exact. The increase over [Jason Champagne’s right-branch construction](https://github.com/champagnej/c7-matching-9a/tree/77c94e0da00b95dc0ab53ecc6358930acce7bb32/right-branches) at $3.25885306028001$ is $5.45999\times10^{-9}$. The increase over [our previous trial](../kamieth-tree-polish/) is $5.0642\times10^{-7}$. The [global matching argument](#proof-scope) remains conditional.

## What changes

In a product of seven-cycles, two words are distinguishable when one coordinate puts their symbols at cyclic distance at least two. Champagne reuses an already constrained pair of positions on a right branch. This can enlarge a local list, but every pair that previously relied on those positions for separation needs checking. We retain his three levels of 9, 11 and 72 lists, 35 right-branch records, 1,277 operations, private trees and conditional splits.

[apply.py](apply.py) makes two changes to the geometry.

1. Extend the 340-node public refinement graph to the 1,294-node graph of our [previous trial](../kamieth-tree-polish/), which builds on [Felix Kamieth’s v2 construction](https://github.com/brainsandmolecules/shannon-c7-9a/tree/32e990195b273c6f06d80fec1907b44c5afac74e/v2). The original nodes form an identical prefix. The extra nodes allow finer choices when a public block is expanded.
2. In paired queries 41 and 42 (zero-based), replace $(25,w,9)$ by $(23,w,9)$ for $w=8,9$ respectively. The definition of tree 23 agrees in both inputs. We import its two 12-word lists, bringing the custom list count from 257 to 259.

We hold all policy, variant and mode masses fixed. We solve the balance equations numerically for two 72-entry vectors $x,u$, then encode their entries with denominator $D=10^{30}$. Only those vectors and the threshold change in the [schedule update](weights.json). The exact replay starts from those integers and requires no optimizer.

## Exact check

For a signature $s$ of at most two types, let $v_s$ be its table weight and $c_s$ its positive integer multiplier. Write $d_t$ for demand of type $t$ and $\bar t$ for its partner. The check requires supply to equal demand for every type. With $T=\sum_s c_s v_s$, $G=10^{45}$ and $x_t$ the integer numerator, the ratio tested is

$$
R_s=\frac{T}{c_sG^6}\prod_{t\in s}\frac{D d_t}{(d_t+d_{\bar t})x_t}.
$$

Repeated types contribute twice, both to supply and to the product. In fact the smallest margin occurs at the repeated signature `((111, 1), (111, 1))`. Across 1,045 signatures,

$$
\min_s\left\lfloor 10^{35}(R_s-1)\right\rfloor=44587213884210316049595150>10^{23}.
$$

The direct verifier, packed arithmetic audit and independent per-word expansion agree on the minimum and on the SHA-256 of the hexadecimal total, `4409fc75daf429d5980a38a1be9b8deedb8e5466794c19d33ecef676e343bea5`. The [replay log](replay.log) collects the stage outputs. They cover 56,083 pair comparisons, 46,198 right-subtree comparisons, public contacts at widths 10 and 11, 72 balance equalities and 21 direct inequalities.

## Verification

From the repository root, choose a new output directory. Use Python 3.11 or later with assertions enabled, Git, curl, shasum, tar, a C11 compiler and Lean via elan. The script retrieves the pinned [Nazeeh Abdul-Hadi matching framework](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching), Kamieth and Champagne sources. It applies Champagne’s precision patch, rebuilds the tables and checks the [input hashes](SHA256SUMS).

```sh
sh experiments/right-refit/replay.sh /tmp/c7-right-trial
cd /tmp/c7-right-trial/RightLean
lake exe cache get
lake build
sh check_matching.sh
```

## Proof scope

[generate.py](generate.py) emits a finite Lean certificate. The kernel checks the threshold comparisons and strict margins. The balance and ratio computation uses `native_decide` on the supplied table, which trusts native evaluation. The external programs establish the correspondence between that table and the construction.

[instantiate.py](instantiate.py) generates a separate [C7Lean](../../C7Lean/) instance with the new schedule and coupled requests. It charges the full 24,020-letter allowance in both the boundary and the loss term. The [build and kernel replay log](matching.log) records successful replay of all 22 modules with `leanchecker`. The original instance remains available for reproducing the earlier result.

The [conditional capacity theorem](../../C7Lean/EndToEnd.md) still requires a physical realization of legal histories, separation for compatible histories and the initial, continuation and terminal estimates for that realization. Independent review remains open.

Antigravity (Gemini) assisted with testing combinations and the equilibrium model. OpenAI Codex assisted with the refit, exact replay, Lean checks and documentation.
