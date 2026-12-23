# Dual right-branch arms, width-3 prefixes, and full 3-level optimization for the seven-cycle

**Rethna Pulikkoonattu and Pavan Shivaram · 22 December 2026**

We propose the provisional lower bound

$$
\Theta(C_7)>\frac{3258853194027800000000000000000}{10^{30}}=3.2588531940278.
$$

The decimal is exact. The increase over [Jason Champagne’s right-branch construction](https://github.com/champagnej/c7-matching-9a/tree/77c94e0da00b95dc0ab53ecc6358930acce7bb32/right-branches) at $3.25885306028001$ is **$1.3374779\times10^{-7}$** ($24.5\times$ larger than our earlier [right-refit](../right-refit/) at $3.25885306574$, and $+1.2828388\times10^{-7}$ over our $3.25885306574392$ cut). The [global matching argument](#proof-scope) remains conditional.

## Mathematical formulation and techniques

We retain the exact **4-region / 24,020-letter** physical placement, both public joins (`10 = [7,3,0,1]`, `11 = [8,3,0,1]`), all 30 private conditional splits, and the 8,704-bit packed radix (`max degree = 432 <= 600`) of Champagne’s right-branch construction, together with the 1,294-node public refinement DAG and paired queries 41/42 `(23, 8, 9)` & `(23, 9, 9)` from our [previous combined trial](../kamieth-tree-polish/). Five structural and optimization improvements produce the $+1.337\times10^{-7}$ jump:

1. **Width-$k=3$ right-branch prefixes (and exact MILP selection).** Champagne’s `arms.json` restricted right-branch prefixes to $k \in \{1, 2\}$. Because $P_3 - N_3 \approx +0.0703$ far exceeds $P_2 - N_2 \approx +0.0452$ while still fitting inside a 15-leaf tree via $10 + 3 + 2 = 15$ (using $PQ_1[10]$ on the left spine and $PQ_1[3]$ on the right branch), exact HiGHS MILP optimization over the pairwise chunk-separation constraints selects $k = 3$ across nearly all high-sensitivity Level-1 and Level-2 lists ($PQ_1[3]$ alone now carries $>1.0\%$ of total partition weight $Z$).
2. **Dual right-branch arms within the same 4-region / 24,020-letter budget.** In Champagne’s allocation, each of the 8 addresses reserves 4 regions of $35 + 3\cdot 34 = 137$ five-letter groups ($2100 + 8\cdot 4\cdot 5\cdot 137 = 24{,}020$ letters). Any Level-2 list with $e \le 3$ edited columns and $r$ right-branch arms uses $e + r$ regions: assigning regions $0,\dots,e-1$ to the left-spine calls and regions $e,\dots,e+r-1$ to the right-branch calls keeps $e + r \le 4$ for every list—allowing **both** edited columns of every 2-edited-column Level-2 list (`e = 2, r = 2`) to receive right-branch arms without adding a single letter to the 24,020-letter copy extent. Level 1 keeps $e \le 2$ and $r \le 1$ ($2 + 1 = 3$ subregions per region).
3. **Adjoint-backpropagated DP over all 3 levels (`[10, 11, 78]` lists, 93 arm records).** Adding width 10 to Level 0 (`9 -> 10` lists) exposes $PQ_0[10]$ to Level 1. On Level 2, we add all 6 previously omitted active private shapes (`(6,9,2,25)`, `(23,9,9)`, `(23,8,9)`, `(7,9,1,25)`, `(5,9,27,46)`, `(6,8,2,25)`), upgrade all 25 previously unedited `changes == []` Level-2 lists to dual-arm 15-leaf recursive trees, expand the two high-weight closed terminals `(24,27,3,21)` ($4.72\%$ of $Z$, $+1.63\times10^{-8}$) and `(29,20,2,21)` ($3.78\%$ of $Z$, $+1.27\times10^{-8}$) from private span 32 to 37 ($\le 40$), and alternate exact backward sensitivity passes across Levels 0, 1, and 2.
4. **Joint constrained L-BFGS-B refit.** Holding all offer policies and 46 mode masses fixed (preserving `base.json` SHA-256 `b7cc9c83...` byte-for-byte), we jointly optimize all 41 multi-option request policies, all 59 variants (842 simplex parameters), and the 72 balance variables $x, u$, pushing the equilibrium root to $3.258853194029870$ before conservative integer rounding to $3.2588531940278$.

| Stage / quantity | Champagne `right-branches` | Our `right-refit` | This work (`dual-right-arms`) |
|---|---:|---:|---:|
| Exact threshold | `3.25885306028001` | `3.25885306574` | **`3.2588531940278`** |
| Gain over Champagne | — | `+5.46e-9` | **`+1.3375e-7`** |
| Recipe lists `[L0, L1, L2]` | `[9, 11, 72]` | `[9, 11, 72]` | **`[10, 11, 78]`** |
| Right-branch arm records `[L1, L2]` | `11 + 24 = 35` | `11 + 24 = 35` | **`10 + 83 = 93`** |
| Right-subtree comparisons / ops | `46,198` / `1,277` | `46,198` / `1,277` | **`152,920` / `5,626`** |
| Max polynomial degree (cap 600) | `412` | `412` | **`432`** |
| Copy extent / radix bits | `24,020` / `8,704` | `24,020` / `8,704` | **`24,020` / `8,704`** |

## Exact zero-float checks

All six zero-float checkers pass (`replay.log`):
- `structure.py` (unmodified): `10 + 11 + 78` lists, `22 + 102` edited columns, `116 + 373` sites, max spans `(34, 35, 37) <= (34, 35, 40)`, endpoint cost $2488484271 / (25\cdot 10^{38}) < 10^{-30}$, and all 30 private splits by complementary counting.
- `geometry_arms.py`: `56,083` base pairs, `2,790 + 2,411 + 24,862` recursive pairs, `152,920` joint right-subtree chunk comparisons across `5,626` arm operations, `24,020`-letter allocation, and $7^{3000} < 2^{8704}$.
- `contact_check.py` (unmodified): public widths 10 and 11, 13 contact polynomials and 56 directed edges each.
- Direct verifier (`verify.py`), independent C-scanned packed arithmetic (`audit_modes.py`), and independent per-word expansion (`expand_modes.py`) agree identically on:
  - Total hexadecimal SHA-256: `423ab61842d440c39f7b1aaf7634bd86387e833e9bd836cc45d064e466aa7c00`
  - Minimum over all 1,045 gain floors (at `((110, 1), (110, 1))`):

$$
\min_s\left\lfloor 10^{35}(R_s-1)\right\rfloor = 20672067980635805391089664 > 206\times 10^{23}.
$$

  - 72 balance equalities, finite endpoints ($\log W / S \ge 9.999986\times 10^{10}$, $n/S \le 4.804\times 10^{28}$), and 21 direct inequalities.

## Verification

```sh
sh experiments/dual-right-arms/replay.sh /tmp/c7-dual-right-arms
cd /tmp/c7-dual-right-arms/RightLean
lake exe cache get
lake build
sh check_matching.sh
```

## Proof scope

- [generate.py](generate.py) produces `Certificate.lean`, where Lean 4 kernel reduction (`decide +kernel`, zero axioms) verifies `beatsChampagne`, `beatsRightRefit`, `beatsPrevious`, and `strictMargins` (`[propext, Quot.sound]`), while `balanceAndRatios` checks the exported signature table via `native_decide`.
- [instantiate.py](instantiate.py) builds a standalone 22-module Lean 4.36.0 instance of [C7Lean](../../C7Lean/) at the exact threshold `32588531940278 / 10000000000000` charging the full `24,020`-letter allowance in both boundary and loss terms. All 22 modules passed `lake build` (4,693 jobs) and independent `leanchecker -v` replay ([matching.log](matching.log)) with standard axioms `[propext, Classical.choice, Quot.sound]` only.
- The [conditional capacity theorem](../../C7Lean/EndToEnd.md) remains provisional (`*`): deriving the concrete physical history realization, separation of compatible histories, and initial/continuation/terminal weight estimates over $C_7^{\boxtimes n}$ from the exported schedule remains open to independent mathematical review.

Google DeepMind Antigravity (Gemini) assisted with the adjoint-DP + HiGHS MILP optimizer, dual right-branch arm design, joint L-BFGS-B refit, zero-float verification, and Lean 4.36.0 replay.
