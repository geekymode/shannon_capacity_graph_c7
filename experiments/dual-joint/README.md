# Joint optimization of the dual right-branch schedule

**Rethna Pulikkoonattu and Pavan Shivaram · 22 December 2026**

We propose the provisional bound

$$
\Theta(C_7)>\frac{3258853197829170000000000000000}{10^{30}}=3.25885319782917.
$$

This is an exact increase of $3.80137\times10^{-9}$ over our [dual-arm construction](../dual-right-arms/) at $3.2588531940278$ and $1.3754916\times10^{-7}$ over [Jason Champagne’s right-branch construction](https://github.com/champagnej/c7-matching-9a/tree/77c94e0da00b95dc0ab53ecc6358930acce7bb32/right-branches) at $3.25885306028001$.

## What changed

The earlier construction determines which local words can be used together. The schedule controls how often each choice is made. A choice can supply one type of request while consuming capacity needed by another. Changing the probabilities can improve the least margin even when every word stays fixed.

We retained the 1,294-node public refinement graph, the three levels of 10, 11 and 78 lists, all 93 arm records and the 24,020-letter allocation. Comparing the [previous schedule](../dual-right-arms/schedule.json) with the [new schedule](schedule.json) gives the following changes.

| Quantity | Entries changed | What stays fixed |
|---|---:|---|
| Policy menus | 41 of 107 | Available choices and total mass in each menu |
| Variant masses | 59 of 59 | Variant words and their policy assignments |
| Mode masses | 46 of 46 | Mode identities |
| Balance vectors $x,u$ | 72 of 72 in each | Type indices and denominator $10^{30}$ |

## Search and exact check

The [optimizer](search/active.py) transfers probability between choices within a group. For a menu, a transfer adds mass to one choice and removes the same amount from another. For modes, unused budget can also supply mass. Each trial step solves the balance equations again. Sequential least squares programming (SLSQP) selects constrained transfers using the resulting objective and gradient.

The search stopped after 23 of 40 possible outer steps. Some inner solves reached their iteration limits. No optimality claim follows. To explore the numerical search, run [search/deeper.py](search/deeper.py) by absolute path from the `anc` directory of a [parent replay](../dual-right-arms/#verification) with NumPy and SciPy installed. The output can depend on the solver version.

Verification starts from the integer schedule. We use the [signature ratios](../right-refit/#exact-check) and test every signature, including repeated types. The minimum occurs at `((15,1),(6,0))` and satisfies

$$
\min_s\left\lfloor10^{35}(R_s-1)\right\rfloor
=723495400956947692977277752>10^{23}.
$$

The direct verifier, packed arithmetic audit and independent per-word expansion agree on this minimum and the SHA-256 digest of the hexadecimal total, `246d9965c02a09393b8e1f0ca8e9072ab5b4d240038e2ae4dfc24acbc9064afb`. The [evidence](evidence.txt) includes the 72 balance equalities and 21 direct inequalities.

## Verification

Use Python 3.11 or later with NumPy, SciPy and gmpy2, Git, curl, shasum, tar, a C11 compiler and Lean via elan. Run from the repository root with assertions enabled and choose a new output directory.

```sh
sh experiments/dual-joint/replay.sh /tmp/c7-dual-joint
cd /tmp/c7-dual-joint/RightLean
lake exe cache get
sh check_matching.sh
```

The [replay script](replay.sh) pins the upstream revisions, rebuilds the geometry and evaluates the schedule. [SHA256SUMS](SHA256SUMS) records the input and total hashes.

## Proof scope

The [finite Lean check](generate.py) verifies the exact increment, threshold comparisons and strict margins by kernel reduction. The balance and ratio theorem uses `native_decide` on the externally generated table and trusts native evaluation. The [matching instance](instantiate.py) uses the new threshold and the full allocation. All 22 matching modules passed [kernel replay](matching.log).

The [conditional capacity theorem](../../C7Lean/EndToEnd.md) still requires physical realization of legal histories, separation for compatible histories and the initial, continuation and terminal weight estimates. The lower bound remains provisional.

OpenAI Codex assisted with optimization, arithmetic checks, Lean replay and documentation.
