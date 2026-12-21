# Conditional product splits for the seven-cycle

Joint work by **Rethna Pulikkoonattu and Pavan Shivaram**. The conditional product-split certificate gives the provisional lower bound $\Theta(C_7)>3.25885212735487616$. The increase over the preceding 42-tree certificate is exactly $21923810/10^{17}$.

The plan uses 43 coupled groups, 77 ordinary policies and 14 private trees. Relative to the [earlier 14-tree plan](https://github.com/geekymode/shannon_capacity_graph_c7/tree/e187175d1f9d10c082ff6de027b466487f712ac6/matching-lift-9a), the coupling list, private library, tags and left indices are unchanged. The refinement graph expands from 205 to 330 nodes. The policies, both 36-entry vectors and the target change. The graph has 56 physical leaves, 2,374 internal tests and 207 specified root comparisons.

The replay reproduced the certificate byte for byte. The audits covered 417,282 coarse choices, 5,818,121 expanded choices, 36 balance equations and 21 direct inequalities. The minimum relative gain floor at scale $10^{35}$ is 102171081194597086197335 at the empty signature, above the required $10^{23}$.

## Reproduction

Run from the repository root with Python 3.11+, a C11 compiler and the dependencies described in the [earlier certificate](../matching-lift-9a/).

```sh
sh matching-split-9a/replay.sh
sh SplitLean/check_exports.sh
cd C7Lean
lake exe cache get
lake env lean ../SplitLean/Seven/Dag.lean
lake env lean -j1 ../SplitLean/Seven/Balance.lean
```

The [replay log](replay.log) records the computational checks. The [Lean log](../SplitLean/lean.log) covers the exported graph and integer arithmetic. Extraction and the application of the matching argument remain outside those proofs. The earlier conditional theorem uses a different target.

This refinement builds on [Felix Kamieth’s work](https://github.com/brainsandmolecules/shannon-c7-9a/tree/d067644b6138c1f1d15a3d10216b6b74e6eca7af) and [Nazeeh Abdul-Hadi’s matching construction](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching). OpenAI Codex assisted with verification and documentation.
