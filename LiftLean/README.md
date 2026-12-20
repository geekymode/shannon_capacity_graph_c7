# Finite checks for the 205-node matching certificate

The exported files are standalone replacements for the analogous earlier tables. They reuse the earlier namespaces, so load them in separate Lean invocations. These commands run from the repository root with Lean 4.36 and the Mathlib dependencies of C7Lean.

```sh
./LiftLean/check_exports.sh
cd C7Lean
lake exe cache get
lake env lean ../LiftLean/Seven/Dag.lean
lake env lean -j1 ../LiftLean/Seven/Balance.lean
```

To work offline after installing the Lean dependencies, pass the absolute path to the upstream matching archive as the first argument to check_exports.sh. It validates the digest and regenerates both modules in a temporary directory.

Dag.lean checks the exported graph, including 205 nodes, 1,292 internal tests and 207 specified root separations. Balance.lean checks the arithmetic of the 295 exported signature rows including the minimum floor and 36 role balances. Positive and negative parts of the signed corrections are represented separately. Only finite data are exported. The relationship between that data and the operational construction still relies on the upstream checker and mathematical proof.

The original C7Lean project retains its own earlier threshold. Its conditional capacity theorem cannot be cited as an unconditional proof of this result.

[Lean verification output](verified.log) covers both finite checks. The generated provenance comment retains the original working directory name `matching-recheck-9a`. The corresponding inputs are in [matching-lift-9a](../matching-lift-9a/) in this repository.
