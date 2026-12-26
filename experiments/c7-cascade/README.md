# Cascade, a lower bound for the Shannon capacity of the seven-cycle

**Provisional result**  Θ(C₇) > 3.25885812132297

This experiment builds on [the 208-row certificate](../c7-pair-trades/README.md). It reuses strongest.json and the two pinned upstream checkers in that directory. All new files are under experiments/c7-cascade. The earlier witness is unchanged.

From the repository root, run the offline verification with Python 3.10 or later.

    python3 -B -I experiments/c7-cascade/replay.py

The replay checks the input digests, runs the integer and decimal checks, compares both outputs with the recorded values and runs the regression tests. Both numerical checks use the same combinatorial compiler. Independent mathematical review and formalization of this extension remain open.

For the [proof argument](cascade/README.md), [control experiment](cascade/comparison.log) and [optional search](cascade/search_cascade.py), use this directory as the working directory for all commands in the stage notes. Only the search needs NumPy. The control experiment can be rerun with the standard library.

    cd experiments/c7-cascade
    python3 -B -I cascade/compare_cascade.py

The stages leading to this witness are [multiple list pairs](multilist/README.md), [public spines](spine/README.md), [public prefixes](horizon/README.md) and [four parity projections](orbit/README.md). The new construction allows calls in both public branches.
