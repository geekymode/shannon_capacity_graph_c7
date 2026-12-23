# C7 iter52 Lean verification

Status: **partial formalization**. Do not describe this package as an unconditional Lean proof of the capacity bound.

## Build

Use Lean 4.36.0 and Mathlib v4.36.0. From this directory run

    lake exe cache get
    lake build Check52

For a sequential replay from source after dependencies are available run

    lake env sh build.sh

The Lean computation uses data.txt directly. No Python process computes the answer on behalf of Lean. To compare the input with the schedule, run the following in this folder. It downloads only the pinned JSON and checks its digest.

    python3 compare_input.py

## What to inspect

- Seven/Capacity.lean and Seven/Conversion.lean define the capacity of a graph from codes in its strong powers. Shannon.Partial.capacity_gt proves the strict bound for a separated partial code with weight greater than one.
- Iter52.lean computes public parity masses, 11 pairs of weights per round, the 236-node private tree library and all 18 terminal weights using natural-number fixed point arithmetic. It rounds in a different order from the Python checker.
- Geometry52.lean and Proof52.lean check the input seed data, label rules, public row separation, schedule shapes and integer terminal excess. These concrete computations use native_decide, which relies on the Lean compiler and native evaluation. They do not by themselves establish that the abstract checks imply a physical code.
- Families52.lean proves product, separation and mass lemmas and conversion of separated pattern lists to a graph capacity bound.
- Placement52.lean proves the generic shared-public, disjoint-private placement theorem Iter52.attach.
- Rules52.lean proves local product-union, weight and parity partition lemmas. Seed52.lean connects the base-seven digit test to actual nonadjacency in the cycle graph and proves the leaf weight estimate.
- Terminal52.lean proves Iter52.assemble for the actual 18 terminal rows. Its three inputs are realizations of the three terminal trees. Check52.lean prints the statement, axiom dependencies and integer calculation.

## Remaining proof obligation

Construct three Iter52.Realizes objects on finite nonempty coordinate types, one for each final tree. Each must supply partial-word families for the labels, pairwise separation within each family, cross-separation for every required label edge, and lower weight bounds at 325885709172 / 100000000000.

In particular the missing induction must connect the public parity mask computation to the public projections of concrete words, transport ordinary parity through reassociation of tree intervals, and iterate the placement and rounding lemmas for all 52 rounds. The current executable local tests and general lemmas have not been linked by this induction. There is no assumed existence axiom. The realization arguments appear explicitly in the theorem statement.

The data generator and its JSON-to-text mapping are outside Lean. Source construction and upstream arithmetic checks by Jason Champagne and collaborators, pinned to c59c1cd47f37592ab201237984a53ed03434d751. The schedule and Lean work are computational refinements assisted by OpenAI Codex.
