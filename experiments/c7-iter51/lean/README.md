# C7 iter51 Lean verification

Status: **end-to-end formalization (with `native_decide` finite checks)**. `Soundness52.lean` discharges all three `Iter52.Realizes` hypotheses of `Iter52.assemble` and proves the closed theorem

```lean
theorem Iter52.unconditional_c7_capacity_gt :
    (325885710741 : ℝ) / 100000000000 < Shannon.capacity (SimpleGraph.cycleGraph 7)
```

with **zero `sorry`**. Concrete finite computations use `native_decide` (relying on the Lean compiler and runtime rather than kernel-only reduction); independent third-party review remains pending.

## Build

Use Lean 4.36.0 and Mathlib v4.36.0. From this directory run

    lake exe cache get
    lake build Check52

For a sequential replay from source after dependencies are available run

    lake env sh build.sh

The Lean computation uses `data.txt` directly. No Python process computes the answer on behalf of Lean. To compare the input with the schedule, run the following in this folder. It downloads only the pinned JSON and checks its digest.

    python3 compare_input.py

## What to inspect

- `Seven/Capacity.lean` and `Seven/Conversion.lean` define the capacity of a graph from codes in its strong powers. `Shannon.Partial.capacity_gt` proves the strict bound for a separated partial code with weight greater than one (standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- `Iter52.lean` computes public parity masses, 11 pairs of weights per round, the 153-node private tree library and all 18 terminal weights using natural-number fixed point arithmetic. It rounds in a different order from the Python checker.
- `Geometry52.lean` and `Proof52.lean` check the input seed data, label rules, public row separation, schedule shapes (51 rounds) and integer terminal excess (`1000000000006684130917092687413294516342360896838228147235355 > 10^60`) using `native_decide`.
- `Families52.lean` proves product, separation and mass lemmas and conversion of separated pattern lists to a graph capacity bound.
- `Placement52.lean` proves the generic shared-public, disjoint-private placement theorem `Iter52.attach` (standard axioms only).
- `Rules52.lean` proves local product-union, weight and parity partition lemmas (standard axioms only). `Seed52.lean` connects the base-seven digit test to actual nonadjacency in the cycle graph and proves the leaf weight estimate (standard axioms only).
- `Terminal52.lean` proves `Iter52.assemble` for the actual 18 terminal rows from three `Iter52.Realizes` inputs.
- `Soundness52.lean` constructs the full realization from first principles: flat public-coordinate reindexing (`Pub k`), associative parity lower bounds, the 294-node public DAG (`pub_realizes`), base/join/call-bit placement (`base_realizes`, `join_empty_realizes`, `join_bits_realizes`), the 153-node private tree library (`trees_realizes`), the 214-row step lemma (`step_realizes`), the 51-round induction (`iterate_realizes`), and the closed theorem `Iter52.unconditional_c7_capacity_gt`.
- `Check52.lean` checks `Iter52.unconditional_c7_capacity_gt` and prints its type, axiom dependencies, and integer calculation. See [lake.log](lake.log) and [fresh.log](fresh.log).

## Trust boundary and axiom audit

`#print axioms Iter52.unconditional_c7_capacity_gt` reports **zero `sorryAx`** and lists:

- The three standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Thirteen `native_decide` axioms for finite ground checks on `data.txt` (`Iter52.calculation`, `Iter52.local_laws`, `Iter52.pubRun_matches`, `Iter52.row_check`, `Iter52.terminal_check`, `Iter52.total_eq`, `Iter52.schedGeom_true`, `Iter52.staticCheck_true`, and the five seed checks `seed_even_len`, `seed_even_odd_sep`, `seed_even_valid`, `seed_odd_len`, `seed_odd_valid`).

`native_decide` evaluates decidable Boolean checks via the Lean compiler and runtime rather than kernel-only reduction. The data generator and its JSON-to-text mapping are outside Lean (verified byte-identical against the pinned schedule via `compare_input.py`). Source construction and upstream arithmetic checks by Jason Champagne and collaborators, pinned to `c59c1cd47f37592ab201237984a53ed03434d751`.
