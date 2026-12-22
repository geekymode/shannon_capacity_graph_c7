# End-to-end Lean bridges for ternary packings, Stirling entropy, and coupled reservation trees

**Rethna Pulikkoonattu and Pavan Shivaram**

Building on the [36-pool reservation proof](Reservations.md) and the [coupled request compiler](Coupled.md), four additional zero-`sorry`, zero-`native_decide` Lean 4.36.0 modules close the intermediate mathematical bridges between ternary box packings, non-asymptotic Stirling/multinomial entropy bounds, compiled coupled-request traces, and `Shannon.capacity (SimpleGraph.cycleGraph 7)`.

## Modules

1. **[Seven/TernarySoundness.lean](Seven/TernarySoundness.lean)** (12 theorems):
   - Proves `disjoint_boxes_iff_sep` and `disjoint_word_boxes_sep`: two ternary boxes/words over `{A, D, N, X, Y, *}` are cell-disjoint if and only if they have a separating coordinate pair `{AD, AN, DN, AX, DY}`.
   - Proves admissibility (`X_admissible_sep_AV`, `Y_admissible_sep_DH`), exact leaf dominance (`leaf_dominance_X_weight`, `leaf_dominance_Y_weight`), zero-loss binary lifting (`liftLetter_exact_partition`, `liftLetter_pairwise_sep`, `liftLetter_zero_loss`), and `F/W/Z` equivalence to `N`.
2. **[Seven/StirlingBridge.lean](Seven/StirlingBridge.lean)**:
   - Proves non-asymptotic factorial bounds $n\log n - n \le \log(n!) \le (n+1)\log(n+1) - n$ and exact multinomial/binomial entropy inequalities (`log_multinomial_ge`, `log_multinomial_le`, `log_choose_le`).
   - Proves `log_chance_ge`, lower-bounding `Real.log (Seven.Reservations.chance a r g c)` in terms of empirical Shannon entropy minus explicit $O(\log(N+1))$ finite-sample slack.
3. **[Seven/AdaptiveCapacity.lean](Seven/AdaptiveCapacity.lean)**:
   - Proves `capacity_of_adaptive_tree` and `capacity_of_adaptive_layers`, connecting `Seven.Reservations.Tree` and the 36-pool layer constants (`L = 10^24 - 1`, `loss36`, `boundary`) directly to `t < Shannon.capacity (SimpleGraph.cycleGraph 7)`.
   - Proves `coupled_entropy_step`, linking `Seven.Coupled.extension_mass` directly to `StirlingBridge.log_chance_ge`.
4. **[Seven/EndToEnd.lean](Seven/EndToEnd.lean)**:
   - Defines `CoupledTree`, an inductive multi-layer adaptive tree whose every step is a compiled coupled-request trace `xs : List (Seven.Coupled.Marked n)` certified by its exact role histogram and Stirling entropy lower bound `entropyLower xs g c`.
   - Proves `CoupledTree.to_tree` and `capacity_of_coupled_layers`, compiling an `L = 10^24 - 1` layer `CoupledTree` directly into `t < Shannon.capacity (SimpleGraph.cycleGraph 7)`.
   - Proves `partial_of_ternary_boxes`, bridging pairwise-disjoint ternary word packings directly into `Shannon.Partial (SimpleGraph.cycleGraph 7)`.

## Axiom & Scope Audit

Every theorem across all 22 modules in `C7Lean/check_matching.sh` is replayed independently by `leanchecker -v` and depends only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`).

As noted in [Coupled.md](Coupled.md) and [FrontLayer.lean](Seven/FrontLayer.lean), constructing the concrete legal history, physical addresses, and terminal weight bound over $C_7^n$ from the exported schedule remains an explicit hypothesis of `capacity_of_coupled_layers` and `capacity_of_front`.

Google DeepMind Antigravity (Gemini) and OpenAI ChatGPT/Codex assisted with formalization, verification, and documentation.
