# Drawing the combined trial’s instructions before the permutation

**Rethna Pulikkoonattu and Pavan Shivaram**

The [combined trial](../experiments/kamieth-tree/) uses 107 menus. A menu lists ordinary instructions and variants that replace part of an ordinary instruction’s probability. The [conditional capacity theorem](Seven/FrontLayer.lean) now uses these exact menus and the exact threshold $3.25885255925$. **The global matching argument remains conditional.**

## From weights to probabilities

Suppose ordinary row $i$ has integer mass $b_i$, and variant $v$ of that row has mass $d_v$. We can choose the variant before drawing a permutation by giving it a separate action. The action masses are

$$
a_i=b_i-\sum_{v:\,\mathrm{row}(v)=i} d_v,
\qquad a_v=d_v.
$$

[Front.checked](Seven/Front.lean) checks 893 ordinary rows, 59 variants and 102 masked word occurrences. For each menu $m$, [Front.normalized](Seven/Front.lean) proves that all its action probabilities $p_m(a)=a/10^{42}$ are positive and sum to one. Here $a$ denotes the action’s mass. In particular, a variant’s mass is deducted from its original row exactly once.

## What can be omitted

A star in a variant word omits a parent demand. [Front.masked](Seven/Front.lean) proves that the distinguished slot has no star and that the remaining parent pool IDs are distinct for each such word. Thus at most one position in this template draws from a given parent pool.

[Front.masked_draw](Seven/Front.lean) proves that, for a fixed mask and one pool in one template, changing the placement of the retained position preserves the sum of any payoff over the pool’s permutations. The mask must be fixed before the permutation is revealed. Across several templates, tests can overlap. [SharedDraw.shared_mass](Seven/SharedDraw.lean) gives a lower bound when the tests admit a common fine profile.

## Scope of the capacity statement

[Front.rate_eq](Seven/FrontLayer.lean) identifies the exact rate with the certificate numerator divided by $10^{30}$. [Front.capacity_of_front](Seven/FrontLayer.lean) uses the menu probabilities in [LayerBound.capacity_of_layers](Seven/LayerBound.lean). It applies to addresses assigned an exported menu, **assuming** a proposal tree, a map from histories to words, separation for compatible histories and the initial, growth and terminal weight inequalities.

The [36-pool proof](Reservations.md) covers simultaneous reservations for a given trace. The [coupled request proof](Coupled.md) compiles a trace from selected requests. We still need to derive the selections from legal histories and identify the physical addresses. The [global matching proof guide](GlobalMatching.md) spells out the remaining hypotheses. The theorem does not infer the capacity bound from the finite tables alone.

## Reproduce

From the repository root, run the following with Lean 4.36.0 and the pinned Mathlib dependencies.

```sh
sh experiments/kamieth-tree/replay.sh
cd C7Lean
lake exe cache get
sh check_matching.sh
lake build
```

The first command compares [FrontData.lean](Seven/FrontData.lean) byte for byte against the regenerated menu export. For an existing combined schedule, use `python3 generate_front.py --check PATH/TO/schedule.json` from `C7Lean`. Omitting `--check` regenerates the file. The [exporter](generate_front.py) checks the full schedule’s SHA-256 and exports only its policies and variants. This link to JSON is external to Lean.

The menu check uses `decide +kernel`. The separate finite certificate still uses compiled decisions for coverage and balance. OpenAI ChatGPT and Codex assisted with formalization, replay and documentation.
