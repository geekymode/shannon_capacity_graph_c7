# Lean 4.36.0 Conversion & Witness-Extraction Proof (`proof/`)

This directory provides a self-contained Lean 4.36.0 + Mathlib formalization of the **final weight-to-capacity conversion step** used by the `horizon` partial-code construction:

- `Seven/Capacity.lean`: defines zero-error strong-product codes (`Shannon.Safe`, `Shannon.HasCode`, `Shannon.capacity`) and separated partial codes (`Shannon.Partial`, `Shannon.Partial.fill`).
- `Seven/Conversion.lean`: proves `Shannon.Partial.realize` and `Shannon.Partial.capacity_gt` — any finite separated partial code `P` over a finite nonempty graph `G` with span `n > 0` and weight `P.weight t > 1` (for `t >= 1`) implies `t < Shannon.capacity G`.
- `Bridge.lean`: proves `extract_words` — eliminates the custom `Shannon.capacity` definition, yielding an explicit finite independent set `S : Finset (Fin n -> Fin 7)` with `t < (S.card : ℝ) ^ (n : ℝ)⁻¹` directly under `SimpleGraph.cycleGraph 7`.

## Scope and honesty

- **What is formally verified here**: the asymptotic conversion from any separated partial code of weight $> 1$ to `t < Shannon.capacity (SimpleGraph.cycleGraph 7)` and to an explicit finite independent set in `SimpleGraph.cycleGraph 7` (`lean.log`, standard axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero `native_decide`, replayed through `leanchecker -v`).
- **What is NOT yet formalized in Lean for `horizon`**: constructing the concrete `Shannon.Partial` witness from the 85-round `horizon` schedule (`horizon/schedule.json`, public-projection separation graphs, public-prefix joins, and row-dependent leaf replacements). That combinatorial and numerical step is verified by three Python verifiers (`horizon/check.py`, `horizon/decimal_audit.py`, and the independent clean-room `horizon/clean_audit.py`).
- For our highest **end-to-end** Lean 4.36.0 formalization (proving `seven_cycle_witness` directly from the schedule with zero `sorry`), see [`../c7-retuned-180/final/`](../../c7-retuned-180/final/) at `3.25885758539609`.

## Replay

With [elan](https://github.com/leanprover/elan) installed (toolchain pinned to `leanprover/lean4:v4.36.0`):

```sh
cd experiments/c7-horizon/proof
lake exe cache get
lake build
lake env leanchecker -v Seven.Capacity Seven.Conversion Bridge
```
