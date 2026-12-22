# Polished private covers, AX upgrades, public Y(w=6) DAG, and refit at 3.25885255932

Joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

The proposed trial gives

$$
\Theta(C_7)>\frac{3258852559320000000000000000000}{10^{30}}=3.25885255932
$$

conditional on the asymptotic matching and counting argument of
[Champagne v14, trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14).
The increase over the [previous combined trial](../kamieth-tree/) (`3.25885255925`)
is exactly `7.0 × 10⁻¹¹`, and the increase over
[Kamieth v2](https://github.com/teorth/optimizationproblems/pull/1403) (`3.258852557788651`)
is exactly `1.531349 × 10⁻⁹`. This is a provisional lower bound.

## Construction

Starting from [Felix Kamieth's pinned v2](https://github.com/brainsandmolecules/shannon-c7-9a/tree/32e990195b273c6f06d80fec1907b44c5afac74e/v2)
plus the [private-tree transfers](../kamieth-tree/):

1. **Six OTF-LNS improved `m=10` private covers** ([covers.json](covers.json)):
   - Private tree 34 (15-leaf): `+1.4258 × 10⁻⁶` (`16,991` words)
   - Private tree 21 (13-leaf): `+1.0773 × 10⁻⁷` over Kamieth's `-25` polish (`17,641` words)
   - Private tree 23/37 (14-leaf): `+5.808 × 10⁻⁸` (`17,174` words)
   - Private tree 30 (11-leaf): `+7.000 × 10⁻⁸` (`15,619` words)
   - Private tree 26 (12-leaf): `+1.168 × 10⁻⁹` (`16,797` words)
   - Private tree 35 (12-leaf): `+1.121 × 10⁻⁹` (`17,642` words)
2. **Two `AX` tie-break list upgrades**: policy 48 row 0 moves `(23, 8, 26) → (37, 8, 26)`
   and policy 45 row 0 moves `(23, 9, 26) → (37, 9, 26)`, replacing those two custom shapes
   in place (261 custom shapes total).
3. **Compressed public `Y(w=6)` refinement DAG** ([pub_y6_nodes.json](pub_y6_nodes.json)):
   adds 24 DAG nodes (`1270 → 1294`) and updates `refinement["roots"][5]["Y"] = 1293`.
4. **Constrained joint mixture refit** ([weights.json](weights.json)):
   optimizes `policies`, `variants`, and both 72-entry balance vectors `x, u` with all 46
   mode masses fixed and exact integer normalization at scale `10⁴²` / `10³⁰`.

## Verification

From the repository root run `sh experiments/kamieth-tree-polish/replay.sh`.
All six independent zero-float checks passed with identical total digest
`8a7bd35ec81096b76fbb8198788aa0f93eea8053ae09080ec7a952e225f8f8a3`:

- `scope.py`: 102 masked words, all 107 policy probability budgets
- `audit.py`: 40 covers, 186,872 words, 492,486 disjoint ternary cells (`b136e4fb...`)
- `geometry.py`: `PASS geometry 59 variants 261 custom lists 56215 pair comparisons`
- `verify.py --slow`: `PASS schedule 3258852559320000000000000000000 minimum 131065691717344980513086350 total bits 60978`
- `audit_modes.py`: `PASS 3258852559320000000000000000000 1045 gain floors 131065691717344980513086350 ((106, 1), (16, 0))`
- `expand_modes.py`: `PASS expansion by block, 72 equalities, finite endpoints, 21 direct inequalities`
- `lean -j1 Certificate.lean`: verifies `Seven.Ternary.beatsCodex55925` and `Seven.Ternary.beatsKamiethV2` with zero axioms.
- `C7Lean/check_matching.sh` + `lake build`: replays all 22 Lean 4.36.0 modules via `leanchecker -v` with standard axioms only (`[propext, Classical.choice, Quot.sound]`). See [C7Lean/EndToEnd.md](../../C7Lean/EndToEnd.md).

Google DeepMind Antigravity (Gemini) and OpenAI ChatGPT/Codex assisted with private-cover LNS optimization, public DAG refinement, numerical refitting, Lean formalization, verification, and documentation.
