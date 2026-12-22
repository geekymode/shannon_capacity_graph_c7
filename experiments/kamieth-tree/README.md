# Combining private-tree substitutions with Kamieth v2

Joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

The proposed trial gives

$$
\Theta(C_7)>\frac{3258852559250000000000000000000}{10^{30}}=3.25885255925
$$

conditional on the
asymptotic matching and counting argument of [Champagne v14, trial 60](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14).
The increase over [Kamieth v2](https://github.com/teorth/optimizationproblems/pull/1403)
is exactly 1.461349 × 10⁻⁹. This is a provisional lower bound.

## Construction

Start with [Felix Kamieth's pinned v2](https://github.com/brainsandmolecules/shannon-c7-9a/tree/32e990195b273c6f06d80fec1907b44c5afac74e/v2).
Keep its public X refinements, four J/K list upgrades and private covers.
Transfer the [Pulikkoonattu–Shivaram tree choices](../tree-search/)
to this base. Three new X covers reuse the same product words on different
subtrees. The substitution changes nine custom shapes, 26 ordinary choices
and one paired request. Alternate parent-pool IDs stay fixed.
Reusing words requires checking the new cuts and separation from the
new neighbors. Matching the number of leaves alone would not suffice.

For example, the list with factor IDs `(5,23,26)` now uses `(5,34,35)`.
Four other lists replace ID 23 with 37, retaining its binary shape and
changing its terminal rule from YD to AX. The transfers to private trees
20, 34 and 35 reuse 1,865, 17,099 and 17,651 X words, respectively.
A product word specifies a box of ternary cells. Changing a cut changes
how the factors of that box map to leaves. For each new cut the replay
checks that the boxes partition the legal cells with multiplicity one.

Refit both 72-entry vectors $x,u$ at the target rate. Compared with v2,
25 policy weights and 14 variant weights change. All 46 mode weights
stay fixed. The stored integer
weights include the rounding and normalization of policy and variant
masses. The verifier checks the resulting integers directly.
The combined gain is measured on the joint schedule, without adding
separately estimated improvements.

## Replay

From the repository root run `sh experiments/kamieth-tree/replay.sh`
with Python 3.11+, NumPy, SciPy, Git, curl, shasum, a C11 compiler and Lean 4.36.0.
The script fetches pinned inputs in a temporary directory.
It uses Python integers by default. If installed, `gmpy2` speeds up the
integer linear solve. Both paths gave identical schedule output in our
runs. The log collects the outputs of the individual verification stages.
It checks 44 covers with 190,146 product rows and 500,141 legal cells.
The least of 1,045 integer gain floors is 156789364110433226393856615
at scale 10³⁵, above the required 10²³. The minimum occurs at
`((15, 1), (8, 0))`. The [replay log](replay.log) records the total digest
and the Lean axiom reports.

The replay regenerates the [107 Lean menus](../../C7Lean/Seven/FrontData.lean)
from the pinned schedule and compares the export byte for byte.
After the mode audit, it also compares the [coupled data](../../C7Lean/Seven/CoupledData.lean)
against the pinned base, schedule and regenerated row manifest.
The [coupled request proof](../../C7Lean/Coupled.md) verifies source-pool
marginals and compiles selected requests into reservation masks.
The separate [menu proof](../../C7Lean/Front.md) checks normalization and
fixed masks by kernel reduction and specializes the conditional layer
theorem to this exact threshold. Run `sh C7Lean/check_matching.sh` to check it.

Lean checks the supplied covers, finite balance and ratio tables,
strict margins and numerator comparison at common denominator 10³⁰.
Some finite checks use `native_decide`. Table construction, geometry and
the implication from these finite data to an asymptotic code are outside
this Lean certificate. See the [global matching proof guide](../../C7Lean/GlobalMatching.md)
for the conditional theorems and outstanding hypotheses.

OpenAI ChatGPT and Codex assisted with combining the constructions,
numerical refitting, replay and documentation.
