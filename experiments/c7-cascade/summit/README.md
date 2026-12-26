# Summit · Sensitivity-guided search for the seven-cycle

**Provisional computer-assisted lower bound, 25 December 2026**

\[
\Theta(C_7)>\frac{325885878888542}{10^{14}}=3.25885878888542.
\]

The improvement over [Peak](../peak/README.md) is **0.00000000356394**. Both arithmetic checks share the underlying separation construction. Independent mathematical review and formalization remain open.

## Verify the witness

Run from the extracted archive root or from experiments/c7-cascade in the patched repository. Verification is offline and uses Python 3.10 or later with the standard library.

    python3 -B -I summit/replay.py

The [driver](verify_summit.py) runs Peak's weight recurrences on the [360-round schedule](schedule.json). The [replay](replay.py) compares both outputs with the saved logs and runs [13 tests](tests.log).

| Argument | Bound on the terminal weight minus one |
|---|---:|
| 3.25885878888542 | at least 2.3742 × 10⁻⁹ |
| 3.25885878888543 | at most −2.9835 × 10⁻⁹ |

The [integer calculation](integer.log) rounds outward at scale 10⁵⁰. The [decimal calculation](decimal.log) uses cell occupancies, a separate count of free blocks and downward rounding with 80 digits. The second endpoint bounds the root of this particular family. The general capacity upper bound is unchanged.

The [precision check](precision.py) also computes an upper enclosure at the lower endpoint and places the decimal reading inside the [resulting interval](precision.log). The [comparison](compare_summit.py) checks that the weight is [below one](control.log) by at least 0.00001957 at the same argument if we stop after the 290 rounds used to choose the trees.

    python3 -B -I summit/precision.py
    python3 -B -I summit/compare_summit.py

A [separate 250-round candidate](shorter.json) gives 3.25885878806083. It uses the same fitted pool with a different trial argument and different choices. Its [integer](shorter_integer.log) and [decimal](shorter_decimal.log) outputs are included for comparison.

    python3 -B -I summit/verify_summit.py shorter

## What changed

Peak ranked each option by a weighted sum of its two output lists. Those two totals can hide a difference in how the lists behave under the block isometry. Summit also scores their joint parity signs across all four orientations.

1. Refit the private trees from six intermediate states of the Peak search. The final pass also tries nearby tree shapes. The candidate pool grows from 521 to 1,342 options.
2. Estimate how each slot influences later rounds. Each histogram is represented by the 81 joint moments with exponents in {0,1,2} on four signs. At the 150-round trial state, hold the tree choices fixed and differentiate one update. Start with unit weight on each slot's total mass. Apply the transpose of the same derivative 13 times, normalizing by the sum of the mass coefficients after each pass. This gives a vector of scores for each slot.
3. For 20 rounds use the original weighted list scores on the expanded menus. From rounds 21 through 290, 156 slots use the dot product with their score vector to choose among all options of the same width. Fourteen slots with very small mass coefficients retain the original ranking rule.
4. Repeat the last choices for 70 more rounds. Each new round uses the updated lists from its predecessor. Remove unselected options and remap the indices.

The final witness uses 592 distinct table entries across 170 active slots. The terminal tree widths are 15, 18 and 21. All choices are explicit. The sensitivity estimates and floating-point approximations only guide the search.

## Why the witness gives a lower bound

Each slot represents a separated union of two lists P and Q, with Q also separated from the even reference. Follow the [Peak induction](../peak/README.md) with the [Surge public completions and finite prefixes](../surge/README.md). Every selected option reads only the preceding round's slots. Choosing one complete option of the correct width preserves the invariant. This includes the last 70 rounds, where the choice indices stay constant. The local join and separation rules are unchanged.

The terminal joins give a separated family of partial words of some padded length m. A word fixing d letters contributes weight t⁻ᵈ. Products on disjoint coordinates multiply weights and separated unions add them. For total weight W greater than one, recursively filling free positions gives at least

\[
t^{n-m} W^{\lfloor n/m\rfloor}
\]

ordinary codewords at length n. This exceeds \(t^n\) for a sufficiently large multiple of m.

## Reproduce the search from Peak

Only this optional search needs NumPy. The [refit](refit.py) uses Peak's candidate file, three trial arguments and six saved depths to reconstruct the [new candidates and scores](prefit.json). The [selection script](search_summit.py) uses trial argument 3.2588587888 and geometric series for ranking. Its [logged excess](search.log) is measured before the final 70 rounds. Both verifiers evaluate all 360 rounds with finite prefix sums.

    python3 -B -I summit/refit.py rebuilt.json
    cmp rebuilt.json summit/prefit.json
    python3 -B -I summit/search_summit.py candidate.json
    cmp candidate.json summit/schedule.json

Floating-point ties may vary across platforms. The verifier reads the saved choices directly.

This work extends [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
