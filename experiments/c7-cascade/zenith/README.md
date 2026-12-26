# Zenith · A 585-round construction for the seven-cycle

**Provisional computer-assisted lower bound, 25 December 2026**

\[
\Theta(C_7)>\frac{325885879248105}{10^{14}}=3.25885879248105.
\]

This improves the [Apex endpoint](../apex/README.md) by **0.00000000205749**. The integer and decimal checks share the separation construction. Independent mathematical review and formalization remain open.

## Check the result

Run from the extracted archive root or the patched repository's experiments/c7-cascade directory. Verification works offline with Python 3.10 or later and the standard library.

    python3 -B -I zenith/replay.py

[Replay](replay.py) checks the [schedule](schedule.json) from scratch, compares the arithmetic output with the saved logs and runs [16 tests](tests.log). The [integer calculation](integer.log) rounds outwards at scale 10⁵⁰. The [decimal calculation](decimal.log) uses cell occupancies, separately counts free blocks and rounds down at 80 digits.

| Argument | Bound on terminal weight minus one |
|---|---:|
| 3.25885879248105 | at least 5.7780 × 10⁻¹⁰ |
| 3.25885879248106 | at most −1.1030 × 10⁻⁸ |

These values bracket the threshold of this particular schedule. The general capacity upper bound is unchanged. The [precision check](precision.py) computes an additional upward enclosure at the lower argument and verifies that the decimal result falls inside the [integer interval](precision.log).

    python3 -B -I zenith/precision.py

[Evaluation](evaluate.py) uses Peak's recurrences. Within a round it caches repeated choices and evaluates only the required public expressions in the decimal calculation. It clears the state-dependent caches between rounds. The [tests](verify_zenith.py) include agreement with the original Peak evaluator on a short schedule combining early, middle and final choices in both integer directions and in decimal arithmetic.

## Why the lower bound follows

Use the [Peak induction](../peak/README.md) with the [Surge separation rules](../surge/README.md). Each active slot holds a separated pair of lists P and Q whose union is separated, with Q also separated from the even reference. The initial products satisfy these conditions. Each checked option consumes only previous-round lists and preserves the conditions. A round selects a single complete option for each slot. All 99,450 choices are fixed in the witness, so the induction applies regardless of the scores used to find them.

The terminal trees have widths 15, 18 and 21. Their joins produce a finite separated family of partial words with padded length m. A word fixing d letters contributes weight t⁻ᵈ. Products over disjoint coordinates multiply weights and separated unions add them. If W is the terminal weight, recursive filling of free coordinates gives at least

\[
t^{n-m}W^{\lfloor n/m\rfloor}
\]

ordinary codewords at length n. Since W exceeds one, this exceeds \(t^n\) for some sufficiently large multiple of m.

## What changed

Apex switched between two sets of scores. Here each of 170 slots gets a separate score vector in each round. The vector measures how the 81 joint moments of four parity signs affect the terminal weight. The [search](search_zenith.py) uses a [C++ kernel](tape.cpp) for forward evaluation and reverse differentiation. It checks one normalized directional derivative against a finite difference.

The exploratory runs started from Apex, refitted public calls and private trees at several depths, merged candidate pools and iterated the scoring procedure. The [saved starting point](prefit.json) contains 1,646 candidate options, a 580-round route, the slot counts, completions and terminal trees. Each prior index addresses the concatenated option tables in width order. The following steps reproduce the final pass from that checkpoint.

1. Replay the prior route at 3.2588587924098986. Starting at the terminal weight, propagate derivatives backward through the actual choices, normalizing by the sum of the mass coefficients at each step.
2. Keep the first 100 and final 145 rounds. Expand the middle 335 rounds to 340 by nearest-neighbor sampling of both the scores and prior choices.
3. Replay forward at trial argument 3.258858792478649. At each step rank all complete options of matching width using the new state and the saved score vector. Keep the previous choice when the mass coefficient is below 10⁻¹¹.
4. Keep the 1,185 selected entries and remap the indices. Verify the resulting schedule using finite prefix sums at the exact rational endpoints.

The final pass changed 20,844 of 99,450 choices. The [control](control.json) repeats the expanded prior choices for the same 585 rounds with identical completions and terminal trees. The [comparison](compare_zenith.py) checks those identities and computes an [upper enclosure](control.log) below one at the new endpoint. Adding five rounds alone therefore did not suffice for this prior route.

    python3 -B -I zenith/compare_zenith.py

## Reproduce the final selection

The optional search needs NumPy and a C++17 compiler available as c++ on macOS or Linux. Use fresh output filenames. The commands start at the saved checkpoint and omit the earlier exploratory refits. Floating-point ties may vary across platforms. The [search log](search.log) gives the estimates from the local run. Verification relies only on the saved schedule and the earlier construction.

    python3 -B -I zenith/search_zenith.py candidate.json
    cmp candidate.json zenith/schedule.json
    python3 -B -I zenith/search_zenith.py unchanged.json --control
    cmp unchanged.json zenith/control.json

This work extends [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
