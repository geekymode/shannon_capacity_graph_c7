# Peak · Round-dependent tree choices for the seven-cycle

**Provisional computer-assisted result, 25 December 2026**

\[
\Theta(C_7)>\frac{325885878532148}{10^{14}}=3.25885878532148.
\]

The gain over [Crest](../crest/README.md) is **0.00000003170233**. The two numerical checks share the separation construction. Independent mathematical review and formalization remain open.

## Verify the result

Run from the extracted archive root or from experiments/c7-cascade in the patched repository. Verification uses Python 3.10 or later and the standard library.

    python3 -B -I peak/replay.py

The [replay](replay.py) compares fresh output with the [integer](integer.log) and [decimal](decimal.log) logs and runs [13 tests](tests.log). The integer computation rounds outward at scale 10⁵⁰. The decimal calculation uses downward rounding at 80 digits, cell occupancy and a separate count of free blocks.

| Argument | Terminal weight minus one |
|---|---:|
| 3.25885878532148 | at least 2.8629 × 10⁻⁸ |
| 3.25885878532149 | at most −2.1656 × 10⁻¹⁰ |

These signs enclose the threshold of this particular finite family. The general capacity upper bound is unchanged.

The optional [precision check](precision.py) computes an integer upper enclosure at the lower endpoint and checks that the decimal reading lies between the two integer bounds. See [the saved comparison](precision.log).

    python3 -B -I peak/precision.py

## What changed

Crest used the same 170 options in every round. Peak keeps 170 slots and chooses an option separately for each slot before each round. In the [saved schedule](schedule.json), 77 slots change at least once. There are 307 changes across consecutive rounds. The terminal tree widths are 15, 18 and 21.

Width counts blocks of five letters. Each slot stores a pair of lists.

| Width | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Active slots | 7 | 13 | 24 | 30 | 27 | 19 | 25 | 10 | 11 | 4 | 0 |
| Options used | 31 | 37 | 46 | 59 | 60 | 46 | 61 | 32 | 25 | 20 | 0 |

For round r, width k and zero-based slot j, read `i = routes[r-1][k-1][j]`. Evaluate the entire option `tables[k-1][i]`. Its calls and completions read slots of the previous round. The [validator](verify_peak.py) checks these two index ranges separately. The [evaluators](weights.py) finish a round before installing its results. They use the initial reference products for round zero. No choice depends on a letter of a generated word.

To test how much timing matters, the [control](compare_peak.py) holds the last round's choices fixed for all 225 rounds, with the same terminal trees. At Crest's endpoint the [upper bound on its weight](control.log) is below 0.941. This comparison concerns that specific fixed set of choices.

    python3 -B -I peak/compare_peak.py

## Why the construction still applies

Use the [Surge separation rules and finite prefixes](../surge/README.md). At each width the invariant is that P and Q have a separated union and Q separates from the even reference. The initial products satisfy the invariant. Assuming it for the preceding round, every checked option at width k has the required inputs. Its joins and public completions therefore produce another admissible pair at that width. Selecting one such pair for a slot preserves the invariant. Two slots may store the same pair. Storing it twice never doubles its weight in a slot. Each later union must satisfy the usual separation rules.

This induction covers all 225 rounds. The terminal joins then give a finite separated family. A partial word fixing d letters has weight t⁻ᵈ. Products on disjoint coordinates multiply weights and separated unions add them. Let m be the padded length and W the total terminal weight. Filling free positions recursively while at least m positions remain gives at least

\[
t^{n-m}W^{\lfloor n/m\rfloor}
\]

ordinary codewords of length n. Since W exceeds one, this exceeds \(t^n\) for some large multiple of m.

## Reproduce the final search

The [starting file](prefit.json) holds 521 candidate options from Crest and tree refits at different depths, the terminal trees, completion choices and the menu for each slot. Each menu pairs a price with a list of candidate indices. A candidate scores P + λQ, using list weights. Prices came from a scan of the Crest lists at λ = 1 + i/5000 for i from 70 through 424. Each slot received the mean price at which it won, or one when it never won.

The [NumPy search](search_peak.py) uses the trial argument 3.258858785 and geometric series for ranking. It saves each winning choice, drops unused options and remaps the indices to the remaining 417 options. The 225-round verification uses finite sums and the saved choices only. Replaying the final selection does not require repeating the exploratory tree refits. Floating-point ties can depend on the platform.

    python3 -B -I peak/search_peak.py candidate.json
    cmp candidate.json peak/schedule.json

This extends [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
