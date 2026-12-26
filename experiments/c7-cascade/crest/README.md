# Crest · A 256-round schedule for the seven-cycle

**Provisional computer-assisted lower bound, 25 December 2026**

\[
\Theta(C_7)>325885875361915/10^{14}=3.25885875361915.
\]

The gain over [Surge](../surge/README.md) is **0.00000018665772**. Crest uses the same construction and separation rules. The two numerical checks share the underlying projection code. Independent mathematical review and formalization remain open.

## Verify the witness

Run from the extracted archive root or from experiments/c7-cascade in the patched repository. Python 3.10 or later suffices. All verification runs offline using the standard library.

    python3 -B -I crest/replay.py

The [driver](verify_crest.py) passes the [new schedule](schedule.json) and the [new endpoint](rate.txt) to the original Surge checkers. It directs the inherited ten structural tests to the same new schedule. The replay compares both numerical outputs with [integer.log](integer.log) and [decimal.log](decimal.log).

| Argument | Bound on terminal weight minus one |
|---|---:|
| 3.25885875361915 | greater than 2.0225 × 10⁻¹¹ |
| 3.25885875361916 | less than −3.5734 × 10⁻¹² |

The second argument bounds the root of this schedule alone. The general capacity upper bound is unchanged. The integer verifier uses outward rounding at scale 10⁵⁰. The decimal calculation uses cell occupancies, a separate count of free blocks and 80-digit downward rounding.

The optional [same-argument check](precision.py) computes an integer upper enclosure at the lower endpoint as well. The saved decimal result falls inside the [integer interval](precision.log), about 6.76 × 10⁻³² above its lower end. Rounding a small power of the block weight before multiplying by a large count can amplify the rounding error.

    python3 -B -I crest/precision.py

## What changed

| Parameter | Surge | Crest |
|---|---:|---:|
| Rounds | 110 | 256 |
| Options | 160 | 170 |
| Public prefix options | 7 | 12 |
| Largest public prefix width | 3 | 5 |
| Terminal tree widths | 15, 17, 21 | 15, 17, 21 |

The search varied call indices and the shapes of public trees. A prefix option exposes the left side of a join and keeps its right tree private. The new options include prefixes of widths four and five. This gives the private trees more choices when the contributions of the two lists have different values.

The search also revises how a join with two children scores proposed replacements for its left child. At a trial right tree, the join formula is linear in the left label weights. The earlier heuristic left out some contributions. For example, with right weights denoted by lower-case letters, the coefficient of the left T label before normalization is

\[
c_T t+c_I g+c_G i+c_H h+c_Y g.
\]

The two middle contributions from I and G matter when those roles are active. The updated search accounts for all five terms and divides the coefficients by the positive right T weight. The change affects candidate ranking. Both checkers continue to evaluate the full products.

The [control](control.log) evaluates Crest's trees and calls with the depth reset to 110. At this depth the weight exceeds one at Surge's endpoint and falls below one at Crest's endpoint. Both the new choices and the extra rounds contribute to the improvement.

    python3 -B -I crest/compare_crest.py

## Why the check implies a lower bound

Use the [Surge construction](../surge/README.md) with the selected indices. Each option is a separated pair of lists whose union is internally separated. The second list also separates from the even reference. Calls always read the preceding round. The use of finite prefixes and selective filling of free positions is unchanged. The width, projection, separation and expansion checks are recorded in [tests.log](tests.log).

Assign a partial word fixing d letters weight \(t^{-d}\). Products on disjoint coordinates multiply weights and separated unions add them. The finite terminal family has padded length m and weight W greater than one. Recursively choosing a word and filling its free positions gives at least \(t^{n-m}W^{\lfloor n/m\rfloor}\) ordinary codewords at length n. This exceeds \(t^n\) for sufficiently large multiples of m.

## Reproduce the last three optimization passes

The supplied [starting tables](prefit.json) contain 173 options from the expanded search. The [search script](search_crest.py) starts there, scores the current schedule with 74, 90 and 140 floating-point rounds in turn, and refits the private trees after each evaluation. It removes duplicate and unused entries while retaining the options used to complete free blocks. The witness uses all 256 rounds and finite prefix sums. Only the optional search needs NumPy.

    python3 -B -I crest/search_crest.py candidate.json
    cmp candidate.json crest/schedule.json

This work extends [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
