# Apex · A 445-round construction for the seven-cycle

**Provisional computer-assisted lower bound, 25 December 2026**

\[
\Theta(C_7)>\frac{325885879042356}{10^{14}}=3.25885879042356.
\]

The gain over [Summit](../summit/README.md) is **0.00000000153814**. The two arithmetic checks use the same underlying separation construction. Independent mathematical review and formalization remain open.

## Replay the witness

Run from the extracted archive root or the patched repository's experiments/c7-cascade directory. Verification works offline with Python 3.10 or later and the standard library.

    python3 -B -I apex/replay.py

The [driver](verify_apex.py) checks the [saved schedule](schedule.json) with Peak's weight recurrences. The [replay](replay.py) compares fresh output with the saved logs and runs [15 tests](tests.log). Two tests added here check that a completion cannot use a nonexistent active slot and that reversing the option dictionaries while remapping their indices preserves the two-round weight.

| Argument | Bound on terminal weight minus one |
|---|---:|
| 3.25885879042356 | at least 6.3623 × 10⁻⁸ |
| 3.25885879042357 | at most −1.5052 × 10⁻⁸ |

The [integer calculation](integer.log) uses outward rounding at scale 10⁵⁰. The [decimal calculation](decimal.log) uses cell occupancies, a separate count of free blocks and downward rounding at 80 digits. The second argument bounds the threshold of this particular witness. The general capacity upper bound is unchanged.

The [precision check](precision.py) recomputes an upper enclosure at the lower argument and checks that the decimal weight lies inside the [integer interval](precision.log).

    python3 -B -I apex/precision.py

## Which change mattered

The search starts from Summit's candidates and estimates the effect of changing each slot on later rounds. A slot stores a pair of separated lists. Each score vector weights the 81 joint moments of the four parity signs. [Summit](../summit/README.md) explains how to estimate these scores by repeatedly applying the transpose of a one-round derivative.

The [refit](refit_apex.py) first updates private trees using those estimates. One branch tries nearby tree shapes. Another blends each fresh estimate with 20 percent of the previous one and repeats the refit three times. Both branches then use all 81 moments to choose public calls and private trees for the more influential slots. Merging selected candidates with Summit's saved options yields 949 alternatives.

| Rounds | How the search chooses each complete option |
|---|---|
| 1–20 | Rank the candidates on each slot's menu by a weighted sum of its two list weights. |
| 21–300 | Use the new score vectors to rank all alternatives of the right width. Slots with a mass coefficient at most 10⁻¹⁰ retain the menu rule. |
| 301–445 | Return to Summit's score vectors with the same candidates and the updated lists from each preceding round. |

At the switch, 38 of 170 slots changed their options. The saved witness uses 753 options across 445 rounds. The terminal tree widths are 15, 18 and 21.

The [control](control.json) keeps the new scores through round 445. The [comparison](compare_apex.py) checks that the terminal trees, completions and first 300 rounds agree, accounting for different dictionary indices. At the claimed rate the control's weight is [below one](control.log) by at least 0.0000154498. This establishes that the switch mattered for these particular choices.

    python3 -B -I apex/compare_apex.py

## Why the lower bound follows

The proof uses the [Peak induction](../peak/README.md) and [Surge separation rules](../surge/README.md). Each slot represents a separated union P ∪ Q with Q also separated from the even reference. The initial products have this property. A checked option builds another such pair from the previous round's pairs. Every choice is fixed in advance for the entire slot. Changing the scoring rule therefore preserves the induction. The verifiers only read the resulting choices and use finite prefix sums.

The terminal joins produce a finite separated family of partial words with some padded length m. A word fixing d letters contributes weight t⁻ᵈ. Products on disjoint coordinates multiply weights and separated unions add them. When total weight W exceeds one, recursively filling free positions gives at least

\[
t^{n-m}W^{\lfloor n/m\rfloor}
\]

ordinary codewords at length n. This exceeds \(t^n\) for a sufficiently large multiple of m.

## Reproduce the optional search

These commands use NumPy and fresh output filenames. The first two rebuild the [candidate file](prefit.json) from Summit. The rest repeat the [selection](search_apex.py) at trial argument 3.2588587904, with and without the change after round 300.

    python3 -B -I apex/refit_apex.py rebuilt.json
    cmp rebuilt.json apex/prefit.json
    python3 -B -I apex/search_apex.py candidate.json
    cmp candidate.json apex/schedule.json
    python3 -B -I apex/search_apex.py unchanged.json --control
    cmp unchanged.json apex/control.json

The [refit log](refit.log) records the intermediate trials. The [selection log](search.log) records estimated excesses at rounds 300 and 445. The search uses floating-point geometric series for ranking. Ties may vary across platforms. Verification uses the saved witness directly.

This work extends [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
