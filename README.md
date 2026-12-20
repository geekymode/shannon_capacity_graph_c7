# Lower bounds for the Shannon capacity of the seven-cycle

Working repository for computer-assisted lower bounds on Θ(C₇), the Shannon capacity of the 7-cycle
(constant 9a in the [optimization constants tracker](https://teorth.github.io/optimizationproblems/constants/9a.html)).
The exact value is open. The best upper bound is the Lovász bound 7cos(π/7)/(1+cos(π/7)) ≈ 3.3177.

**Author:** Rethna Pulikkoonattu, with substantial assistance from AI systems
(Anthropic Claude and OpenAI Codex); see [AI assistance](#ai-assistance).

## Status (20 December 2026)

| Bound | Source | Status |
|---|---|---|
| Θ(C₇) > 3.2588494081150236 | current record on the [tracker page for constant 9a](https://teorth.github.io/optimizationproblems/constants/9a.html) | listed there, pending independent replay |
| Θ(C₇) > 3.2588494081150236867 | this repository, `retune-9a/` | replayed locally; not yet submitted; conditional on the row above |

The second row is a small numerical refinement of the first: a gain of 867/10^19 = 8.67 × 10⁻¹⁷.
It changes only nine anchor prices and nine left batch frequencies in the parameter file of the current tracker record.
The templates, marks, batch lists, side codes and the checker are unchanged.
The construction itself is the one documented on the [tracker page](https://teorth.github.io/optimizationproblems/constants/9a.html), which records the full history and
sources; this refinement adds no new structure.

A larger structural search for better bounds is in progress. Results will be added here once they pass exact verification.

## Reproduce

Requires Python 3.11 or later (standard library only), `curl` and `shasum`.

    cd retune-9a
    ./fetch_upstream.sh
    python3 -B -W error verify_c9a_v2.py   # upstream result, 3.2588494081150236
    python3 -B -W error check_gain.py      # this refinement, 3.2588494081150236867

`fetch_upstream.sh` downloads the upstream checker, layout, side data and seed data at pinned commits and
verifies their SHA-256 digests. Those files are not redistributed here. `check_gain.py` verifies the digest of the
upstream checker, confirms that `retuned.json` differs from the upstream layout only in `prices` and the
frequencies of `left`, substitutes the new target rate, and runs the full upstream verification, including its eight
negative controls. The expected output is in `gain.log` (unmarked surplus 13650433783502548392935064279 in units
of 10⁻⁴⁵). All acceptance tests use integer and rational arithmetic.

With the same parameters the checker rejects the next grid value 3.2588494081150236868, and the upstream parameters
are rejected at the new rate.

`probe.py` and `tune.py` (NumPy) regenerate the parameter proposal; they are not part of the proof.

## What the claim depends on

1. Mira's anchor-allocation proposition
   ([paper source](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/combinatorics/shannon-capacity/paper/paper.tex)).
   The inequalities tested by the checker were compared with the hypotheses of that proposition and agree.
   The proof of the proposition itself has not been independently refereed here.
2. The correctness of the checker published with the current tracker record
   ([pinned source](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_9a_v2)),
   in particular its finite separation tests. This is the same dependency as the top row of the
   [tracker page](https://teorth.github.io/optimizationproblems/constants/9a.html).

## Attribution

The baseline, its history and all prior contributions are recorded on the
[optimization constants tracker, constant 9a](https://teorth.github.io/optimizationproblems/constants/9a.html). The marked construction and its checker, layout, frame codes,
side books and seed data are the work of the contributors listed there; the upstream files are fetched from their
pinned public sources by `fetch_upstream.sh` and are not redistributed here.

## AI assistance

The findings in this repository were obtained with substantial help from AI systems, and this is part of the
record of every result reported here:

- **OpenAI Codex** carried out the mathematical exploration, numerical tuning and programming that produced the
  retuned parameter file, and drafted the original notes.
- **Anthropic Claude** (Claude Code) independently replayed the certificate, compared the checker with the
  hypotheses of Mira's proposition, tested the sharpness of the bound, prepared this repository, and is running
  the ongoing structural search.

Rethna Pulikkoonattu directed the work and is responsible for the claims. All results are computational and
await independent review. Any later result added here will state which AI systems contributed to it.
