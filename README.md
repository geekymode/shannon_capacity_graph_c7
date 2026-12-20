# Lower bounds for the Shannon capacity of the seven-cycle

Working repository for computer-assisted lower bounds on Θ(C₇), the Shannon capacity of the 7-cycle
(constant 9a in the [optimization constants tracker](https://teorth.github.io/optimizationproblems/constants/9a.html)).
The exact value is open. The best upper bound is the Lovász bound 7cos(π/7)/(1+cos(π/7)) ≈ 3.3177.

**Author:** Rethna Pulikkoonattu, with substantial assistance from AI systems
(Anthropic Claude and OpenAI Codex); see [AI assistance](#ai-assistance).

## Best result in this repository

$$\boxed{\Theta(C_7) > 3.2588521246296449}$$

This is a numerical refinement of Nazeeh Abdul-Hadi’s
[matching construction](https://github.com/nazeeh111/open-mathematics/tree/0a939e165ae0679b2c36bb6efc2550636bdbe60f/problems/40-shannon-capacity-c7/matching).
We retuned the two parameter vectors `x` and `u` at a higher trial rate and recomputed the exact balancing multipliers.
The construction, policies and verification programs are unchanged.

| Source | Strict lower bound | Gain of our matching result over this row |
|---|---:|---:|
| [Tracker 9a](https://teorth.github.io/optimizationproblems/constants/9a.html), Tir2026-9a-v2 | 3.2588494081150236 | 0.0000027165146213 |
| [Earlier retuning](retune-9a/) in this repository | 3.2588494081150236867 | 0.0000027165146212133 |
| Abdul-Hadi, archived offers plan | 3.258852124626 | 0.0000000000036449 |
| [Previous matching result](https://github.com/geekymode/shannon_capacity_graph_c7/tree/d35a524ebdc8f162dc8c14f48345c1e227a1e26d/matching-9a) | 3.2588521246294757 | 0.0000000000001692 |
| **[Matching refinement](matching-9a/)** | **3.2588521246296449** | — |

The tracker comparison uses the entry visible on 19 December 2026. Almost all of the gain
over that entry comes from Abdul-Hadi’s work. The new threshold passed three local
computations and awaits independent review. We make no claim of global priority. The tracker submission is [PR #1319](https://github.com/teorth/optimizationproblems/pull/1319).

### Reproduce the matching refinement

Run the following from the repository root with Python 3.11+, a C11 compiler, curl and tar.

```sh
./matching-9a/replay.sh
```

The script downloads a pinned archive, checks its SHA-256 digest, regenerates the
[certificate](matching-9a/proof.json) and runs two additional audits.
See the [method and verification notes](matching-9a/README.md) and [full log](matching-9a/replay.log).

## Earlier result · retune-9a

The earlier refinement gains 867/10^19 over Tir2026-9a-v2 by changing nine anchor
prices and nine left batch frequencies. It uses a separate construction and checker.

### Reproduce the earlier result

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

### Dependencies of the earlier result

1. Mira's anchor-allocation proposition
   ([paper source](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/combinatorics/shannon-capacity/paper/paper.tex)).
   The inequalities tested by the checker were compared with the hypotheses of that proposition and agree.
   The proof of the proposition itself has not been independently refereed here.
2. The correctness of the checker published with the Tir2026-9a-v2 entry
   ([pinned source](https://github.com/theslyprofessor/opt-certs-2026-12/tree/059163751e408b5b9ebebb0ce750ddda023480d0/C_9a_v2)),
   in particular its finite separation tests. This is the same dependency as the Tir2026-9a-v2 row of the
   [tracker page](https://teorth.github.io/optimizationproblems/constants/9a.html).

### Attribution for the earlier result

The baseline, its history and all prior contributions are recorded on the
[optimization constants tracker, constant 9a](https://teorth.github.io/optimizationproblems/constants/9a.html). The marked construction and its checker, layout, frame codes,
side books and seed data are the work of the contributors listed there; the upstream files are fetched from their
pinned public sources by `fetch_upstream.sh` and are not redistributed here.

## AI assistance

The findings in this repository were obtained with substantial help from AI systems, and this is part of the
record of every result reported here:

- **OpenAI Codex** selected and tested the higher matching threshold, ran the upstream checks, and prepared the replay script and documentation.
- For the earlier result, **OpenAI Codex** carried out the mathematical exploration, numerical tuning and programming that produced the
  retuned parameter file, and drafted the original notes.
- **Anthropic Claude** (Claude Code) independently replayed the earlier retuning certificate, compared the checker with the
  hypotheses of Mira's proposition, tested the sharpness of the bound, prepared the original repository, and investigated structural changes.

Rethna Pulikkoonattu directed the work and is responsible for the claims. All results are computational and
await independent review. Any later result added here will state which AI systems contributed to it.
