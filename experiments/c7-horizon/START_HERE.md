# Continue the C7 lower-bound search

Start with [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated). The pinned files are in source/iterated/. The later [60-round PR](https://github.com/teorth/optimizationproblems/pull/1461) was a comparison only. Its witness was unavailable for replay.

| Read in order | Change | Strict lower endpoint |
|---|---|---:|
| source/iterated/iter.json | Champagne's 15-round example | 3.25885684 |
| source/experiments/c7-iter52/README.md | 52-round schedule patch | 3.25885710244 |
| pairpass3/README.md | Local 208-row witness using Champagne's verifiers | 3.25885763677835 |
| multilist/README.md | Multiple list pairs per width | 3.25885767862812 |
| spine/README.md | Public projection | 3.25885793668075 |
| horizon/README.md | Public prefixes and row-dependent leaves | 3.25885802096476 |

Replay from the extracted root with Python 3.10 or later (or run `./replay_all.sh` to check `SHA256SUMS`, all six stages, and the independent clean-room verifier together):

    shasum -a 256 -c SHA256SUMS
    python3 -B -I source/iterated/iter_check.py source/iterated/iter.json 325885684 100000000 15
    python3 -B -I source/experiments/c7-iter52/replay.py source/iterated
    python3 -B -I pairpass3/replay.py
    python3 -B -I horizon/check.py
    python3 -B -I horizon/decimal_audit.py
    python3 -B -I horizon/test_horizon.py -v
    python3 -B -I horizon/compare.py
    python3 -B -I horizon/clean_audit.py

The self-contained Lean 4.36.0 conversion and witness-extraction proof lives in `proof/` (`Seven/Capacity.lean`, `Seven/Conversion.lean`, `Bridge.lean`; verified with `lake build` and `leanchecker -v` in `proof/lean.log`, standard axioms only, zero `sorry`, zero `native_decide`).

To continue, start from `horizon/schedule.json`. The optional `horizon/polish.py` reproduces the last search from `horizon/incumbent.json`. Save new candidates separately. Check the separation proof in `horizon/geometry.py` and the independent clean-room verifier `horizon/clean_audit.py` (which shares zero code with `geometry.py`, proves `align` is an exact automorphism of $C_7^{\boxtimes 5}$ on all 16,807 vertices, evaluates at scale $10^{60}$, and tests 8/8 planted negative tamper controls). Independent third-party mathematical review and a full end-to-end Lean formalization of the `horizon` combinatorial extension remain open.

### Credits & Provenance

- **Authors**: Rethna Pulikkoonattu and Pavan Shivaram, extending [PS2026-9a-two-tree](../c7-two-tree/) and [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) (see also [Champagne2026-9a-sixty](https://github.com/champagnej/c7-matching-9a/tree/57c1bb18934af4b8b1a687f8e63d58e58edd6140/sixty) and [VOID2026-9a-isolated](https://github.com/voidsolana/c7-isolated-groups/tree/da335c8264fdc8c6a2490181e4c622296610ffd6)).
- **AI assistance**: OpenAI Codex performed the four-stage construction search (`pairpass3`, `multilist`, `spine`, `horizon`), implementation, verification, and documentation; Google DeepMind Antigravity (Gemini) audited `horizon/geometry.py` and the arithmetic checkers, wrote the independent clean-room verifier `horizon/clean_audit.py` with 8/8 negative tamper controls, verified the self-contained Lean 4.36.0 conversion proof (`proof/`, `leanchecker -v`), independently re-ran all six stages, and prepared the repository integration and tracker consolidation.
