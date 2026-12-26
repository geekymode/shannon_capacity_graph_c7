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

Replay from the extracted root with Python 3.10 or later.

    python3 -B -I source/iterated/iter_check.py source/iterated/iter.json 325885684 100000000 15
    python3 -B -I source/experiments/c7-iter52/replay.py source/iterated
    python3 -B -I pairpass3/replay.py
    python3 -B -I horizon/check.py
    python3 -B -I horizon/decimal_audit.py
    python3 -B -I horizon/test_horizon.py -v

To continue, start from horizon/schedule.json. The optional horizon/polish.py reproduces the last search from horizon/incumbent.json. Save new candidates separately. Check the separation proof in horizon/geometry.py and verify any improved rate with both arithmetic checks. The shared geometry code still needs independent review and the new extension has no Lean proof.
