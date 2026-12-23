# A 51-round partial-code certificate for the seven-cycle

Provisional claim: **Θ(C₇) > 3.25885710741**. The increase over the `3.25885710244` cutoff of our previous [52-round certificate](../c7-iter52/) is `4.97 × 10⁻¹⁰` (`+1.569 × 10⁻⁸` over the earlier `3.25885709172` iter52 revision), and the increase over the `3.25885684` cutoff of [Jason Champagne's PR #1421](https://github.com/teorth/optimizationproblems/pull/1421) is `2.6741 × 10⁻⁷`. The comparison is to the [pinned fifteen-round construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated). The accompanying [Lean 4.36.0 package](lean/) proves the closed theorem `Iter52.unconditional_c7_capacity_gt : 325885710741 / 100000000000 < Shannon.capacity (SimpleGraph.cycleGraph 7)` with zero `sorry` (using `native_decide` for finite ground checks). No priority or independent third-party review is claimed.

## Replay

Use Python 3.10 or later with assertions enabled. From this directory run

    python3 replay.py

The script fetches the three pinned inputs, verifies their SHA-256 digests and runs Champagne's two unchanged programs in a temporary directory. For offline replay, provide a directory containing the pinned `iter.json`, `iter_check.py` and `iter_audit.py`:

    python3 replay.py /path/to/c7-matching-9a/iterated

Both the exact integer checker (`iter_check.py`) and the directed-decimal audit (`iter_audit.py`) give a terminal weight above `1.000000000006684130` at `325885710741 / 100000000000` (depth 51). The next 11-digit numerator `325885710742` fails. See [verification.log](verification.log).

## What changed

The seed, all 294 public nodes, 214 intermediate rows, first table, threshold `yz = 5`, and all 18 terminal product labels are inherited unchanged from `c59c1cd`. The new [schedule.json](schedule.json) (21,210 bytes, 153 unique tree nodes — 3.45× smaller than `c7-iter52`'s 73,111 bytes and 236 nodes) replaces the later table sequence and the three terminal trees (widths 15, 18, and 22). After the initial round, the 5 table blocks have repetition counts `40, 1, 6, 2, 1`, totaling 50 additional rounds (depth 51 overall).

The schedule was found by fixed-point adjoint policy iteration over the 22-dimensional `(P, Q)` map (computing exact Jacobian-adjoint sensitivities at the steady state and propagating adjoints backwards through the final transient blocks), followed by internal-node subtree replacement, leaf-orientation flips, call-bit optimization, and tree-rotation polish. Floating-point search only selected the witness; replay uses exact integer and directed decimal arithmetic.

At the reported cutoff `3.25885710741`, [comparison.txt](comparison.txt) gives lower terminal weights rounded down to 18 decimal places for Champagne's original 15-round schedule, a 51-round repetition of Champagne's tables, our previous `c7-iter52` schedule, and the new `c7-iter51` schedule.

## Why this is a capacity certificate

Use the pinned note's partial words and tree placement. Distinct products separate in a position fixed by both. Reserve disjoint private regions for distinct call nodes. At each node use identical placement for both roles of the preceding list. Calls go to an earlier round, making the code finite. The two verifiers check separation and the weight calculation for this schedule. Independent review should particularly check that this abstract placement realizes the advertised relations after iteration.

For a partial word `c` let `d(c)` be its positive number of fixed letters. At `t = 325885710741 / 100000000000` the sum of `t^(-d(c))` exceeds one. By continuity this holds for some `r > t`. Let `M` be the finite common span, and `a(n)` the independence number of the `n`th strong power, with `a(0) = 1`. For `n >= M`, fill the unfixed positions for each `c` in increasing order with an independent code of size `a(n-d(c))`. Different partial words already separate. Thus `a(n) >= sum_c a(n-d(c))`. With `b = min_{0 <= j < M} a(j)/r^j > 0`, induction gives `a(n) >= b r^n`. Taking `n`th roots proves the strict bound if the partial-code construction is valid.

## Attribution

The partial-code construction, labels, seed, public nodes, original certificate and both verifiers are Jason Champagne's work with the contributions cited in his note. The present certificate is a computational refinement by Rethna Pulikkoonattu and Pavan Shivaram, building on [c7-iter52](../c7-iter52/) and [Pulikkoonattu and Shivaram's joint optimization](../dual-joint/).
