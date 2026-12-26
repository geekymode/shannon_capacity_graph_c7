# Four parity projections for the seven-cycle

**Provisional computer-assisted result, 25 December 2026**

\[
\Theta(C_7) > 325885804167644/10^{14}=3.25885804167644.
\]

This raises the [previous local endpoint](../horizon/README.md) by **0.00000002071168**. The arithmetic checks use separate numerical recurrences and share the combinatorial code in [profiles.py](profiles.py). The new extension needs independent mathematical review and has no Lean proof. No claim of priority or optimality is made.

## Replay

From the workspace or the extracted archive root, use Python 3.10 or later with assertions enabled. No third-party packages or network access are required.

    python3 -B -I orbit/verify_orbit.py
    python3 -B -I orbit/decimal_orbit.py
    python3 -B -I orbit/test_orbit.py -v
    python3 -B -I orbit/compare_orbit.py

The checking inputs are [schedule.json](schedule.json), [rate.txt](rate.txt) and the [pinned base certificate](../../c7-pair-trades/strongest.json). The verifier imports the previous checks for the seed, alignment, row separation, joins, leaf changes, widths and call indices. It also checks the new public expansions.

| Argument | Terminal weight minus one |
|---|---:|
| 3.25885804 | greater than 4.4460 × 10⁻⁷ |
| 3.25885804167644 | greater than 2.9348 × 10⁻¹³ |
| 3.25885804167645 | less than −2.3585 × 10⁻¹² |

The [integer bounds](integer.log) bracket the root of this witness alone. The [cell-box calculation](decimal.log) gives the same lower endpoint. The [tests](tests.log) verify the fourfold identity, the seed counts, direct-row parity counts and the projected expansions. They independently reconstruct every projected term's degree and call multiplicity with the parity information removed, then compare the uncalled odd-only counts to the earlier verifier.

## What changed

Each public word has k blocks of five letters. In each block, test which original seed words are confusable with it. N is even and A or D is odd. Two partial words are confusable when every commonly specified coordinate has cyclic distance at most one. A public word with only odd compatible products separates from the whole original even product, so it can go into list Q. The rest go into P. The union must be internally separated.

The previous projection deliberately put words from renewed calls in P whenever it had no record of their parity. An aligned call can contain words that qualify for Q. Recovering those words requires knowing what happens after applying the public alignment again.

Write f for the [signed coordinate permutation](../spine/README.md) on the digits of a five-letter block, in least-significant-first order.

\[
f(a,b,c,d,e)=(4-a,c+5,4-e,-b,d+2)\pmod 7.
\]

The fourth iterate is the identity. The check compares this map with the pinned construction on all 16,807 blocks, and the test explicitly applies it four times to each. Each public word now has four signs, one for each of the images under the identity, f, f² and f³. Use +1 for even-only compatibility, −1 for odd-only, and 0 for both. The code checks that each relevant fully specified block has a compatible product in every orientation. A wildcard block has both parities.

**Products.** Confusability requires compatibility in both factors. Their possible parities add modulo two. Therefore signs multiply separately in each orientation. Disjoint unions add weights in each of the at most 81 classes.

**Calls.** Before applying f, select the P or Q part required by the slot using the first sign. The alignment then rotates the signs from \((a,b,c,d)\) to \((b,c,d,a)\). Multiply by the signs of the remaining public blocks. Private completions multiply the weight and leave the signs unchanged. Split the completed pair at its new first sign, putting exactly the −1 classes in Q. The alignment is an isometry and maps the ordinary reference N to the alternate N. The frozen occurrences in the [row-dependent construction](../horizon/README.md) preserve this reference. Thus redistributing the separated union retains the two call guarantees, separation of P from Q and separation of Q from the ordinary even reference.

**Expansion.** The right child on the public spine is plain. Each product term contains at most one public call. The compiler records its optional source (width, option and list), the number of fixed ordinary blocks, the four signs of those blocks and the multiplicity. For a prefix, the unchanged private right tree contributes a scalar. In a private tree only the totals of P and Q matter. At depth zero use the ordinary product of the 367-word seed. All options in a round read the preceding round. The 85-round schedule has 129 alternatives, comprising 13 base, 3 short, 8 prefix and 105 full projected options. The final 18 triples use private widths 15, 18 and 22.

**Arithmetic and conversion.** Each fixed letter contributes a factor of \(t^{-1}\). The integer calculation uses scale \(10^{50}\), with every division rounded down for the lower enclosure and up for the upper enclosure. All coefficients are nonnegative. The decimal calculation uses cell intersections, 80 digits and downward rounding. If the terminal weight W exceeds one, pad to finite span m and recursively fill unused positions after choosing a partial word. Every terminal choice fixes at least one letter. Different choices separate, and induction gives code sizes \(M_j\ge t^{j-m}W^{\lfloor j/m\rfloor}\). For a sufficiently large multiple of m, this exceeds \(t^j\). See the [conversion argument](../../../C7Lean/Seven/Conversion.lean).

## Controls and search

At 3.25885802096476, the previous schedule with the new split has excess greater than 0.0000040530. The new schedule with the previous split falls short by more than 0.0000037293. The [comparison](comparison.log) holds depth at 85 in both directions.

The optional search starts with the earlier Horizon schedule. It fits the private trees and the calls using the projected weights, expands the option bank over a finer grid of relative prices for Q, then drops unused and duplicate entries. Floating-point scores guide this search only. The following commands reproduced the saved schedule byte for byte locally. Platform differences can affect ties.

    python3 -B -I orbit/search_orbit.py candidate.json
    cmp candidate.json orbit/schedule.json

The [search log](search.log) reports zero-based round indices, trial excesses at 3.25885804 and a width-one pair of weights. Intermediate trials use 60 or 85 rounds. The certificate uses 85.

This extends [Jason Champagne's iterated construction](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and [Rethna Pulikkoonattu and Pavan Shivaram's two-tree code](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree). OpenAI Codex performed the additional search, implementation and checks.
