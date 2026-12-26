# A choice of list pairs for the seven-cycle

**Provisional computer-assisted result, 25 December 2026**

\[
\Theta(C_7) > 325885767862812/10^{14} = 3.25885767862812.
\]

The two arithmetic checks passed. The extension below needs independent mathematical review and has no Lean formalization. The earlier Lean results apply to their own witnesses.

## GitHub comparison

| Construction | Strict lower endpoint |
|---|---:|
| [Pulikkoonattu and Shivaram, two-tree snapshot](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree) | 3.25885749276528 |
| [Local 208-row certificate](../../c7-pair-trades/strongest.json) | 3.25885763677835 |
| [Champagne, sixty rounds, PR 1461](https://github.com/teorth/optimizationproblems/pull/1461) | 3.2588576710968 |
| [This 65-round schedule](schedule.json) | **3.25885767862812** |

The gain over PR 1461 is 0.00000000753132. Its [repository summary](https://github.com/champagnej/c7-matching-9a) describes 220 intermediate rows. We could read the claim but could not download that witness for replay. This construction starts from the local 208 rows and uses the earlier [iterated checker sources](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated). No priority claim is intended. OpenAI Codex performed the additional search, wrote the checks and prepared this note.

## Replay

Use Python 3.10 or later with assertions enabled. From the workspace or extracted archive root run

    python3 -I -B multilist/verify.py
    python3 -I -B multilist/audit.py
    python3 -B multilist/test_verify.py -v

[verify.py](verify.py) pins the original public data and integer checker. It checks separation, the extended rules, tree legality and both sides of the root bracket. [audit.py](audit.py) uses the upstream cell-box checker for the base geometry and a separate 80-digit downward-rounded recurrence for the new weights. It relies on verify.py for the new separation rules. [verification.log](verification.log) records both runs.

At the claimed endpoint the terminal weight exceeds one by at least 1.7772 × 10⁻¹². At 3.25885767862813 its upper estimate falls below one by at least 3.7067 × 10⁻¹³. All operations for the weight are sums and products of nonnegative terms, starting with an enclosure of the inverse fifth power. The weight strictly decreases because every terminal product fixes at least one letter. The upper endpoint brackets this witness only.

The [general upper bound](https://teorth.github.io/optimizationproblems/constants/9a.html) remains Lovász's \(7c/(1+c)\), where \(c=\cos(\pi/7)\). Its decimal upper rounding is 3.31766720739409540. The checker substitutes the inverse map into \(8c^3-4c^2-4c+1\), which vanishes at the desired cosine and increases above 4/5. This only improves the displayed precision.

## What changed

An intermediate list pair has two weights \(P,Q\). A branch of a private tree may value a unit of Q more than a unit of P. Two branches can prefer different pairs at the same width. The search optimizes several objectives \(P+\lambda Q\) and lets a join choose among their solutions. Extending a middle block of the old schedule from 51 to 65 total rounds alone left its integer lower estimate on the same side of one at both neighboring test rates, as checked by test_verify.py.

The seed, public products, intermediate rows and 18 terminal triples come from ../c7-pair-trades/strongest.json. Only the private trees and the recursion change. Each round uses the same 89 tree tuples distributed across widths 1 through 10. Width 11 has no reachable entries. Each tuple applies all rows for its width separately. Tuples are alternatives. Their weights are never added to one another. The final private widths are 15, 18 and 22.

In schedule.json, tables[k-1][j] is zero-based option j for width k. Leaves a and b give the two original orientations. A two-child node uses the original main-only rule. A five-entry node [left,right,g,i,y] selects three options from the previous round at the width of left. An index of −1 keeps the ordinary terms for that choice. The three slots control the following substitutions in the original rules.

| Slot | Roles | Replacement |
|---|---|---|
| g | I and T, X, L | NG becomes pG and AG plus DG becomes qG |
| i | G and T | NI becomes rI and AI plus DI becomes sI |
| y | Y and Z, W | NG becomes uG and AG plus DG becomes vG |

Here (p,q), (r,s) and (u,v) denote the three selected pairs. The last slot replaces the old global renewal threshold. A slot always chooses both members of the same pair.

## Why this gives a lower bound

A partial word is a word over the seven letters and a wildcard. Two words separate if some position fixed in both has cyclic distance two or three. Write the weight of a word fixing d letters as \(t^{-d}\). A product on disjoint coordinates multiplies weights. A union adds weights when the pieces are mutually separated. Padding by wildcards preserves both separation and weight.

1. **Invariant for a pair.** Each pair at width k consists of two internally separated families that separate from each other. The second family also separates from the ordinary even family N on the same k public blocks. Extra coordinates in N are wildcards. Initially use the even and odd products of the 322 even and 45 odd seed words. Swapping A and D preserves parity.
2. **Private trees.** The original plain recursion partitions the seed products by parity, with A and D splitting the odd part. A plain subtree permits no calls. On a spine its right child is plain, so H, V and B still have their ordinary realizations. The ordinary N, A, D can therefore coexist with the extended labels on that spine. The checker enforces these restrictions and checks the original plain laws. At a calling join align the public coordinates of each selected pair with the left child's ordinary seed blocks. Give each call separate extra coordinates, padding the other families with wildcards. Besides the existing relations, the only left edges used are pq, qN, rs, sN, uv and vN and their reverses. No separation between different options is needed. For all eight call patterns and the main-only rule, check_rules tests each pair of pieces in each output and every cross pair required by the original full relation. Each test needs separation on at least one child. This proves the private induction step.
3. **New pairs.** Concatenate a public word with a product of private labels from its row. Different rows separate publicly or in a private column by the row checks. Within a row, the product factors are internally separated. Assign a word to the second list exactly when its public part separates from all even seed products. The verifier computes possible parities of confusable seed products at a leaf and adds the sets modulo two at products. A free block permits either parity. This establishes the invariant for each option separately. The construction uses only earlier rounds, so all spans are finite.
4. **Terminal step.** Apply the same private induction to the three terminal trees. Every pair of terminal triples separates in a private column. The integer lower estimate certifies weight \(W>1\) for their union.
5. **Ordinary words.** Let m be the common padded span. A zero-cost word would be alone, contradicting \(W>1\). For length j below m use one word. Otherwise choose a partial word x, fix its specified letters in the first m positions and recursively fill the remaining \(j-d(x)\) positions in order. Distinct choices of x already separate. Induction gives \(M_j\ge t^{j-m}W^{\lfloor j/m\rfloor}\). Taking j a multiple of m with \(W^{j/m}>t^m\) yields an independent set larger than \(t^j\). This is the [original partial-word conversion](../../../C7Lean/Seven/Conversion.lean).

## Search and next experiments

Run the optional heuristic from a new output path.

    python3 -B multilist/search.py candidate.json
    cmp candidate.json multilist/schedule.json

[library.json](library.json) stores candidate tree shapes from the old schedule and local subtree edits, plus starting weights. The shape flags mark legal join types. The optimizer refits the slots, tries 18 ratios from 1.02 to 1.11, updates one column at a time, and removes unused and duplicate choices. Its twelve optimization passes are separate from the 65 rounds in the actual certificate. Floating-point ties can affect reproduction. Verification uses only the saved certificate and base data.

A targeted next search would vary the public rows separately for each ratio, then check each alternative's row pairs independently. The invariant above still works because it makes no cross-option separation assumption. Formalization can likewise replace the old one-pair invariant by a family indexed by width and option, with three independent selections at a join.
