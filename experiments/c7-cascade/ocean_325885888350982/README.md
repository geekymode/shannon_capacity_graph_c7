# A 2,247-round schedule for the seven-cycle

**Provisional lower bound** $\Theta(C_7) > 325885888350982/10^{14} = 3.25885888350982$.

The [fixed schedule](witness/schedule.json) has 2,247 rounds, 641 slots per round and 4,240 table entries. It improves the previous Parity endpoint of 3.25885887856619 by 0.00000000494363.

## What changed

Successive changes affect public factors on three to seven blocks. Tests check each intermediate table using public cells. This schedule selects those choices 846,286 times. The verifier checks all explicit sets and all retained calls against the other rows. The last section describes the changes.

The search used derivatives to rank choices. The verification reads the fixed choices and uses no search scores. The [integer calculation](witness/integer.log) at scale $10^{50}$ and the [80-digit downward decimal calculation](witness/decimal.log) both give terminal weight at least **1.00002500712438941**. All [42 structural tests](witness/tests.log) passed. Both arithmetic paths use the same separation construction. Independent review and full formalization of that construction remain open.

## Replay

From the repository root use Python 3.10 or newer with assertions enabled. Only the standard library is needed.

    python3 -B -I experiments/c7-cascade/ocean_325885888350982/replay.py

To run only the integrity check, append `hashes`. To run a single verification, append `tests`, `integer` or `decimal`. The full calculation can take over an hour. The runner checks [SHA256SUMS](SHA256SUMS) before starting and compares the two arithmetic outputs with the recorded logs. Test timing varies by machine.

The [checker](witness/verify_compass.py) and the support files here are pinned copies of the files used for verification. They resolve relative to this directory. This keeps the result reproducible when the surrounding experiments change. The Crest schedule is a regression input. The earlier iterated verifier and audit in `source/iterated/` are Jason Champagne's work. The construction also builds on VOID's isolated-pair observation and the earlier public projections in this repository.

OpenAI Codex assisted with the search, implementation, local verification and documentation. The calculations establish a strict lower endpoint under the construction's separation argument. They give no upper bound on capacity.

## Joint assignments at width one

A direct option tagged `small.0` may choose one of nine additional assignments. Each uses the same two private trees and a subset of the original public words. For each nonisolated public word, collect every private label pair attached to it in the short table. The optional integer branch selects a set of edits to these incidences. In the following table each listed word undergoes the full replacement in its row. Group C acts after B.

| Group | Public words as base-seven integers | Before | After |
|---|---|---|---|
| A | 15910 | VJ, XV | VT, VI, XV |
| A | 15953 | HK | HG |
| B | 12277 | VJ, XV | VT, VI, XV |
| B | 14328 | HK | HG |
| C | 16204, 10219 | BB, IH | BB |
| C | 15910, 12277 | VT, VI, XV | VT, VI, XV, IH |
| D | 14733, 13158 | KZ, XR | XW |
| D | 2385, 12864 | BY, VV, IR, JZ | BY, VV, IW |

Branch 14 uses A. Branch 15 uses A and B. Branch 16 uses A, B and C. Branch 17 uses A, B and D. Branch 18 uses all four groups.

The last four alternatives jointly repack a word and two of its neighbors. They each begin from the unedited table. At both 16204 and 10219 they drop IH and keep BB. Branches 19 and 20 assign HY, VW, TV and IV at both 15910 and 12277, and GH at both 15953 and 14328. Branches 21 and 22 assign VB and `*V` at both 15910 and 12277, and drop all assignments at 15953 and 14328. The wildcard leaves the first private tree free. Branches 20 and 22 also apply group D. Without a branch, the original direct option is unchanged.

To check separation, regroup the 680 nonisolated words by private label pair. Each resulting public list must be internally separated. For every two different pairs, either a private coordinate separates under the full label relation or the two public lists must separate from each other. This includes comparisons between incidences of a single public word. All active words must avoid the 30 isolated words and the two removed prefix words. The isolated words retain their own row with both private coordinates free. The operations on the private trees and the prefix construction are unchanged. These checks suffice by separation of products on disjoint coordinate sets.

The compiler tests the entire regrouped table using closed neighborhoods. A separate test constructs cell sets for all nine alternatives and repeats the public separation checks. The arithmetic evaluations recompute the four signs on the resulting lists. Neither evaluation relies on the derivative scores used in search.

## Nested public calls

This construction extends the call rule in [Prism](../prism/README.md). It uses the four signs defined in [Orbit](../orbit/README.md). Write E for the ordinary even reference on the relevant blocks and f for the public block isometry of order four. The frozen even reference in a public projection is f(E).

At a join, the three possible pairs of labels are (p,q), (r,s) and (u,v). For each pair that is used, the local comparison rules require separation within its union and separation of the second part from f(E). In the compiler the additional comparisons are pq, rs, uv, qN, sN and vN, together with their reversals. A comparison against N freezes its reference. Any required comparison between products that use unrelated calls must be established on another factor.

An integer slot selects the original call. A singleton array [j] in a public node selects the unrotated call to slot j of the previous round at the left child's width. In either case start with the separated union from that slot, using a common copy for both parts. The following rule determines the partition and the emitted word.

| Descriptor | Second part contains w when | Word emitted | Signs emitted |
|---|---|---|---|
| j | sign 0 of w is −1 | f(w) | (b,c,d,a) |
| [j] | sign 3 of w is −1 | w | (a,b,c,d) |

Here (a,b,c,d) are the signs of w in order. The first part is the complement in the same union. Each choice preserves separation of the union and the weight. A negative sign 0 means w separates from E, so f(w) separates from f(E). A negative sign 3 means f³(w) separates from E. Applying f shows that w separates from f(E). Both rules therefore prove every required comparison of the second part with the frozen reference.

This argument applies at each public node. The induction on rounds supplies its slot. The induction on the tree supplies the other child, and every comparison assigned to a child is still checked there. Within a node both labels of a pair use one fixed descriptor. No choice depends on the individual word of the other child, except for the already coupled suffix rule at the root described below. Signs of disjoint products multiply coordinate by coordinate. These facts let the induction continue unchanged above a nested call.

`setup_public.py` checks the tree modes, slot widths and permitted descriptors. The private part of a prefix and the terminal trees retain the original grammar. Plain subtrees cannot call a slot. Two-element descriptors remain restricted to the second pair at a non-prefix public root. Both arithmetic evaluations use the actual trees, including all nested descriptors. The numerical search has no role in either evaluation.

## Two tests for the common suffix

For branch indices 7 through 13, subtract seven to obtain the comparison rule below. These options also change the choice at coupled r and s calls. When the shared suffix has a nonzero first sign, use the second pair of calls. When the sign is zero use the first. The other indices keep the original test, which selects the second pair only for a positive first sign.

Both sides of a coupled call use a single identical suffix list. Different suffixes already separate on the suffix. Equal suffixes have the same sign and therefore select the same pair, which separates by the earlier induction. In either case the two filters partition the suffix family. The compiler stores flags 0 and 1 for the original partition and flags 2 and 3 for the new partition.

## Assigning a comparison to a child

For each projected option, the optional integer branch in the continuation dictionary chooses one allocation of the recursive separation tests. Indices 14 through 22 are reserved for the direct width-one alternatives. Indices 23 through 25 select the direct width-two alternatives below. The index is fixed in the certificate before any option is evaluated.

For two terms at a product, compute which children can establish separation. If there is only one eligible child, the compiler always requires it to do so. If both qualify, the original rule chooses the right child when either left label is N and the left child otherwise. Index 0 retains this rule. Index 1 also chooses the right child when a left label is H. Index 2 adds V to the original rule instead. Index 3 chooses the right child whenever possible. Index 4 always assigns a tie to the left child. Index 5 uses the original rule and also assigns ties to the right when the right subtree has more than one leaf. Index 6 extends the original rule in the same way when the left subtree has at least three leaves. Missing indices mean 0.

An assigned comparison still requires actual separation. The recursion checks the corresponding descendant edges or uses the same justified call obligations. It verifies the leaf lists against their required neighbors after all substitutions. At a prefix projection, right comparisons use the original full relation. The alternate allocations use separate cached projection plans and the same expression store. They do not mix terms from different allocations in a single option.

These choices preserve separation by the same induction on products. The four signs are recomputed from the resulting expressions. The remaining rules below apply without change.

## Expanding the two-block direct table

For a base option of public width two, distribute its public unions into 61 products. Each keeps the private label of the original row. Within a product the two factors are on disjoint blocks. Between products with no separating private label pair, require separation on at least one common public block. This test includes products from the same row.

Visit products and then their two positions in order. The five possible substitutions are listed in SWAPS in the projection source. An incoming word must conflict only with the outgoing word in that factor and must separate from every neighbor for which the other factor does not establish separation. Keep the isolated and prefix symbols unchanged. Reject any loss in the count of odd-only products in the original orientation. Nine substitutions pass. Each preserves this count and cardinality. Regroup the 61 products into the original 17 rows with their original private labels. Recompute the full four signs on the resulting lists because later rotations can distinguish the alternatives.

The compiler rechecks all required pairs after all changes. A separate cell test checks cardinalities, internal separation, the isolated and prefix conditions for additions and all pair obligations. This establishes the same separation invariant before applying the optional last-block substitution and subsequent completion. The other tables use the Relay construction below.

## Reassigning two row pairs

In a two-column option (tag d), number the 18 triples from zero. Keep the original third column. In the first public block of triple 10 (TVK), replace the two words 14328 and 15953 by 12277 and 15910. The new list is internally separated, its size is unchanged and the additions separate from the isolated and common prefix symbols.

When the third column provides no required separation between two triples, test the actual first lists against each other. For every pair still needing separation the second column has the full relation. In addition to all the usual edges of the second projection, impose edges (10, 6) and (10, 8). These are exactly the extra pairs detected by the first-list test. The recursive projection checks these edges along with its previous obligations. A test reconstructs the outstanding pairs using disjoint cells in place of cyclic neighborhoods.

This proves separation between different triples. Within a triple the two public factors occupy disjoint blocks and the private factor is unchanged. The optional isolated last-block substitution applies after forming the product, as in Facet. All options with other tags keep the Exchange construction below.

## Two additional guarded substitutions

The projection compiler uses the [Prism construction](../prism/README.md) with two further substitutions in the original base-seven encoding. They replace 8601 by 6494 and 1321 by 15685 where allowed. The program visits only unfrozen public leaves. It preserves the ordinary parity reference and leaves the private seed unchanged.

For each substitution the incoming word must conflict with exactly the outgoing member of the current list and separate from every member of every required neighboring list. It must also separate from the isolated public symbols and the common prefix symbols. The compiler checks the size and internal separation of each resulting list and rechecks every required edge with both final lists. The shared suffix at a coupled call remains a single list. These are the same local obligations as in Prism. A test additionally checks the two incoming words by cell occupancy and verifies that both substitutions occur.

The [projection source](witness/projection.py) uses the same recursive edge construction as Prism. Both public projections use it, including the permutation for the second column. The existing four-orientation sign computation runs on the actual replacement words. The remainder of the certificate uses the four-sign completion rule below. The test comparisons with the earlier arithmetic recurrences keep the same modified leaves in each calculation.

## Why conditioning on four signs preserves separation

Start from the [Zenith induction](../zenith/README.md) and the [Surge convention for free public blocks](../surge/README.md). Use the guarded public projections above with the original private joins and finite prefix substitutions. Each ordinary option first yields a separated family before completion. For each member count the occupied public blocks, reserving the full declared width of every earlier call. The remaining n public blocks are free. Read them in coordinate order.

Let f be the order-four block isometry from [Orbit](../orbit/README.md). The occupied part has signs x₀, x₁, x₂, x₃, where xᵢ records compatibility of its image under fⁱ with the even and odd reference products. The three signs +1, −1 and 0 mean even only, odd only and both. With no occupied blocks use four positive signs. Multiplication of signs describes concatenation on disjoint blocks.

Each dictionary entry fixes one continuation for each n and sign vector. For n = 0 keep the word. For n positive the available continuations are

* leave all free blocks wild,
* use the reduced initial product of width n, or
* use the full separated union of one active slot at width n from the preceding round.

For either nonempty family the policy can apply f to the power q on all n public blocks, using q from zero through three. Give the continuation fresh private coordinates and pad to a common length. A block isometry preserves cyclic separation and the number of fixed letters. Since it acts only on public blocks, it preserves separation witnessed on private coordinates as well.

Distinct pre-completion words already separate on two fixed letters in a common position. Filling free coordinates never changes that position. For the same pre-completion word, the rule selects a single family. Its distinct members separate by the induction hypothesis and the isometry. This argument needs no cross-separation of different continuations. In particular the policy may depend on all four signs even if two different words choose different families.

If the continuation has signs y, the resulting signs are \(x_i y_{(i+q)\bmod 4}\) for each i. The all-wild choice contributes four zero signs. Split off as Q exactly the members with first sign −1. They separate from the even reference by definition. The remaining members form P. This proves the same two invariants needed by all subsequent calls. The original suffix-dependent choices are evaluated before completion. The common two-symbol prefix substitution still applies because the two symbols are invariant as a set under f, and the retained public letters in every orientation separate from them.

The terminal joins, finite prefix weights and recursive filling of free letters are unchanged. In particular a finite terminal family of padded length m and weight W at argument t gives at least \(t^{n-m} W^{\lfloor n/m\rfloor}\) ordinary separated words at length n. For W greater than one this exceeds tⁿ at a sufficiently large multiple of m.

## Reading the certificate

The continuations array parallels the option tables in schedule.json. Each entry maps a free width to a map from sign codes to pairs [j, q]. Encode a sign vector as the four base-three digits xᵢ + 1 with the first sign most significant. The index j = −2 leaves the blocks wild, j = −1 selects the initial product and j ≥ 0 selects a preceding-round slot. The integer q gives the rotation. When a rule is absent use the original completion with q = 0. A positive first sign uses fill[n−1], a negative first sign uses the seed and a zero first sign leaves the blocks free.

The integer verifier groups the public expression by occupied width before evaluating its terms. The decimal verifier tracks the number of occupied blocks during evaluation and determines the free width by subtraction. Both use the same underlying separation compiler. The structural tests include comparison with the preceding verifiers when the new rules are removed, a short interval check with the rules enabled, malformed rules and sign indexing.

## Width-two choices

A branch on a direct width-two `base.j` option has index 23, 24 or 25. These choices change rectangular products in the 61-product table above. Keep both private trees and the original isolated-word continuation.

Use coordinates 0 and 1 in product order. Let P consist of the 288 nonisolated words having all three private pairs HK, VJ and XV in the original short table. To make an edit on coordinate q, use P in the other coordinate and include the 30 isolated words there only if q is 1. For a word in this other coordinate with signs (a,b,c,d), require d = 1 and all signs nonnegative. For family A also require a = 1. For family D instead require b = 1. This gives 174 and 204 partner words for A, and 199 and 218 for D, in order of q. Apply each selected family in both coordinates.

| Family | Words in the edited coordinate | Remove | Insert |
|---|---|---|---|
| A | 15953, 14328 | HR | HG |
| A | 15910, 12277 | VJ | VT, VI |
| D | 14733, 13158 | KZ, XR | XW |
| D | 2385, 12864 | IR, JZ | IW |

Index 23 applies A, 24 applies D and 25 applies both. Each edit removes the intersection of a rectangular product with the specified rectangle. The complement splits into disjoint products by first taking words outside the edited set in one coordinate, then taking the remaining words outside the set in the other coordinate. The implementation checks that each private pair lost exactly the requested area before adding new products.

The resulting families contain 71, 73 and 83 products respectively. Every fixed factor is internally separated and avoids both prefix exits. For every two products without separation on the private labels, at least one pair of corresponding public factors must separate. A free factor cannot establish this comparison. The test includes products with the same private labels. These checks suffice for the entire family even when several edits interact. The compiler then groups products by private labels and applies the usual isolated-word rule. Each arithmetic check recomputes the signed profiles after these operations.

## Isolated pairs and a second assignment on the isolated slices

Indices 26 through 30 refine option 23. Indices 31 through 35 refine option 25 in the same order. For each sequence of five, the first retains the rectangular edits and frees private coordinates on isolated pairs. The second and third replace one assignment on isolated slices, first without and then with the freeing operation. The fourth and fifth do likewise for a second replacement. Index 36 adds only the freeing operation to option 24.

The replacement acts only on family A when the first word belongs to the 30 isolated words. On that part of the rectangle replace the edits in family A by the following changes in the second word. At 16204 and 10219 remove IH. At 15953 and 14328 remove HR and at 15910 and 12277 remove VJ and XV. In the first replacement add GH at the former two words and HY, VW, TV and IV at the latter two words. In the second replacement add nothing at the former two words and VB and `*V` at the latter two words.

For the freeing operation, group five-letter words by which products contain them and which contain a different neighbor in the corresponding coordinate. A free factor counts as a possible conflict. Cross the two groupings and select occupied pairs with no conflicting product using a different public pair or a free factor. Exclude pairs whose second word is already isolated. Exactly 92 public pairs remain. Each has five private labels BB, HR, IH, VJ and XV. Remove all five at each of these public pairs and use a single unrestricted private product there. The full public pair already separates from every other term. The final rectangular separation checks run after all substitutions, including comparisons with the new unrestricted products.

## An additional private exchange on 29 public pairs

Options 37 through 41 start from options 28, 33, 36, 26 and 31 respectively. Group the words in each coordinate by exact product membership and by membership of their other neighbors. Consider each pair carrying BB, IH and XV with no additional label except possibly VJ. Leave the BB and any VJ in place. Exchange IH and XV for KV and JH if the two incoming labels separate from the labels on every conflicting public pair, including products with an unrestricted factor. Omit the pairs already handled by the isolated-word continuation.

All selected public pairs carry BB, so any two distinct selected pairs already separate on the public coordinates. It is therefore valid to choose the exchanges simultaneously. The compiler requires exactly 29 changes and repeats the complete product comparison after applying them. The cell tests separately check the resulting products and the areas with KV and JH.

## A 14-row prefix projection

At width one the prefix option `p` can use a different table before the public projection. Indices 42 through 48 use this table with comparison rules 0 through 6 respectively. In the original 14-row short table replace the public set indices 0 through 7 by the successive labels G, B, I, T, V, T, H and X. Keep the original private pairs. The resulting triples in order are

    IHB IXH BIH BBB GVB THK VVV HXR HKZ TVJ VBY VIR VJZ XXV

Every pair of triples separates on at least one coordinate under the full private relation. The compiler checks all 91 comparisons before projecting. Whenever the final two coordinates do not establish separation, the first labels must separate. These required first-coordinate comparisons are the inputs to the same public projection as before. This replaces only the source table for the selected option. The terminal table and the other public choices keep their original triples.

## Private triples at a recursive prefix

Index 49 changes the explicit rows of a width-one prefix with public leaf b. The first two call pairs must be present and the third must be absent. Each pair uses one fixed slot and one orientation. The right private child and both remaining private trees retain their schedule entries.

To specify the constant table, expand the ordinary 18 triples using leaf b, a dummy right child a, and active call pairs p,q and r,s. Save the 11 rows with a free public position or a call symbol by their symbol and private triple. The dummy slot numbers are discarded. For the remaining rows collect the incident private triples for each explicit public word. At 15910 and 12277 add THT and TLH. At 15953 and 14328 remove THJ, TVK and TLV and add THI and TVG. Regroup the explicit public words into 35 lists by private triple.

The following direct checks establish separation of the resulting 46 rows. They also explain why the choice of dummy child and slots does not affect the proof.

1. Each explicit list is internally separated and avoids the two prefix exits. For two explicit lists lacking a separating private label pair, require public separation on every comparison.
2. Two symbolic rows without a separating private pair must use opposite sides of the same call pair. A free public position never suffices for this comparison.
3. Between an explicit row and a symbolic row without a separating private pair, the symbol must be q or s and all words of the explicit row must belong to the frozen even reference f(E). The second part of each call separates from that reference in either permitted orientation.

These checks apply to the entire edited family. Substitute the actual calls from the chosen prefix, using the same slot descriptor for the two sides of each pair. The three private columns use the full private relation regardless of which admissible private trees supply their values.

## More prefix assignments

Indices 50 and 51 extend index 49. In either case drop VBY and VJZ at 15910 and 12277 and add VBI and VIL there. The remaining edits are as follows.

| Index | Additional triple at 15910 and 12277 | Remove at 15953 and 14328 | Add at 15953 and 14328 |
|---|---|---|---|
| 50 | VLT | HKZ, HLK | HLG, HKL |
| 51 | VTL | HKZ | HGL |

Indices 52 through 54 instead use the 14 triples of the short prefix projection as the input to the same constant expansion. They retain its nine symbolic rows. Index 52 adds VTK, VLZ and TXV at 15910 and 12277. It removes HJZ, VXR and TXV at 15953 and 14328 and inserts HIZ and VGK there. Index 53 adds TLZ at 13158 and 14733, and replaces TJZ by TIZ at 12864 and 2385. Index 54 performs the edits of both 52 and 53 together. The complete row comparisons from index 49 apply separately to every resulting table, including all comparisons with symbolic rows.

## Two further exchanges in the 14-row prefix

Indices 55 and 56 start from assignments 52 and 54 respectively. At 15910 and 12277 replace TVJ with TVT and TVI. At 15953 and 14328 replace THK with THG. Keep the remaining assignments and the nine symbolic rows. The compiler checks the entire edited table against the same explicit and symbolic separation requirements as for index 49.

## A free public position in a recursive prefix

Indices 57, 58, 59 and 60 start from 55, 56, 52 and 54 respectively. Keep every explicit assignment. Delete the symbolic rows (p, GXH) and (q, GXV). Insert (*, GLH), (p, GKH) and (q, GKV). Keep the r and s rows intact. This gives ten symbolic rows, with all comparisons checked again after the change.

To see the effect on weight, the private valuation of X equals the sum of those of L and K, and the valuations of H and V agree. These identities follow from the sums of constituent private lists. At fixed choices, the difference is therefore the private weight of GLH times the difference between the completion of a free public position and the union of the p and q calls. This identity motivates trying the change. The separation checks and the arithmetic evaluation both use the actual new rows.

## Recursive prefixes on two public blocks

Indices 61 through 68 use a prefix whose public child joins two b leaves. The public child and the root each have the first two call pairs active and the third absent. Either permitted orientation is allowed on each active pair. The two levels have separate calls.

Expand the ordinary prefix with comparison rule zero into 95 products and 11 outer symbolic rows. In a product the second factor is an explicit list. The first is either an explicit list, a free position or a side of a call of width one. Upper case P,Q,R,S denote sides of calls of width two. Lower case p,q,r,s denote sides of calls of width one. The compiler constructs this incidence pattern with dummy slot numbers and replaces the symbols with the actual descriptors of the schedule after checking the edited products.

Let U be {15910, 12277}, V be {15953, 14328} and S be the intersection of reduced public lists 3 and 5. The set S has 318 words and is disjoint from U and V. For indices 65 through 68 restrict S to the 204 words whose first sign is positive. These choices of S determine only which public products to edit. Neither creates an additional separation rule.

| Edit | Product | Remove | Insert |
|---|---|---|---|
| A | U × S | None | THT, TLH |
| A | V × S | THJ, TLV, TVK | THI, TVG |
| B | S × U | None | HTZ, THY, TVZ |
| B | S × V | HKZ, THJ, VJZ | HGZ, VIZ |
| C | S × U | None | HLZ, THY, TVZ |
| C | S × V | THJ, VJZ | VIZ |

For each size of S use A alone, B alone, A together with B, or A together with C, in that order. To delete X × Y from a rectangle M × N, retain (M ∖ X) × N and (M ∩ X) × (N ∖ Y). The compiler counts the removed area for each triple. It requires exactly the target area and repeats every pair comparison after all insertions.

Every explicit list must separate internally and avoid both prefix exits. For two products without a separating private coordinate require separation between the second lists or between the first factors. At the first factor two symbolic sides may separate only as opposite sides of one fixed call. A second side q or s also separates from any sublist of the frozen even reference E on one block. No such comparison can use a free symbol.

An outer symbolic row and a product lacking private separation require Q or S as the outer symbol and two explicit factors. Both factors must lie in E or both must lie in the frozen odd reference O. Thus the product is contained in the two-block even reference (E × E) ∪ (O × O), from which the second call side separates. Two outer symbolic rows without private separation must use opposite sides of one fixed pair. No inference identifies calls at different widths.

These comparisons and disjointness of the coordinate blocks prove separation for every substituted schedule. A separate test repeats the explicit comparisons with cell boxes. Completion of free blocks and the terminal calculation are unchanged.

## Additional exchanges on the 204 slices

For odd indices 69 through 75 start with option 67. For even indices 70 through 76 start with option 68. Apply the indicated edits to both words of U or V, using the restricted 204-word S in both directions.

| Edit | Product | Remove | Insert |
|---|---|---|---|
| D | S × U | TLV | TTV |
| D | S × V | TKH | TGH |
| E | U × S | VBY, VJZ | VBI, VIL, VLT |
| E | V × S | HKZ, HLK | HLG, HKL |
| F | U × S | VBY, VJZ | VBI, VIL, VTL |
| F | V × S | HKZ | HGL |

Options 69 and 70 use D and E, 71 and 72 use D and F, 73 and 74 use E only, and 75 and 76 use D only. The compiler recomputes the full product comparisons on each edited table, and the separate cell test repeats them. The dummy calls, the actual call substitution and the eleven outer symbolic rows are unchanged.

## Three and four public blocks

Options 77 through 82 apply at width k equal to three or four. The public subtree is a left-associated sequence of k leaves of type b. As at width two, every join on this chain including the root has two active call pairs and no third pair. Expanding the unedited prefix gives 264 products at width three and 722 at width four, counting symbolic rows. In a symbolic row the first factor consumes j initial blocks and every remaining factor consumes one block. The symbol therefore refers to the unique call at width j, or to j free blocks when the symbol is a star.

Select one coordinate and put U or V there. Put S in all remaining coordinates. Options 77 through 80 use the restricted 204-word S, while 81 and 82 use all 318 words. The following edits refer to the preceding two-block tables. They change the private triples on the indicated products only.

| Option | First coordinate | Each subsequent coordinate |
|---|---|---|
| 77 and 81 | A | B |
| 78 and 82 | A | C |
| 79 | A and E | B and D |
| 80 | A and E | C and D |

To subtract the product of the target lists, group remaining tuples by the first coordinate outside its target. In that coordinate take the set difference. In earlier coordinates take the intersections and in later coordinates take the original lists. This decomposition is disjoint. Count the volume removed for every affected triple and require exactly twice the size of S raised to the power k minus one.

The checker requires internal separation and avoidance of the exits for each explicit factor. For a pair lacking private separation it first tries the aligned explicit factors from the right. At equal initial widths, opposite sides of the same pair separate. At unequal initial widths a symbolic first factor can use the even-reference comparison only when it is q or s and the other product is explicit on the entire matching prefix. This also applies at width one. A product of sublists of the one-block even and odd references lies in the frozen even reference when the count of odd factors is even. This follows by induction from the ordinary join rule. A free position gives no separation. The separate cell test computes all attainable parities for the explicit prefix and repeats every comparison.

Each active pair uses the actual slot and orientation in the schedule. No comparison uses the dummy indices from the expansion. Private coordinates, completion and terminal evaluation obey the preceding rules.

## Direct tables on three public blocks

Options 83 through 86 apply to a direct projection of kind 0. Its public subtree has shape ((a,b),b) with the first two call pairs active at each join. Only the second pair of the root may switch between two slot descriptors according to the last block. The remaining private labels in each row are its last two characters.

Expand the ordinary projection with comparison rule zero. This gives 106 products. In a switched projection generate the common suffix list for r and s by retaining its whole list once during expansion. Require this list to be identical across every switched occurrence. At substitution time partition the actual list using the ordinary two filters. For distinct suffixes its internal separation suffices. Equal suffixes select the same slot and orientation for the two opposite sides, so they separate on the preceding two blocks.

Use the same U, V and S as in the prefix construction. At each of the three coordinates put U or V in that coordinate and S in the other two. Use the 204-word subset for 83 and 84 and the full 318-word intersection for 85 and 86.

| Option | Selected coordinate | Remove | Insert |
|---|---|---|---|
| 83 and 85 | U | LV, VK | HY, TV, VW |
| 84 and 86 | U | LV | HY, TV, VZ |
| All four | V | HJ, KH | GH |

The target products for different coordinates are disjoint since S avoids U and V. Subtraction, volume checks and comparisons are the same as for the wider prefixes. All edits are to explicit factors. The compiler repeats the comparisons on the final list of products, including the unchanged symbolic rows. The cell test checks the same products by computing disjoint cell sets.

For kind 0 with an isolated completion, trim the last factor of each product by deleting the isolated words. The additional row uses the union of the two unturned call sides on the preceding two blocks and the isolated list on the last block. The ordinary reduced-list checks apply to every explicit factor and ensure separation from that extra row. Trimming a switched row acts on the suffix list inside the filter.

## Direct tables on four public blocks

Options 87 through 94 extend the preceding direct projection to (((a,b),b),b). Only the final join can switch the second call pair. Options 87 through 90 use comparison rule zero. Options 91 through 94 use comparison rule two. In each group of four apply the edits for options 83 through 86 in order, putting S in all three coordinates other than the selected one. Execute the edit along all four axes.

The initial call width equals four minus the number of explicit suffix factors. It selects the corresponding join of the public chain. The same volume, exit, parity and pair comparisons apply. With a switch the root uses the common last list to choose the width-three call. The optional isolated row uses the union of the two unturned width-three sides. Both the neighborhood and cell checks are repeated for each of the eight tables with and without switching.

## Joint exchange along a four-word path

Take the ordered sets V, U, A and B, where A is {13158, 14733} and B is {12864, 2385}. The primary and secondary exchanges cannot simply be combined. In particular HY at 15910 and VV at 13158 fail to separate. The following replacements were found by jointly assigning private labels along the two paths (15953, 15910, 13158, 12864) and (14328, 12277, 14733, 2385).

Options 95 through 106 start from the same unedited direct projections as options 83 through 94, respectively. For each coordinate put the indicated pair there, with S in every other coordinate. The choice of the 204-word subset or the full 318 words follows the corresponding earlier option. Replace the following labels for both words of each pair.

| Pair | Remove | Insert with 204 partners | Insert with 318 partners |
|---|---|---|---|
| V | HJ, KH | GH | RH |
| U | LV, VK | HI, TV, VK, VL | HI, LV, VK, VL |
| A | KK, KZ, LK | RL and XR for odd indices, LR and RX for even indices | Same as for 204 |
| B | BY, IK, JZ, VV | BI, IR, JL, VV | BI, IR, JL, VV |

These edits replace the earlier direct exchanges in their entirety. All volume and comparison tests are repeated on the resulting table, including comparisons across the two paths. The four-word search is only a device for finding candidate labels. Verification checks the complete table.

## Direct tables on two public subtrees

Options 107 through 110 apply to kinds 0 and 1 at widths five and six. The left child is a chain of b leaves of width n minus two, with joins associated to the left. The right child joins a b leaf to an a leaf. The right child always uses its first two call pairs. On the left chain and at the root either use the first pair only throughout or use both pairs throughout. The root can also switch its second pair by the ordinary zero versus nonzero partition. No third pair occurs.

Use the same U, V, S and edits as in 83 through 86, respectively. For each choice of the distinguished coordinate put S in all other positions. When both pairs are active throughout, edit all coordinates except the first. When only the first pair is active on the left and at the root, edit just the two right coordinates. Use the private labels in their original order, then reverse them for kind 1.

Each symbolic factor records its width. Its position in the product determines the start of its block. A start and a width identify a unique left child of a join. The compiler substitutes the call from that join with its actual slot and orientation. For a switched root, the right suffix is shared between r and s before filtering. The two filters are complementary and act on the whole suffix. Equal suffix words choose the same pair and distinct suffix words separate within the shared suffix list. The test expands the unedited expressions as formal sums of ordered products and compares them with the ordinary projector, including the switched calls and isolated completion.

All inherited products retain their original comparisons after restriction. Every newly inserted product is fully explicit. The checker compares each of them with every surviving product and with all other insertions. A private separation suffices. Otherwise some explicit coordinate must separate, or the aligned explicit interval of a second-side call must belong to the even reference. This test uses the width of that call, including when the call occurs inside the right subtree. A separate cell test checks the explicit lists and these comparisons. Finally combine equal private labels by addition. The isolated completion and all free positions follow the original rules.

## Widths seven and eight

Indices 111 and 112 use two public subtrees. The right subtree is ((b,a),a) and the left subtree joins the remaining b leaves, associated to the left. Every join has its first two call pairs active. Only the root may switch the second pair. At every coordinate except the first, put U or V in the distinguished position and the restricted 204-word S in all remaining positions. Use the same edits as 107 and 108 respectively.

The root splits after n minus three blocks. To reduce the cost of the calculation, group terms of each private label by identical left factors and collect their right factors with multiplicities. Equal collections of right factors may then be shared by several left factors. Distributivity gives the original sum of products. For a switched pair each filter applies to its entire right sum. Filtering distributes over this sum because the choice depends only on the signs of the right word.

The cell test checks all inserted products against the edited family. In addition to the checks on the unedited projector, it compares the expanded ordered terms of the grouped and ungrouped edited expressions with isolated completion. Both calculations use the fixed schedule and preserve multiplicities.

## A second pair only at selected joins

Indices 113 and 114 apply at widths five, six and seven. In the left chain only the bottom join of two b leaves has a second call pair. All other joins of the left chain use only the first pair. The root uses one pair at width five and two pairs at widths six and seven. The right subtree is unchanged, and no switch occurs.

Use the same edits as 107 and 108 respectively at every coordinate except the first. The common partner set has 204 elements. The checkers repeat all volume and separation comparisons and the comparison with the ordinary unedited projection. At width seven they also compare the grouped and ungrouped edited expressions.

## Joint exchanges on wider public products

Options 115 and 116 use the two public subtrees of widths five through eight with all second call pairs active. Options 117 and 118 use the patterns of 113 and 114. In both cases the common partner set has 204 elements. At each coordinate except the first, apply the entire four-word path assignment of 95 for odd indices or 96 for even indices. This replaces the two-word edits at the affected coordinates. There are eleven inserted products for each distinguished position.

Every explicit product removed has its full volume checked. The ordinary public projection proves separation of the inherited rows after restriction. Repeat the comparison of every inserted product against all the rows, with the call comparison using the actual start and width. These tests include comparisons across the four-word paths. At widths seven and eight the grouped expressions also have to match the full expanded expressions.

## Two-word changes at widths nine and ten

Option 119 uses two active pairs at every join. The left subtree successively appends four b leaves to its initial leaf. At width nine the right subtree joins (b,a) to (a,b). At width ten it joins ((b,a),a) to (a,b). With a b leaf at the start, the second pair of the root can switch at width nine. An initial a leaf is allowed only at width nine with that switch. The switch uses filters 2 and 3.

Use the 204 positive words of the common set at all positions except the distinguished position. Apply the changes of option 107 there. At U replace LV and VK by HY, TV and VW. At V replace HJ and KH by GH. Repeat for each position, omitting the first if its leaf is b. The tests check every permitted shape, including all insertions, the volume of each deletion, and equality of the grouped and expanded expressions with multiplicity. The grouping splits the product after the fifth position.

## Assigning the first b leaf separately

Options 120 to 124 use the ordinary left chain with both pairs active at widths five through eight. Options 125 to 129 use the shapes of option 113 at widths five through seven. Divide the index by five and use its remainder. Remainder zero keeps the assignments at positions after the first. Remainders one and two use 107 and 108 at those positions, or 111 and 112 for the wider shapes, or 113 and 114 for the mixed shapes. Remainders three and four use 115 and 116, or 117 and 118 for mixed shapes.

Use the same set of 204 positive words in every position after the first. For the first position, perform the following changes to private labels before any reversal.

| Public pair | Remove | Insert |
|---|---|---|
| V | HJ, LV, VK | VR |
| U | KH | HJ, KH, LH |
| A | BY, IK, JZ, VV | BY, IR, JZ |
| B | KK, KZ, LK | RZ, VV, XR |

These products occupy a different region from changes at later positions because the four pairs are disjoint from the 204-word set. Separation is checked for the combined table, including between products inserted at different positions. All inherited products are unchanged or restricted. The tests check deletion volumes, explicit public sets, separation of inserted products, and expansion of the factored formulas at widths seven and eight.

## More products with an initial a leaf

Options 130 to 133 use an initial a leaf and the same 204 positive partners. Apply the assignment of option 107, 108, 115 or 116 respectively at every position, including the first. At width four the public tree either joins (a,b) to (b,a), with both call pairs at every join, or uses the left chain (((a,b),b),b) with the second pair enabled only at the bottom.

At widths five and six use the fully active shapes of option 107 with the first b changed to a. At width seven use the switched shape of option 111 with the same change. At width five also allow the pattern of option 113 with this initial a leaf. Switched roots use filters 2 and 3.

The tests expand the ordinary projection of each shape and compare all its terms to the unedited table. After each change they check every inserted product against all other products, including those with calls. The original separation argument covers the remaining, possibly restricted, products. At width seven they also expand the grouped representation to check multiplicities.

## Short chains with independent leaf orientations

Options 134 through 149 use left-associated chains of three or four leaves. Each leaf takes the value a or b independently. Every internal node has two active call pairs. The root may switch its second pair, using filters 0 and 1 for options 134 through 141 or filters 2 and 3 for options 142 through 149.

At a chosen position use the four pairs V, U, A, B in the order listed by edit_chain. Every other position takes its word from the 204 common words of positive first sign, except for the case below that uses all 318 common words. Subtracting 134 from the option and taking the remainder modulo eight gives the mode.

* At an initial b or a later a, use the exchange of option 120 at the first position, transported to the chosen position. For modes 6 and 7 replace the V list by VG and the U list by HI, HT, KH, LH.
* At an initial a or a later b, mode 0 leaves the list unchanged. Modes 1 and 6 give GH on V and HY, TV, VW on U. Mode 2 gives GH on V and HY, TV, VK, VZ on U. Modes 3 and 7 give the exchange of option 115. Mode 4 uses option 116. Mode 5 uses all 318 common words with RH on V, HI, LV, VK, VL on U, RL, XR on A and BI, IR, JL, VV on B.

Every removal checks the full product volume separately for each label. The tests compare the starting expansion with the recursive projection, including both switch rules. They check the internal separation of the physical sets and compare every inserted product with all surviving and inserted products. Calls use the same parity condition as the earlier tables. The unmodified pieces inherit separation by restriction.

## An alternative first-position exchange

Options 150 through 159 retain the shapes, partners and later positions of options 120 through 129 respectively. At the initial b, replace VR on V by VG and HJ, KH, LH on U by HI, HT, KH, LH. The lists on A and B stay fixed. This contributes one additional product. The tests check all the inserted products against the full table, including the products introduced by the later positions.

## Width-four trees with fewer calls or a balanced split

Options 160 to 167 use the left chain (((b,b),b),b). Both pairs of calls are enabled at the innermost join. The other two joins use only the first pair. Options 168 to 175 use ((b,b),(b,a)) with both pairs enabled at every join. Neither shape switches calls.

Subtract 160 or 168 respectively to obtain the mode of the short chain exchange. For these two shapes the starting V, U, A and B assignments have the first-position form at the first leaf and the ordinary form at each of the other three leaves. This includes the last a in the balanced split. The expanded projections determine these lists. The exchange checks that each removed label covers the entire specified product before introducing the new assignments.

Tests compare the starting expansions against the unmodified compiler for both orders of the private labels. They check every inserted product against all products, check the number of insertions and reject the wrong tree or a prefix request. The two arithmetic calculations evaluate only the fixed schedule.

## One-block exchanges with a free row

Options 176 through 203 use the one-block tables 57 through 60 as starting points. The four fields in each entry of `prefix.VARIANTS` give the starting table and three choices. All changes act on the explicit sets indexed by their private triples, except for the removal of one free row.

1. When the second field is 1, merge the TVI set into TVJ, delete TVT and move THG to THR. When it is 2, move THK to THR and VKZ to VRZ. Both choices use starting table 57 or 58.
2. When the third field is 1, remove the free GLH row. Copy the explicit BIH set into GLH and move GIH to GJH.
3. When the last field is 1, move VGK to VRR and VTK to VLR.

The construction checks the entire resulting table. Each explicit set must be internally separated and avoid the exits. Between rows whose private triples do not separate, two explicit sets must separate in the public coordinates. For an explicit set and a symbolic row the only exception allowed by the check uses the even reference and a q or s call. Two symbolic rows must form one of the existing separated call pairs. The cell tests repeat these checks using the occupied boxes of the explicit words.

## Replacing symbolic rows with explicit public lists

For options 204 through 231 use starting table 57, 58, 59 or 60 according to the remainder of the option number modulo four. Subtract 204 and divide by four, discarding the remainder, to obtain the mode. All donors refer to the starting table.

* In modes 0 to 3 remove the three symbolic rows (r, IVB), (s, IHK) and (s, IVJ). Delete VGK and copy the VKZ list to IVB. For modes 0 and 2 copy VIH to IHX and IVI, TXH to IVJ and IHK, and VTK to VGR. For modes 1 and 3 assign both IHR and IVJ the union of TXH and VIH, then copy VTK to VGK. The second pair of calls no longer contributes to this table.
* In modes 2, 3 and 4 replace the free GLH row with the BIH list and move GIH to GJH.
* In mode 4 also replace the free IXV row with the BIH list, move IIH to IJH and copy TXR to IRV.
* In mode 5 reassign GIH, HIH, IIH and VIH to the original lists of TVV, VIH, TXR and TXH respectively.
* In mode 6 delete the free IXV row. Copy BIH to IKV and TXR to IRV. Assign their union to ILV.

No assumption is needed about the weights of the removed calls or the free positions. The new construction checks the explicit rows for separation within each row, against the exits, against one another and against every retained symbolic row under the same conditions as the starting table. The cell tests check all 28 choices. The fixed schedule determines which choices enter the two arithmetic calculations.

## Joint changes to the explicit and free rows

Options 232 through 242 take their starting table from the first entry of each tuple in `prefix.JOINT`. Each of these tables has already removed the second recursive pair. The second tuple entry is always 1. Delete HVV and copy the explicit VKZ set to VVV.

The VGK and VTK sets in these starting tables agree. Remove both. If the third entry is 1, merge their common set into VXR, checking disjointness. If it is 2, use the common set once at VRR and once at VLR.

The fourth entry controls the free rows. At 0 keep both. At 2 replace the free IXV and GLH rows by copies of BIH, then copy TXR to GLV, IRV and ILV. At 3 replace just the free IXV row by BIH, remove IIH and copy TVV to IJH and TXR to IRV.

The compiler checks the entire resulting table, including every pair of new rows. The tests also check separation using occupied cells and compare the explicit sets of VVV and VKZ.

## Exchanging lists of products at width two

A list at a triple consists of all its ordered pairs of public factors. Use the original lists from table 69, except that option 246 starts from 74. Read every donor before deleting any lists. Keep the eleven outer rows unchanged.

* For 243, 245, 247, 248 and 249 delete HKK, VLT and HKL. Use the lists from HKZ and TGH together at HKK. Copy VLT to VTT. For 247 and 248 copy HKL to HGT and HRG. For the others also delete HLG, then copy HKL to HGX and HTG for 243 and 245, or to HGK, HTG and HGL for 249.
* For 244, 245, 246, 248 and 249 delete TVV, THI, THY and TVZ. Use the TKK list at TVV. Copy VLT to THI. For 246 also copy VIZ to THI and TVZ to TVL. In all other cases copy TGH to THI and TTV to TVL.

The checks compare every pair of products in the resulting table, even for products assigned to the same triple. They test each public factor for internal separation and exclusion of the exits, and test each retained outer row against every product using the two-block parity rule. The cell tests repeat the comparisons using occupied boxes.

## Exchanging product groups at widths three and four

The following table gives the edits for options 250 to 255. Each option uses a starting table at its own width. A group consists of all products under one private triple. Read all donors from the starting table. Delete the listed groups and append every indicated copy. Repeated destinations receive all the specified groups.

| Option | Start | Delete | Copies |
|---|---|---|---|
| 250 | 79 | VIK, VIL, VLT, HLG | HKZ and TGH to VIK, HKL to HLK and VIR, VLT to VJL |
| 251 | 79 | HKK, VLT, HLG, HKL | HKZ to HKK, TGH to HKR, VLT to VTT, HKL to HGR, HTG and HGL |
| 252 | 79 | HKK, VIL, VLT, HLG | HKZ and TGH to HKK, HKL to HXR, VLT to VJL |
| 253 | 80 | VIK, TTV, TGH | HKZ to VIK, TGH to TRH, TTV to TLV, HKL to VIR |
| 254 | 80 | VIK, VIL, VLT, HLG | HKZ to VIK, HKL to HLK and VIR, VLT to VJL |
| 255 | 79 | HKK, VLT, HLG, HKL | HKZ and TGH to HKK, VLT to VTT, HKL to HGX and HTG |

All copies retain the public factors and any calls. Validation starts again on the entire resulting table. Pairs with a common private triple must separate by their public factors alone. The cell tests check the same conditions using occupied boxes at each width.

## Changing several positions together at widths five through seven

Options 256 to 259 use the same shape and starting assignments as 121. Options 260 to 263 use 126, with its mixed shape and no switch. Number the four modes in each family from 0 through 3. The following changes act on entire lists of public products associated with private label pairs.

1. Delete TV, GH and XR. Also delete IR in modes 0 and 1, or RZ in modes 2 and 3.
2. Copy the original GH list to RH and the VW list to LV. Each list covers the later positions, one product per position.
3. In modes 0 and 1 copy IR to IK. In mode 0 copy XR to XK. In mode 1 copy XR to RR and LR.
4. In mode 2 copy XR to XK and KZ. In mode 3 copy XR to RR, KZ and LK.

All donors are read before any deletion. Products in a deleted group must belong to the previous explicit insertions. The retained products inherit the earlier checks, and the compiler tests each new or retained insertion against the entire resulting table. The cell tests repeat those comparisons. For width seven they also compare the factored expressions with the full expansions.

## Changing repeated positions at widths four through seven

Each row of this table defines three new options. The first two use the starting option in the middle column. The last uses the one on the right.

| Options | First two | Last |
|---|---|---|
| 264 to 266 | 130 | 132 |
| 267 to 269 | 121 | 123 |
| 270 to 272 | 151 | 153 |
| 273 to 275 | 126 | 128 |

The first row acts at every position of the leading shapes at widths four through seven. The other rows act after the first position at widths five through seven. The last row uses the mixed shape.

In all cases change GH to RH and TV to LV on the explicit products inserted by the starting option. In each of the first two options, also replace VW by two copies of its public list, one assigned VZ and the other assigned VK for the first option or VR for the second. Each donor list has exactly one product per affected position. No call or other product is removed. All the remaining original products are unchanged, so the only new comparisons involve the explicit insertions. Both the compiler and the cell tests check every insertion against the whole resulting table, including the other copy of any duplicated public list. The four signs are evaluated on these reassigned products.

## Exchanging private triples in a five-block prefix

Options 276 through 287 apply to a prefix of five public blocks. Its public tree starts with a b leaf. Append four b leaves one at a time on the right. At every join, including the prefix join, both pairs of calls are specified. Each pair can use its own valid slot, with the same rule for unturned calls as at smaller widths.

Expand this tree by the prefix recursion. Each term has an explicit product of five public factors or an initial symbolic factor followed by explicit factors. A term with a symbolic factor and j explicit factors has an initial width of 5 − j. Options 276 to 281 use the edits of options 77 to 82 in order, now on this expansion and with all four later positions included. Options 282 to 287 then use the group exchanges of options 250 to 255 in order. Their starting options 79 and 80 correspond to 278 and 279 here.

The verifier checks every removal by volume and compares every pair of products in the resulting table. If the private triples do not separate, a later public position must separate them or the initial factors must pass the earlier prefix test. This includes the parity check when an explicit product meets a q or s call. No separation is assumed solely from the lower-width checks. The occupied-cell tests repeat the comparisons. In order, the twelve tables contain 2,134, 2,120, 2,183, 2,169, 2,124, 2,113, 2,201, 2,202, 2,200, 2,174, 2,173 and 2,201 products.

## Further exchanges of groups of public products

Options 288 to 300 operate on the three-, four- and five-block prefixes. Each exchange changes the private triples assigned to existing groups of public products. The starting options below are for widths three and four. For width five add 32 to the starting option number.

| Option | Start | Exchanges |
|---|---|---|
| 288 | 250 | A |
| 289 | 250 | B |
| 290 | 250 | C |
| 291 | 250 | A and C |
| 292 | 250 | B and C |
| 293 | 251 | C |
| 294 | 251 | D |
| 295 | 252 | A |
| 296 | 252 | B |
| 297 | 252 | C |
| 298 | 252 | A and C |
| 299 | 252 | B and C |
| 300 | 253 | C |

For each listed exchange take all donor groups from the starting table before changing any assignments. A copy keeps every explicit factor and every symbolic call intact. If two groups have the same destination, include both lists.

| Exchange | Delete | Copies |
|---|---|---|
| A | TLK, TKH, TLV, TLH | THJ and VJL to TXH, TKK to TLK, THB to TKH and TLH, TKV to TLV |
| B | TKH, TLV, TLH | THJ and THB to TRH, VJZ and VIV to TLH, HIV to TLV, VJL to TXH |
| C | IHJ, IVK, IHB | GKV to IHB, GKH to IVR and IHJ |
| D | VTT, HGR, HTG | HGL to HRR and HLK, VTT to VTL |

The compiler checks all pairs of products in each resulting table. If the private triples cannot separate a pair, the prefix comparison must succeed on the public factors. The tests repeat the comparison using occupied cells, including pairs of products assigned to the same private triple. Caching a private comparison only reuses its value for the same two triples. Each public comparison is still required.

## Two-block exchanges using two versions of a prefix table

Options 301 to 309 use the two-block prefix. Start with the physical product list immediately before the group exchanges for options 243 to 249. Keep this list for later use. Form a second list by applying the specified starting option.

| Option | Starting option | Donor for THI |
|---|---|---|
| 301 | 244 | TGH |
| 302 | 244 | VIZ |
| 303 | 246 | VIZ |
| 304 | 245 | TGH |
| 305 | 245 | VIZ |
| 306 | 248 | TGH |
| 307 | 248 | VIZ |
| 308 | 249 | TGH |
| 309 | 249 | VIZ |

Copy all of the second list except the groups TKH, THT, TVG and THI. From the same second list copy TKH to TRH and the specified donor to THI. From the first list copy HKL to TVR and VLT to THJ. Every copy preserves its public factors. The eleven outer rows are unchanged.

The comparison tests apply to the entire resulting list. They check the internal separation of each explicit set and its separation from the exits. A pair with no separating private coordinate must pass one of the public comparisons, including the parity conditions for symbolic factors. The independent occupied-cell comparisons cover the outer rows as well. The nine options have 122, 122, 116, 125, 125, 126, 126, 126 and 126 products before the outer rows.

## Replacing five or six explicit one-block groups

The last two columns of the following table give the starting option and pattern for each group of consecutive option numbers. For every starting option in the row, apply the patterns in order before moving to the next starting option. For example, options 310, 311 and 312 apply patterns A, B and C to option 232.

| Options | Starting options | Patterns |
|---|---|---|
| 310 to 318 | 232, 233, 234 | A, B, C |
| 319 to 324 | 235, 236, 237 | A, C |
| 325 to 330 | 238, 239 | A, B, C |
| 331 to 334 | 240, 241 | A, C |
| 335 to 350 | 204, 205, 208, 209, 212, 213, 216, 217 | A, C |

Read every donor from the starting option, including donors which are themselves removed. Each copy appends the donor's public list at the indicated private triple. When the destination has a retained list or receives more than one copy, form the union after checking that the lists are disjoint.

| Pattern | Delete | Copies |
|---|---|---|
| A | IVB, THG, TVI, TVJ, TVT, VKZ | TVJ to IVB and VKZ, VXR to TVJ, VLZ to IVB and VRZ, THG to THK |
| B | HIR, HIZ, VKZ, VLZ, VXR | VXR to VRW, TVJ and VLZ to VLK, TVJ and THG to HIK, VLZ to VZZ, THG to HYZ |
| C | IVB, THG, TKZ, TVI, TVT, VKZ | TVJ to IVB and VRZ, VLZ to IVB, TVJ and VRZ, TXR to TRZ, THG to THR |

The symbolic rows remain unchanged. In particular, the new lists must still satisfy every condition involving symbolic calls. For each of the 41 options the compiler checks separation inside the lists, against the two exits, between all nonseparated private triples and against the symbolic rows. The tests repeat these comparisons with occupied cells. Both arithmetic checks use the actual selected lists at every round.

## Coral

Options 351 through 428 allow explicit public lists, free rows and symbolic calls to move in the same exchange. The entry at index $i-351$ of `CORAL` in `prefix.py` gives the starting option and the pattern for option $i$. Read all donors from that starting option before deleting any triple. A copy from a symbolic row keeps its call or free label. A copy from an explicit row contributes the entire list to the destination, checking disjointness before taking a union with any earlier contributions.

| Pattern | Delete | Copies from donor to destination |
|---|---|---|
| 0 | IIH, ILV, IRV, IVJ | TXH → IVJ, VIH → IVJ, TVV → IJH, TXR → IKV |
| 1 | GIH, GHK, GLH, GKH, GKV | GKH → GRH, IXV → GLH, GKV → GHR, GKV → GRV, TXR → GJH |
| 2 | GIH, GLV, IIH, ILV, TBY, TXV | VVV → TXV, TJZ → TBY, VIH → TXV, TIZ → TBY, TXR → GJH, TJZ → IJH, TLZ → ILV, TIZ → IIH |
| 3 | HBY, HIR, HIZ, IVB, VLZ, VXR | VXR → VXK, VKZ → IVB, VKZ → HBY, THK → HIK, VRZ → IVB, HIZ → HBY, VRZ → VZZ, HIZ → HYZ |
| 4 | HBY, IRV, IXV, VRW | VVV → VKW, TVJ → HBY, GLH → IRV, IXV → ILV, THG → HBY |
| 5 | GIH, GLV, TIR, TXR, TXV | VVV → TXV, TXR → TXK, VIH → TXV, TVV → TIK, TXR → GJH |
| 6 | TBY, TIZ, TKZ, TLZ, TXV | VVV → TXV, TJZ → TBY, TXR → TRZ, VIH → TKV, VIH → TLV, TIZ → TBY, TLZ → TZZ, TIZ → TYZ |
| 7 | HBY, HIK, HYZ, IVB, VVV, VZZ | TVJ → IVB, TVJ → HBY, HIK → HIR, TVJ → HVV, VZZ → IVB, THG → HBY, VZZ → VLZ, THG → HIZ, VZZ → VVV |

The compiler checks the resulting rows from scratch. Each explicit list must be independent and avoid the exits. Explicit lists on private triples without separation must have no adjacent or identical public words across them. When an explicit row meets a symbolic row without private separation, the label must be q or s and the public list must be contained in the even reference. Two symbolic rows without private separation must form an allowed complementary pair. These conditions also apply to copies of one donor at multiple destinations. Thus each exchange preserves the separation argument for the selected calls. The tests reconstruct the expected lists and call labels for every option, and check the public comparisons again using occupied cells. The numerical checks use the actual choices of the schedule.

## Reef

For each exchange, group the public products of the starting option by private triple. Save the groups before making changes. Delete every product with a listed triple, then copy every product of each donor to its indicated destination. A product retains its factors and the labels of any calls. Distinct products with the same target remain separate and undergo the same pairwise separation checks as any other two products.

| Options | Starting options in order | Delete | Copies from donor to destination |
|---|---|---|---|
| 429, 431, 433 | 301, 302, 303 | VIK, VIL, VLT, HLG | HKK → VIR, TVR → HLR, VLT → VJL |
| 430, 432, 434 | 301, 302, 303 | HKK, VLT, HLG, HKL | HKK → HRR, TVR → HLR, VLT → VTL, TVR → HGL |
| 435 | 289 | IHJ, IVK, IHB, VJL, VIR | HLK → IHB, VIV and TLV each to IVR and IHJ, TXH to VIK, VLL and VIL |
| 436, 437 | 293, 294 | TLK, TKK, ILH, IKH, TTV, TGH | IKH → IXH, TKK → TRR, TLK → TLR, HKR → TRH, TTV → TLV |
| 438 | 296 | IIV, IHJ, IVK, IHB | HLK → IHB, VIV and TLV each to IVK and IHJ, TKK → IIV, TXH → IHB |

The first two rows apply to two blocks. Their eleven outer calls stay fixed. The other three rows apply to three, four or five blocks, with the starting option taken at the same width. Each construction uses the original checks for its width on the entire resulting table, including the outer calls and all copies. In particular, every pair without private separation must be separated by its public factors, the permitted call pairs or the even reference condition. The tests repeat the pairwise checks with occupied cells at every permitted width. This gives the separation needed to evaluate each selected table by the same sum of product weights.

## Lagoon

At width three, four or five, start with option 438 at that width. In each step take the donors from the table immediately before the step. Copy every product in each donor group, retaining its public factors and calls. All listed deletions apply to the original groups of that step. Each copy receives its listed private triple.

| Option | Delete | Copies |
|---|---|---|
| 439 | IHB, IVK, IHJ, IIV | GKV → IHB, GKH → IVK, GKH → IHJ, TLK → IIV |
| 440 | GLV, ILH, TLH, TLV | VJZ → JLH, VIV → `*LH`, TLV → `*LV`, HKZ → RLV, TTV and TXH each to ILH and GLV |
| 441 | TLK, TKK, TKV, TRH, TLH, TLV | TRH → TXH, IIV → TRR, IIV → TLK, TKV → TRV, TKV → TLV |
| 442 | Apply 439, then apply the step of 440 | Use the result of 439 as the donor table for the second step |

An asterisk leaves that private coordinate unrestricted. It supplies no separation in that coordinate. For each resulting product the verifier tests internal separation and exclusion of exits. For every pair of products with no separating private coordinate, it checks that some public factor separates them, that they use a complementary pair of calls, or that the even reference condition holds at the relevant width. The occupied-cell tests repeat these comparisons for all twelve combinations of width and option. Consequently the products can be counted by the same weight recurrence. Both arithmetic checks use each actual choice in the saved schedule.

## Shoal

These options apply one more exchange to a previously checked table. Read all donor groups before any deletion. When a donor has a symbolic label or an unrestricted group, retain that label. Explicit copies use the entire donor list or the entire group of products, and the compiler checks every pair in the result.

| Options | Starting options in order | Delete | Copies |
|---|---|---|---|
| 443 | 364 | IRV, IXV, VLK, VRW | VVV → VXK, GRH → IKV, TVJ → VKZ, IXV → ILV, GRV → IKV, VZZ → VRZ |
| 444 through 452 | 382, 383, 387, 388, 391, 398, 399, 421, 426 | IBB, ILV, IRV, TBY, TIZ, TKZ, TLZ | TJZ and TIZ each to IBB and TBY, TXR → TRZ, TLZ → TZZ, TIZ → TYZ, TJZ → IKV, TLZ → IXV |
| 453 and 454 | 430 and 432 | VIK, VIL, HRR, HLR, VTL, HGL, ILH, IKH | IKH → IXH, HRR → HKK, HKZ → VIK, HGL → HLK, VTL → VJL, HGL → HKL, THI and HGL each to VIR |

At width one, option 443 places two symbolic calls at IKV. The labels form a complementary pair. For each explicit list, the tests check independence, separation from the exits, compatibility with the symbolic calls and separation from every other list whose private triple fails to separate.

At width two, options 453 and 454 apply the exchange to the full list of products and outer rows. In particular ILH and IKH are removed and the unrestricted row at IKH is copied to IXH. The result has 125 products and ten outer rows. For any pair lacking private separation the same public comparison as in the two-block construction applies, including the even reference condition where required. The tests repeat those comparisons with occupied cells and check the number of products and outer rows. This lets the weight calculation use exactly the resulting leaves and calls at each round.

## Cove

Options 455 through 498 operate on explicit public products in the tables for three through seven public blocks. The entry at index $i-455$ of `COVE` in `balanced.py` specifies the table shape, starting option and edits for option $i$. No symbolic group changes.

To identify the editable products, take the starting table's list of explicitly added terms. Number the distinct public products from zero in order of first appearance. Each edit specifies a product number and its complete old and new lists of two-letter private words. Verify the old list, remove the old terms with their full multiplicities, then insert the new terms on that product. Other products retain their original labels. The caller supplies the same orientation and uses the same rule for a shared suffix as the starting table.

Every unchanged pair inherits separation. For each new term the compiler checks independence inside every public factor and exclusion of exits. It compares that term with every other term. Either the private words separate, an explicit factor separates the products, or a call has the required even reference on the matching span. This includes comparisons between two edited products. Thus no assignment depends on the numerical prices used to find it. The tests check the unchanged terms as a multiset, repeat the comparisons with occupied cells, and compare the expanded terms before and after factoring by common suffixes. The weight calculation then uses the actual terms selected by the schedule.

## Bay

Options 499 through 504 start from option 130 or 132 on the unswitched four-block chain. Let $W$ be the intersection of the public leaves at indices 3 and 5. It consists of the 204 positive words $S$ and the 114 neutral words $T$.

Choose an axis $i$ and one of the three sets in the table below. The other three coordinates range over $W$ and at least one must belong to $T$. Partition these products by the first neutral coordinate $j$ among those three. Before $j$ require membership in $S$, at $j$ in $T$, and after $j$ in $W$, always omitting $i$. This gives disjoint products. The three sets on the distinguished axis are disjoint from one another and from $W$. Thus the edits for different axes are disjoint too.

| Set at $i$ | Remove | Insert |
|---|---|---|
| 15910, 12277 | VK | VR |
| 13158, 14733 | KK KZ LK | VV XW |
| 12864, 2385 | IK JZ VV | IW or the pair IK IZ |

In each group of three options, use IW throughout, the pair throughout, or the pair only when $i$ is the final axis. The first group uses option 130, the second option 132.

For a removed label, split its old explicit products along the indicated sets, retaining every piece outside the region. The compiler checks the removed volume for each label. Retained terms inherit separation under restriction. The symbolic calls stay unchanged. The compiler checks all inserted rows against the entire final table, including other insertions, using the same explicit separation and parity checks as for the starting table. The occupied-cell tests repeat the comparisons, check the net volume change for each private label using $2(318^3-204^3)$ per axis, and compare expanded terms with their factored representations.

Options 505 and 506 use the same two starting tables with a different edit. Set $Y$ to the six words 839, 5848, 6093, 6450, 12844, 13529. Fix the first coordinate in $Y$ and choose any one of the other three axes. Let the remaining two axes range over $W$. On the chosen axis remove HB, KH and LH from the pair 15953, 14328. Insert HB and XH on the pair 15910, 12277. This change moves the public words even in the term labelled HB. The new terms undergo the full separation checks. Their net volume changes per label follow from $3\cdot6\cdot2\cdot318^2$ words for each assignment.

Options 507 through 512 combine this second edit with options 499 through 504 in order. The separation checks are applied to the combined table.

## Cape

Options 513 through 576 change private triples at specific public words in a one-block prefix. For each option the corresponding entry of `CAPE` in `prefix.py` specifies the starting option, edits and resulting counts. Each edit gives a public word followed by its entire old and new lists of private triples. Verify the old list, delete those incidences and add the new ones. No call or unrestricted row is changed.

All resulting groups must be independent, avoid the exits, and separate from every other group unless the private triples separate. For a call whose private triple does not separate, the even reference condition must hold. In particular, the compiler repeats the checks for the combined changes even if an edit was found by examining only two adjacent words. The occupied-cell tests also reconstruct the entire incidence set from the starting option and compare the lists of calls. The search scores have no role in the certificate. The weight calculation uses the newly assigned public words with their actual sign profiles.

## Dune

Options 577 through 640 reassign private triples at public words along paths or larger trees. The search considered two sets of seven public words, one containing 13158, 13108, 12864, 15910, 15953, 16204, 13761 and the other containing 14733, 15083, 2385, 12277, 14328, 10219, 10556. Some changes occur together with earlier Cape edits.

The table `DUNE` extends `CAPE`. It specifies all changes relative to a starting option below 513. The same construction and separation checks as for Cape apply to the complete set of edits in each entry, including comparisons across different paths and with every untouched group. The occupied-cell test reconstructs each list from the indicated original table, including the call list. No optimality assumption about the search on trees enters the verification.

## Estuary

Options 641 through 648 change the private label triples at the 30 isolated public words in the one-block prefix. The list `ISLAND_POINTS` in `prefix.py` is compared with the independently computed isolated set. Each entry in `ISLAND_OPTIONS` gives a starting table, a common list to remove at each of those words, a common list to insert and the expected row and call counts.

The compiler expands these specifications into individual edits. For a starting option from Cape or Dune it first includes that option's original edits and checks that they avoid all 30 isolated points. It checks the entire old list before any replacement at a point. The resulting private triples at each word must be pairwise separated. Each explicit group, every pair of explicit groups and each comparison with a symbolic call then undergo the same checks as in Cape. The occupied-cell tests independently reconstruct the incidence set and compare calls and group counts. The weight calculation uses actual labels and sign profiles throughout.

## Fjord

Options 649 through 653 retain the explicit public words and their private labels from options 516, 524, 532, 518 and 527, respectively. Each option replaces its entire list of symbolic terms. The new first part of the call carries GHB and GGH. Its second part carries GHR, GVJ and GGV. The two parts must use the same slot and orientation. The three unrestricted terms carry ILV, IRV and GTH.

The compiler checks each starting list and compares the revised terms against every explicit group and every other symbolic term. For an explicit group without private separation from the second part of the call, the frozen even reference condition is required. Each unrestricted term requires private separation from every other term. The occupied-cell test checks all these conditions, compares the old and new lists against the specification in `FJORD` and compares every explicit incidence with the starting table.

## Two-block changes on 204 partner words

Start with option 245. Let U = {15910, 12277} and V = {15953, 14328}. Let S consist of the 204 public words of sign +1 in the intersection of leaves 3 and 5, with the leaves numbered from zero. On each point of V × S remove HGX, HTG and VVV.

* Option 654 inserts HGT, HLG, HRG and HVV on V × S.
* Option 655 inserts HLG, HRL, HRR and HVV on V × S. It also replaces VTT by VLT on U × S.

Each indicated product has 408 points. Splitting an old rectangle along the changed subset leaves the complementary cells intact. No symbolic call or outer term changes. The test reconstructs all incidences indexed by private label and first public word and checks the two differences from 245 in both directions. It then checks every pair among the 129 rows and the 11 outer terms using the same private separation and public closed-neighborhood criteria as for 245. Thus the proof for products on disjoint coordinate sets applies to these two options.

## The 114 remaining partner words

Let T be the complement of S inside the same 318-word intersection. In order, options 656 through 664 start with options 245, 249, 303, 654, 655, 244, 301, 429 and 430. On U × T add THJ and TLH. On V × T remove THJ, TLV and VVV, and add HVV. Each of those products has 228 points. Options 659 and 660 include changes on both S and T. The incidence comparison with each parent checks that the intended edits are exact. The separation test uses the entire final table in every case.

## Private pairs on three through seven public blocks

Options 665 through 685 use the entries of `HARBOR` in order. Each entry specifies the public width, starting table, switch and shape, followed by a list of changes. Starting with the explicit products returned by `edited`, number their distinct public regions in order of first appearance, from zero. Each change replaces all the private pairs on one such region. The compiler verifies the original list before replacing it. Every other term, including each symbolic call, retains its multiplicity.

For an explicit product and another term, separation follows from the private pair or a public factor. In a comparison against the second part of a call, the explicit factors across its span can certify separation by lying in the frozen even reference. The tests check every new product against the full list, check unchanged multiplicities and compare both orientations of the packed and expanded constructions. This argument uses the same call rules as the parent table, including when the parent uses a switch.

## The first partner outside the positive set

Options 686 through 704 use the parent, shape, switch and mode listed in `INLET`. Let W be the intersection of leaves 3 and 5. Split W into S, the 204 words of positive sign, and T, the other 114 words. Use V = {15953, 14328}, U = {15910, 12277}, A = {13158, 14733} and B = {12864, 2385}.

For a chain, include an axis i if its letter is b and i is positive, or its letter is a and i is zero. For the other shapes, include all axes for parents 130 and 132 and all positive axes for the remaining parents. The first axis is numbered zero.

At an included axis take the indicated two-word set and let each other coordinate range over W, requiring at least one of the other coordinates to lie in T. Partition this region by the first such coordinate. This yields disjoint products with total volume 2(318ⁿ⁻¹ − 204ⁿ⁻¹) per axis and per two-word set. Distinct axes give disjoint regions because the four two-word sets are disjoint from W.

* In all modes move VV from B to A.
* In modes 1 and 3 add LZ at A and replace JZ with IZ at B.
* In modes 2 and 3 remove LV at U and insert LH at V.

The compiler checks deletion volumes and every comparison involving an added product. The test checks the net volume for every label, all symbolic terms with multiplicities, public cell disjointness, and the packed and expanded forms for both orientations. The unchanged comparisons are inherited from the parent.

## Substituting public words in products of three to five blocks

Options 705 through 712 start from the following rows in the earlier construction. A replacement changes one factor of one product at a time.

| Option | Width | Parent | Products | Replacements |
|---|---:|---:|---:|---:|
| 705 | 3 | 79 | 316 | 69 |
| 706 | 3 | 250 | 323 | 69 |
| 707 | 3 | 253 | 314 | 69 |
| 708 | 4 | 250 | 815 | 261 |
| 709 | 4 | 253 | 798 | 261 |
| 710 | 5 | 282 | 2201 | 885 |
| 711 | 5 | 284 | 2200 | 885 |
| 712 | 5 | 438 | 2808 | 2751 |

In order, try replacing 16388 by 16046, 8601 by 6494 and 1321 by 15685. For each pair visit public coordinates from right to left and rows in their original order. Consider only explicit sets containing the source and missing the target. Check the new set for internal separation and separation from the exits. For every other row whose private labels do not already separate, check public separation with the proposed product. Keep a change only if every check succeeds.

Each replacement preserves the cardinality of the factor. The private labels and symbolic factors remain fixed. The weight computation uses the actual new public words, since their signs can change. The verifier checks the final table in full. The structural test also compares the products to the parent and checks the replacement count.

## Two-block and balanced substitutions

The substitutions are the same three pairs used in options 705 through 712. Options 713 through 727 correspond in order to the parents listed in `rectangles.KEEL_PAIRS`. In the unique THJ product beginning with the one-block call q, the second factor loses 16388, 8601 and 1321 and gains 16046, 6494 and 15685. It still has 19 elements. The full two-block separation check applies after the replacement, including checks against symbolic rows and calls of width two.

Options 728 through 759 use the parent, width and tree shape listed in `balanced.KEEL`. They operate only on products whose public factors are all explicit sets. The algorithm visits the three substitutions in order. For each, it visits positions from right to left and rows in the order generated by the parent. It tests a replacement only when the factor contains the source and lacks the target.

The search for each substitution starts with the other rows that still need public separation. It excludes rows separated in an explicit coordinate or by an even public prefix opposite a q or s call over the same interval. A replacement is accepted only if the new set is internally separated and avoids the exits, and no conflicting row remains. Bit masks speed up this selection.

For verification, start from the checked parent. Rows that do not change inherit all comparisons with each other. The compiler checks every changed product directly against all other products in the final list with the ordinary balanced comparison. This step does not depend on the bit masks. The test checks the actual replacements, preservation of cardinalities and private labels, unchanged symbolic terms, disjointness through public cells, and the packed and expanded forms in both orientations. The recurrences use the new signs of the public words.

## Substitutions beside recursive calls

Options 760 through 768 start from nine three-block tables. Options 769 through 800 start from the thirty-two balanced options 728 through 759 in order. The list in `balanced.LIGHTHOUSE` fixes the width, parent and tree shape for each option.

These options can replace explicit public words in a product containing one or more symbolic calls. The order and replacement pairs agree with the preceding construction. No call, private label, factor cardinality or call interval changes. A factor of width one occupies a single public coordinate. A call of width m occupies the interval of m coordinates beginning just after the preceding factors. The tree checks fix a unique call slot for each such interval. A switched leading r or s call can depend on the suffix, so rows with that leading call are left unchanged.

For every changed row and every other row, one of the following checks must succeed.

* A pair of private labels already separates.
* Two explicit public factors at the same coordinate have disjoint cells.
* A pair of calls p and q, or r and s, occupies exactly the same interval. They come from opposite sides of the same checked call. Neither can be a leading switched call in this comparison, because the changed row cannot have one at that interval.
* A q or s call is opposite explicit factors on its entire interval, and those factors give even parity. This uses the same parity comparison as the explicit products in the parent. The comparison applies to either orientation. A switched call on the unchanged side still satisfies this comparison in both branches.

Internal disjointness and avoidance of exits are checked on every new explicit factor. The bit masks used during selection have no role in the direct pairwise checks. The separate test expands call intervals, checks the new words via their cells, and compares packed and expanded plans in both orientations. All pairs of unchanged rows retain their original comparisons.

## Wider projections and public relay products

Options 801 through 803 expand relay projections at widths five, six and seven. The first public factor comes from the relay's checked list for the first coordinate. Its suffix uses the original second projection, including the two transferred comparisons. The test restores the parent both with and without a final isolated call. A replacement leaves the first factor, private label, all calls and any switched suffix selection unchanged.

Options 804 through 811 use balanced products at width eight. Options 812 through 815 use three shapes at width nine and one at width ten. The parent at width eight already has the changes specified by its balanced option. The two larger widths start from the corresponding generated projection. The test checks the original tree and the two packed orientations.

The search proceeds from the last coordinate to the first. In a single position it tries replacing the set {16388, 8601, 1321} by {16046, 6494, 15685}. The old words must all be present and the new words absent. A candidate must pass the internal and exit tests. Rows whose switched call would depend on the changed suffix are excluded. Every accepted replacement preserves the factor size.

The compiler rebuilds a comparison index from the final list independently of the selection process. In this index a bit denotes a row. For each changed row, include its own bit and every row with a separating private label. At each position, include rows that separate by explicit public factors, matching opposite calls or the established even-parity comparison over a call interval. Each changed row must account for the full list. All unchanged pairs inherit separation from the parent.

The calculation of parity uses two sets of rows, initially all rows for even and none for odd. In each position, membership in the even public list preserves parity and membership in the odd list reverses it. A symbolic factor gives neither membership. This checks every interval against explicit factors only. The tests repeat the coverage check using disjoint public cells, verify unchanged switched calls, and compare the expanded and packed plans.

## Choosing between conflicting public replacements

The target words in the first group meet the target words in the second group in three pairs. Within a two-block THJ product, both choices in such a pair cannot be used together.

| First change beside q | Competing change beside s |
|---|---|
| 16388 → 16046 | 13016 → 13358 |
| 8601 → 6494 | 3660 → 6110 |
| 1321 → 15685 | 11283 → 13677 |

Options 816 through 860 give three more choices for each of the fifteen two-block parents. They choose the right column throughout, the left column in the first row and the right in the other two rows, or the reverse. The ordinary two-block checks run after all changes, including the comparison of the two THJ products.

Options 861 through 868 start from options 705 through 712. They additionally try 14328 → 12277 and 15953 → 15910 one at a time. The full table check verifies the final products.

Options 869 through 991 apply the three choices from the table to products of three to seven blocks. Each starts with the appropriate original balanced parent. Options 992 through 1032 start from the corresponding table in options 760 through 800 and try the additional two changes as a group.

For each coordinate, a grouped change requires all sources to be present and all targets absent. The compiler excludes leading switched calls from modification. It checks all resulting products against the final table using the same coverage calculation as the wider projections. The tests check this again through public cells, verify the factor sizes and substitutions, and compare both orientations to their expanded forms. A recipe that makes no changes simply uses the checked parent.

## Successive choices of public factors

Options 1033 through 1073 have the same parents in the same order as options 760 through 800. Begin with the unmodified balanced table. First try the three replacements in the right column above as a group. In the following cases also try the left column as a group on the resulting table.

| Number of blocks | Parent codes with the extra step |
|---|---|
| 3 | 137, 140, 141 |
| 4 | 140, 141 |
| 6 | 121, 130 |

Finally try the pair of changes from options 861 through 868 as a group. Each step considers coordinates from right to left. It keeps the switched calls fixed. Every changed factor preserves its size and has disjoint public cells away from the exits. The coverage check compares each changed product to every other product in the resulting table, including those changed in the same step. Products unchanged in that step retain separation by induction from the preceding table. The tests repeat each step's coverage calculation with explicit public cells and compare the two final orientations to their expanded forms.
