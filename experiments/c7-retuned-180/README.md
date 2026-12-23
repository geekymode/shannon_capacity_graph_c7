# A 51-round certificate for the Shannon capacity of the seven-cycle

The new certificate gives the strict lower bound

**Θ(C₇) > 325885758539609 / 100000000000000 = 3.25885758539609.**

The improvement over the [two-tree result at commit 810a446](https://github.com/geekymode/shannon_capacity_graph_c7/tree/810a446ba28295fc199670fbba3cbd314dad6dcd/experiments/c7-two-tree) is 0.00000009263081. The comparison is against that snapshot. No priority claim or independent peer review is implied. This work uses Jason Champagne’s [iterated construction and two verifiers](https://github.com/champagnej/c7-matching-9a/tree/c59c1cd47f37592ab201237984a53ed03434d751/iterated) and the Geekymode two-tree certificate and Lean proof by Rethna Pulikkoonattu and Pavan Shivaram. The additional search, verification and documentation were performed with OpenAI Codex.

## What changed

Compared with the two-tree result, this construction uses 180 rows in place of 174 and refits the private trees and schedule. The previous 180-row witness gave 3.25885758493318. The new lower endpoint adds 0.00000000046291. Only the schedule field `later` changes. Across rounds 7 through 51, 47 private tree positions change. The schedule has 19 blocks and uses 160 distinct tree nodes. The public nodes, row labels, seeds, initial round and terminal forest stay fixed.

Run `bash search/run.sh` to repeat the search starting from [the previous witness](search/base.json). The optimizer estimates the effect of each intermediate list on the terminal weight, works backwards through the rounds, and picks trees for each column from a shared collection of alternatives. It updates the trial rate after each pass. Floating-point rankings guide this search and may vary across platforms. Verification uses the saved witness directly.

## Replay

Use Python 3.10 or newer with assertions enabled. Run from the directory containing this file. The three pinned upstream files are included under `iterated/`. Run `bash verify.sh` for the offline checks, including checksums and the recorded Lean transcripts. To run the mathematical checks individually, use the commands below.

```sh
python3 -I replay.py
python3 verify_data.py
python3 geometry.py
python3 check_groups.py
python3 negative.py
```

The negative control duplicates a replacement row in a temporary file and requires both verifiers to reject it.

[strongest.json](strongest.json) contains the entire witness, so verification does not require the optimizer. [replay.py](replay.py) checks both verifier hashes, runs both scripts unchanged, then uses signed fixed-point arithmetic to bound the weight from both sides. The directed decimal check and the integer lower estimate both pass. At the stated rate the weight exceeds one by more than 1.48578 × 10⁻¹². At 3.25885758539610 even the upper estimate is below one by more than 5.12351 × 10⁻¹³. These are bounds on the same strictly decreasing weight function. The second endpoint bounds the construction’s root only. See [replay.log](replay.log).

Pairwise separated partial words of fixed lengths d contribute t⁻ᵈ each. If the sum W exceeds one, recursive filling of free positions yields ordinary length j codes of size M with M tⁿ ≥ tʲ W^⌊j/n⌋, where n is the ambient partial length. Choose j = kn with Wᵏ > tⁿ to obtain M > tʲ. The proof is in [Conversion.lean](final/Seven/Conversion.lean). This is how a weight surplus becomes a strict capacity lower bound.

[verify_data.py](verify_data.py) decodes all 4,631 Lean input records and compares every JSON field. [geometry.py](geometry.py) independently checks the public products and tests row and terminal pairs against the stated private separation relation. The proof of that relation uses the private tree rules.

## Limit of the current method

A separate computer-assisted check gives a **3.2798 ceiling for this restricted family**. This places no upper bound on Θ(C₇) itself. The inputs are the fixed seed, public nodes and intermediate rows with either choice for the two VV assignments at widths 5 and 6 (1103 or 1385 and 1882 or 2209, respectively). The new rows at widths 1, 2 and 3 stay fixed. Allow all legal private trees, renewal choices, arbitrarily many finite rounds and terminal lists whose pairwise separation follows from the current `full` relation. Each private column uses one tree shared by its rows.

The argument sharpens the earlier 3.299 template estimate by retaining more information about widths when summing a column. [check_groups.py](check_groups.py) checks the [integer certificate](grouped.json) with exact rational arithmetic separately from Lean.

1. At t = 3.2798 put z = t⁻⁵. At width k the two parity weights are (367ᵏ ± 277ᵏ)zᵏ/2. Use classes min(k,36), with both tail weights at most (367z)³⁶. The class of a sum is determined by its two classes. The initial leaf bounds cover both orientations.
2. Check every pair of width classes and all private join rules at upper bounds. The ordinary left labels A and D have a fixed total upper bound. The rule outputs are affine in this split, so testing the two extremes suffices. Nonnegative coefficients make these bounds valid through arbitrary tree depth.
3. For each column separately take maxima within the five width ranges 1, 2–3, 4–7, 8–15, 16 and above. Keep that choice of range common to all rows in the column. Enumerate all range combinations per table and sum the resulting bounds for both parity lists. Taking the larger public contribution at each changed row covers the old and new assignments. The results lie inside the same call bounds, closing induction over rounds.
4. For each of the 36 width classes the certificate assigns probability masses to sets of labels containing no separated pair. Each label receives total coverage at least its weight bound. The largest total mass is 0.998699878165. Put any leftover mass on the empty set and include the wildcard everywhere. Draw a set independently per terminal column. Each terminal word is covered with probability at least its product weight, and no two separated words are covered together. Thus total weight cannot exceed one at this t.

This ceiling applies only to that specific separation and weight scheme. Adding new labels, using finer separation tests or changing the public geometry can invalidate the argument.

## Formal verification

Lean 4.36.0 with Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 checked the closed theorem in [Soundness52.lean](final/Soundness52.lean#L4402).

```lean
Iter52.unconditional_c7_capacity_gt :
  (325885758539609 : ℝ) / 100000000000000 <
    Shannon.capacity (SimpleGraph.cycleGraph 7)
```

The name Iter52 is inherited. The [build log](final.log) gives 51 rounds and terminal integer 1000000000001485782052353431863672614940421779068338755144521 at scale 10⁶⁰. Different grouping of floor operations changes trailing digits compared with the Python integer verifier. Each lower estimate exceeds one.

[Words.lean](final/Words.lean) states the consequence directly for a finite set of words with a differing nonadjacent coordinate for every distinct pair. Both theorems use the same three standard axioms plus 13 native decisions. Neither depends on sorryAx. The finite decisions trust Lean's native compiler and runtime, including during [kernel replay](checker.log). The auxiliary template ceiling was checked in Python only.

Run `python3 check_evidence.py` to compare the saved axiom and module reports. To rebuild with Lean 4.36.0, run `(cd final && lake exe cache get)` followed by `bash rebuild.sh`. To reuse a prebuilt Lake packages directory matching [the manifest](final/lake-manifest.json), set `PACKAGES` to its absolute path before running `bash rebuild.sh`. This recompiles local modules and runs leanchecker on all 14. Reusing the pinned Mathlib cache is the only build shortcut used here.
