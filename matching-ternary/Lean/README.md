# Finite C7 certificate in Lean 4.36.0

In the standalone archive run the following from the Lean directory.

    lean Certificate.lean

The generated source is self-contained and imports only Std. To regenerate from the matching-ternary directory, run the following inside Lean.

    python3 generate.py ..
    lean Certificate.lean

The Git patch omits the large generated file and tables. From matching-ternary, run sh replay.sh first. It regenerates the integer tables using the upstream expansion and then invokes Lean. Python 3.11+, Lean via elan and the original replay prerequisites are needed.

## Theorems

* legalCount proves the closed formula for the recursive fibre counts by induction.
* exact and noDuplicates prove permutation with the legal-cell enumeration and absence of duplicate indices for each supplied packing. The inputs are frontier shapes and row words. The Python exporter maps parent trees to their frontiers.
* strictMargins uses a kernel computation to prove all 1,045 exported floors exceed 10^23.
* balanceAndRatios uses compiled Lean to check the supplied integer signature table. It validates type indices and unique signatures, recomputes positive coefficients, total mass, 72 offered totals and 72 requested totals, and every integer gain floor. Type indices 0 through 71 encode ascending pool numbers with role 0 before role 1.
* improved compares the fixed numerator with the earlier threshold on the same denominator of 10^30.

The exact cover and balance computations use native_decide, which trusts the Lean compiler and runtime. The file prints the relevant axiom dependencies. The threshold comparison and the margin check do not establish that the signature table was generated correctly at that threshold. The upstream Python and C programs supply the physical geometry, schedule expansion and endpoint checks. The global matching implication remains conditional. There is no Lean theorem of the claimed Shannon capacity lower bound here.

## Abstract matching theorem

RoleMatching.lean is independent of the numerical replay. In a project with Mathlib v4.36.0, run lake env lean RoleMatching.lean. It proves a type-preserving bijection exists given equal fibre cardinalities and counts all such bijections. Additional constraints such as shared decisions are not encoded by the type alone.
