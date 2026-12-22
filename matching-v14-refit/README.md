# A numerical refit of Champagne v14 trial 60

**Provisional claim.** Under the assumptions of [Jason Champagne’s nested matching construction](https://github.com/champagnej/c7-matching-9a/tree/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/v14), the new schedule gives $\Theta(C_7)>3.258852540557$. Independent review remains pending.

| Trial | Threshold | Increase over trial 60 |
|---|---:|---:|
| [Champagne v14 trial 60](https://github.com/teorth/optimizationproblems/pull/1380) | 3.25885254044938 | — |
| Same schedule, higher trial numerator | 3.258852540449389 | 0.000000000000009 |
| Joint refit | 3.258852540557 | 0.00000000010762 |

This work is separate from [the earlier v8 rate submission](https://github.com/teorth/optimizationproblems/pull/1378). Champagne supplied the v14 construction, product geometry, schedule framework and verification programs. His work builds on the matching method of Nazeeh Abdul-Hadi and earlier refinements including those of Felix Kamieth, Rethna Pulikkoonattu and Pavan Shivaram. OpenAI Codex assisted with optimization, verification and documentation.

The numerical refit is joint work by **Rethna Pulikkoonattu and Pavan Shivaram**.

## What changed

The new numerator is 3258852540557000000000000000000 over 10³⁰. The schedule changes all 72 prices and 72 multipliers, the probabilities in 41 of the 107 policies, all 59 variant masses and the 46 mode masses across 24 switching classes. All actions and their order, variant words, coupling data, separator edits, product trees, and shared lists are unchanged. Only numeric arrays are distributed in [weights.json](weights.json). The replay loads these into a pinned copy of trial 60.

We treated the residual ordinary mass and the masses of variants of the same action as distinct optimization variables. Within each policy these form a simplex. The switching masses for each class and first pool share an upper bound given by the first-pool mass. We eliminated one coordinate per ordinary simplex, projected trial weights back into their budgets, and varied the scaling between restarts of L-BFGS-B.

For each proposed mixture we solved the balance equations in log coordinates. Write $b_t$ and $d_t$ for weighted supply and demand for type $t=(k,r)$. The conditions were $d_t=b_t$ and $x_t u_t(b_{k,0}+b_{k,1})=b_t$. The optimization used floating point only to select candidates. After refitting at the proposed rate, the probabilities were rounded to units of 10⁻⁴², restoring exact policy totals, and the 144 parameters to units of 10⁻³⁰. The exact balance correction was recomputed at that rate. No optimality claim is made.

## Reproduce

Run the following from this directory with assertions enabled. Use Python 3.11+, NumPy, SciPy, Git, curl, tar, shasum, a C11 compiler and network access. The script selects gmpy2 when available and otherwise uses the slower exact Python solver.

```sh
sh replay.sh
```

The script fetches the pinned v14 source and Abdul-Hadi’s upstream arithmetic archive, adds the search module from the same upstream revision, and applies Champagne’s unmodified pools.patch. It checks the geometry, regenerates the totals and runs the two additional audits. The generated schedule has SHA-256 `823ca5848ab3e0b3fa94ea810d32092df9bd517a47e3b1ce9def3c08bbb90b26`.

## Questions for mathematical review

- **Omitted factors.** The full action fixes the ranks before selecting a word. In this schedule, 102 variant words omit a parent. None of them uses a repeated parent pool. The only variant with two parents from the same pool is policy 83, action 27, using zero-based indices. Its template is (6, 14, 14), and none of its words has a star. Thus skipping one occurrence cannot renumber another occurrence of the same pool in this instance.
- **Shared-list weights.** The shared lists use (29, 20, 2, 21) and (24, 27, 3, 21). Policy 39 also uses the first list directly. The replay checks the identity of those inputs. The source propagation and audit traversal must count the appropriate distinguished role at each use. No shared-list rule changed.
- **Timing.** The refit splits the marginal mass before drawing the common instruction. It keeps variant choices independent of the subsequent product word. The mask is determined by that word and carries no second probability factor. The checks validate the input budgets. The proof still relies on equal reservations in the inductive comparison and the timing arguments in [OMISSION.md](https://github.com/champagnej/c7-matching-9a/blob/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/OMISSION.md) and [POST_ROLE.md](https://github.com/champagnej/c7-matching-9a/blob/4d24d54fd516d5933cc6542ef3dc0b7bf4b2451c/POST_ROLE.md).

Computational agreement does not settle these assumptions. No end-to-end Lean proof is claimed.

## Verification results

The geometry test checked 55,951 pairs, 257 custom lists and 59 variants. The exact integer audit checked 1,045 gain floors. The minimum is 1141555808213351697981671 at scale 10³⁵, attained at ((15, 1), (8, 0)). The block expansion counted 94,023,508,996 alternatives, checked 72 balances, and passed the finite endpoints and 21 direct inequalities. The matching total's hexadecimal representation has SHA-256 `2919c5e89b4c5cbf47435ecdd584ee05a7aab5773ace2fc2c729d2a30b40cfda`. See [the local verification log](replay.log).
