# A higher trial rate for Champagne v8

**Rethna Pulikkoonattu and Pavan Shivaram**

The provisional result is Θ(C₇) > 3.25885216367969595. It raises [Jason Champagne’s v8 threshold](https://github.com/champagnej/c7-matching-9a/tree/d5863e9c473904c60d985f12e27cbae98b8893e9) by 0.00000000000018095. The only input change is the numerator in schedule.json.

| Trial | Minimum gain floor at scale 10³⁵ | Test against 10²³ |
|---|---:|---|
| 3.258852163679515 | 1956561753706502739803118 | Pass |
| 3.258852163679690 | 161163238534989968441652 | Pass |
| 3.25885216367969595 | 100118191059983749756021 | Pass |
| 3.2588521636796967 | 92423437176582368723770 | Fail |

The last row fails the prescribed margin for those inputs. It gives no upper bound on capacity. We make no optimality claim for the schedule.

## What changed

Replace 3258852163679515000000000000000 by 3258852163679695950000000000000 over the same denominator 10³⁰. Keep base.json, the 24 switching classes, menus, policy weights, x and u unchanged. The shared randomness across occurrences in a class remains essential. Recompute the integer weights, 72 balance corrections, total and all 664 gain floors at the new rate. The empty signature now determines the minimum. The original minimum occurred at the singleton ((14,1),).

The proof uses [Champagne’s schedule argument](https://github.com/champagnej/c7-matching-9a/blob/d5863e9c473904c60d985f12e27cbae98b8893e9/SCHEDULE.md), including the row exchange and 36-pool estimates, built on the split construction of Pulikkoonattu and Shivaram, Kamieth’s refinements and Abdul-Hadi’s matching theorem. This is a numerical tightening of that construction. Independent mathematical review remains pending. The earlier Lean proofs do not cover this schedule.

## Reproduce

Run from this directory with Python 3.11+, NumPy, SciPy, Git, curl, tar, shasum, a C11 compiler and internet access. Keep Python assertions enabled.

```sh
sh replay.sh
```

This downloads pinned sources into a temporary directory, applies the original v8 patch and changes the one numerator. It checks the supplied totals by the pair audit and block expansion. To also regenerate the totals with the original exact Python solver and compare the entire file, run

```sh
REBUILD=1 sh replay.sh
```

The expected total SHA-256 is `d27d167fafa5550f2fc1b15d35b0f2761a17790201070a23cc280985624511a0`. It hashes the hexadecimal total, not the JSON file. The audits share upstream code and inputs. OpenAI Codex assisted with the numerical search, exact checks and documentation.
