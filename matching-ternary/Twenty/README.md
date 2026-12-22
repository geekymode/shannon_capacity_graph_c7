# Twenty-leaf composite tests

Run lean Twenty.lean in this directory using Lean 4.36.0. The two checks use native_decide. They evaluate all binary rectangle partitions by dynamic programming, compare the ternary root witnesses with the binary scores, count the leaves, and check exact coverage on the 27 macro cells. The weights are fixed rational approximations to the local search data. There is no claim that the composite trees fit the physical schedule.

For a deterministic rerun with standard Python 3.11 or later, use the following commands.

    python3 actual.py
    for i in 1 2 3 4; do python3 symbolic.py "$i" 100; done
    for i in 5 6 7 8; do python3 symbolic.py "$i" 1000; done
    python3 gen20.py
    lean Twenty.lean

The random trial logs include repeated trees. The index list in trees.json starts with private ID 19. In each witness, a row consists of three nonempty bit masks. A, D, N have bits 1, 2, 4. X has mask 6 and Y has mask 5. The parent operation order is recorded by left. Divide the raw integer scores by 10^340. The certificate checks the two stated witnesses, not the entire search history.
