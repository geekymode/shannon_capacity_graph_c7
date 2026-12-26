# A 784-round schedule for the seven-cycle

The provisional computer-assisted lower bound is **Θ(C₇) > 3.25885879526581**.
This schedule uses 697 distinct options across 170 slots.
The search refits trees, scores choices using derivatives of the terminal weight and adjusts the number of rounds. The witness fixes one complete option per slot in each round.

The [Zenith argument](../zenith/README.md) applies with the new schedule and rational endpoint. The [integer calculation](integer.log) bounds the weight from below at scale 10⁵⁰. The [decimal calculation](decimal.log) uses 80 digits and rounds down. Both use the same separation construction. Independent review and formalization remain open.

Apply this patch after Zenith. From the repository root run the following with Python 3.10 or later.

    python3 -B -I experiments/c7-cascade/ascend_325885879526581/verify.py

For individual passes append integer, decimal or tests to the command. No search software is needed.
