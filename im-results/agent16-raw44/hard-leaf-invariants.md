# Raw44 hard-leaf invariant proofs

Three newly source-kernel-checked nonhalting families, independent of bounded simulation.

## B1=1LC, literal sparse table 96

`1RB---_1RC1LC_0RD1LE_1LD1LB_0LE1RF_1RA0RF`

[Raw44B1LC96Counter.lean](Raw44B1LC96Counter.lean) establishes a two-sided block invariant. Write Z=00000, O=11111, and enc for the map from a finite Boolean digit word to concatenated Z/O blocks. At state F (head included in left list), the frame has left word 0 Z^n O and either empty right word or 0000 enc(bs). The frame is reached after 43 blank-root steps with n=1 and empty right word.

The initial nine-step local computation produces state E with left Z^n O and right O enc(bs), treating an empty right word as bs=[]. Five-step E-sweeps remove each Z block from the left to the right.

* n>0: one more step returns to F with n'=0 and right digit word 0^(n-1) 1 bs.
* n=0: five steps establish state F on 1 with right enc(bs). Scan all leading O blocks, each in five steps, writing Z blocks on the left. One final step returns to a frame with n'=k+1, where k is the number of leading one digits, and either the suffix after the first zero digit or the empty right word.

These are all positive-cost exact computations with arbitrary finite tails, not a one-parameter repeated-word conjecture. Induction yields arbitrarily long live prefixes, proving NeverHalts for every compatible completion. `#print axioms never`: propext, Quot.sound. Source Git hash from local checked file dae363ea7d3edac42539eda190e6ebd8dee3cfc5.

## Two top-level high-hole tables

`1RB---_1RC0LE_0RD0RA_1LD1LB_1LB1LB_------` and `1RB---_1RC0LE_0RD0RA_1LD1LB_1RE1LB_------`.

Both reach state B with left 01011(1110)^n111011 and empty right. Entries 63 and 71, respectively. Exact sweep return times are 12n+49 and 16n+57, with n increasing by one. Both leave three transitions arbitrary, so together cover 31,250 distinct physical completions of Raw44 (without any orbit multiplication). The parameterized configurations and returns are encoded in [top4-manual-pump.jsonl](top4-manual-pump.jsonl). Reproduce the checked Lean source with:

`python im-results/agent19-raw40-cut/emit_autopump.py im-results/agent16-raw44/top4-manual-pump.jsonl BB6.Agent16Raw44Top4ManualPump > Raw44Top4ManualPump.lean`

Both generated never theorems passed local Lean 4.36.0-rc2, propext and Quot.sound only. Generated source hash fcda60f35d51295adc3e7486cf37c4c9cce8333c. The high-hole tables are part of the untrusted canonical frontier search, but these literal-table lemmas do not depend on that search being complete.
