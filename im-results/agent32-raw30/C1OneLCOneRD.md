# Raw30 / C1=1LC / D1=1RD

Status: all six unbounded nonhalting lemmas accepted by Lean in prepare job of run 46662322909; 15/16 shards complete, last shard saved 61/65 modules. Exact resume underway. No child Cover claimed until composition accepts.

Root: `1RB---1RC---0RD1LC1LB1RD------------`.

At a 500-step first-hole scan, the independent selector gives 133109 nodes (16981 open, 23960 terminal, 82357 cycle, 4264 closed-state, 5547 split); ngram 16491 and run/block 482. The eight remaining tables reduce to six unbounded recurrence lemmas, one single-hole terminal at step 706, and one two-hole query at step 4425. The latter expands to 25 nodes (17 ngram, 2 terminal, 5 cycle, 1 split). The spliced counts are 133133 nodes, 16997 open, 16508 ngram and 482 run/block, leaving six growth lemmas and one terminal. The checker validates exact leaf identities before proving the child with bound 20000 (the late split includes a finite witness at weighted score 4428).

## Double sweep

For `1RB---1RC0LE0RD1LC1LB1RD0RF0LB1RF0RA`, let P=00100000100, Q=01111101011, U=01110, S=011111, O=00001000001, F=001000001. The left list includes the scanned symbol, both lists are nearest-first. A configuration A(0U,P^n X) at X=001 enters after 86 steps. The right transfer of P to Q takes 37 steps per block, a turn takes 74,78,116 steps depending on X=001,0010000011,001000001001, respectively. Then the left transfer of Q to O takes 109 per block; finishing costs 77. Since FO=PF, the exact three phases take 146n+151, 146n+155, 146n+193 steps, with the third returning to the first phase at n+1. Thus the positive full period is 438n+499. The untouched tails in the macro equations are universally quantified in Lean. See Raw30OneLCOneRDSweep.lean.

## Five odometers

Four tables share the same transition rules except A1 (0RE,1RE,0RF,1RF), and never consult F1. The entry configuration has left 010U and right 000d, where d is a finite least-significant-first binary word. The A0 prelude to D takes 16 steps. D traverses initial ones and B/E clears them on return, with carry cost 2*c(d)+2, where c counts initial ones; finish costs 6. Hence A(010U,000d) -> A(010U,000 inc(d)) in 24+2*c(d) steps. This holds even for the empty digit list, with blank extension. The four exact entries are 56,56,55,61; their base digits represent 1,1,1,4. A fifth table with A1 unassigned has prelude/finish 18 each and carry cost 4*c(d)+2, yielding 38+4*c(d) steps and entry 109. See Raw30OneLCOneRDCounter.lean. These are positive inductive runs, not evidence from a finite simulation alone.

The candidate finder, late split, exact manifests and existing packed checker are wired into run_oneLB_child.sh and the manual parallel workflow. The new source is pinned at ca6c54c1b7b1822646f2ea2d3aa7296815cc8778. Until the kernel and whole-child composition accept, this is a work-in-progress proof, not a result or global roster reduction.
