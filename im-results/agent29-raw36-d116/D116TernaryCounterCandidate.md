# D116 F1-hole ternary-counter family (experimental)

**Status:** new computational structure identified; not yet a Lean proof. This belongs in im-results, not results. Do not count these six literals as closed until a source-accepted NeverHalts theorem is committed.

## Six residual tables

Six of the 27 residual D116 literals share the same ten defined transitions and the same missing F1 transition:

| Variant | A1 | B1 | Other common transitions |
|---|---|---|---|
| 1 | 0LC | 0LA | A0=1RB, B0=1RC, C0=0RD, C1=1RF, D0=0LD, D1=1LE, E0=0RF, E1=0LE, F0=1RA, F1=--- |
| 2 | 0LC | 1RB | same |
| 3 | 0LE | 1RB | same |
| 4 | 1LA | 1RB | same |
| 5 | 1RA | 1RB | same |
| 6 | 1LB | 1RB | same |

Exact 36-character encodings, in the same A0,A1,B0,B1,...,F0,F1 order:

1. 1RB0LC1RC0LA0RD1RF0LD1LE0RF0LE1RA---
2. 1RB0LC1RC1RB0RD1RF0LD1LE0RF0LE1RA---
3. 1RB0LE1RC1RB0RD1RF0LD1LE0RF0LE1RA---
4. 1RB1LA1RC1RB0RD1RF0LD1LE0RF0LE1RA---
5. 1RB1RA1RC1RB0RD1RF0LD1LE0RF0LE1RA---
6. 1RB1LB1RC1RB0RD1RF0LD1LE0RF0LE1RA---

## Clean growth family

Let C_n be the configuration with control state A, the 4n+1 cells immediately to the left of the head all equal to 1, and the scanned cell and all cells to its right blank. The simulator reaches C_1 from the blank tape for all six variants:

| Variant | Blank-to-C1 steps | C1-to-C2 | C2-to-C3 | C3-to-C4 | C4-to-C5 |
|---|---:|---:|---:|---:|---:|
| 1 | 27 | 98 | 302 | 914 | 2750 |
| 2 | 27 | 86 | 266 | 806 | 2426 |
| 3 | 39 | 86 | 266 | 806 | 2426 |
| 4 | 28 | 86 | 266 | 806 | 2426 |
| 5 | 25 | 86 | 266 | 806 | 2426 |
| 6 | 37 | 86 | 266 | 806 | 2426 |

The observed transition costs satisfy c_(n+1)=3c_n+8 for n=1..3. The observed closed forms are 102·3^(n-1)-4 for variant 1 and 90·3^(n-1)-4 for variants 2–6. The deterministic simulator also runs each blank-start machine for 200,000 steps without reaching F1.

If the recurrence is proved for every n, the family gives arbitrarily long live prefixes. Since F1 is the only undefined transition, this would establish NeverHalts for each of the six partial tables and every compatible completion.

## Ternary gap grammar

At the intermediate state-A configurations whose left list is exactly [1], encode the right tape by its zero-run gaps between successive 1s. The observed counter states for the run C_n → C_(n+1) are exactly two ordered groups, each of size 3^n.

Base groups:

- G_A(1) = [[5], [1,3], [2,2]]
- G_B(1) = [[6], [1,4], [2,3]]

For a parent gap vector g=[a]++tail, its three children are:

- child0(g) = [a+4]++tail
- child1(g) = [1,a+2]++tail
- child2(g) = [2,a+1]++tail

Define expand(level) by replacing each parent, in order, with child0, child1, child2. The observed levels are G_A(n+1)=expand(G_A(n)) and G_B(n+1)=expand(G_B(n)). The state-A gap-vector sequences for all six variants match this grammar at n=1,2,3, with 6, 18, and 54 configurations respectively. The child0→child1 segment takes 10 steps and child1→child2 takes 12 steps for the tested parent vectors.

This is a ternary-counter structure, not merely a long-run simulation. The recursive carry/chain between the child2 state of one parent and the child0 state of the next parent is the remaining proof obligation.

## Formalization route

- Reuse im-results/agent31-three-hole-tnf/SweepPumping.lean, especially run0, join0, sweepL, sweepR, and never_of_growth.
- Use im-results/agent29-raw36-d116/D116BinaryTrio.lean as the existing binary-counter proof template.
- Formalize the gap-word encoding and the two 10-step/12-step child transitions for arbitrary tails.
- Prove the recursive carry/chain over expand, yielding the observed 3c+8 growth recurrence.
- Apply never_of_growth to each of the six variants, then source-audit the resulting theorems against the original dependencies.

The reproducibility script is simulate_ternary_counter.py. Run it with Python 3; it asserts the six clean-growth sequences, the 200,000-step no-F1 prefixes, and the exact gap grammar for the first three levels. Its output is computational evidence only. No NeverHalts theorem or D116 parent Cover is claimed here.
