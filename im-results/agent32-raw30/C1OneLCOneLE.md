# Raw30 / C1=1LC / D1=1LE discovery (Agent 50)

Root `1RB---1RC---0RD1LC1LB1LE------------`, first E0 query at step 11. Exact discovery at cutoff 500 with 24 E0 ordinary assignments: 358393 nodes; 26162 open, 67344 final-hole, 243614 cycles, 6340 closed-state, 14933 split. Of open leaves 24869 ngram, 1278 symmetric run/block candidates; 15 hard. This is a candidate census, not an accepted cover.

| Table | Candidate |
|---|---|
| 1RB0LC1RC0RF0RD1LC1LB1LE1LA1RE---0RE | compressed F0 query at 148060109899; source proof pending |
| 1RB1RA1RC0RF0RD1LC1LB1LE1LA0LA---1RE | late 746 |
| 1RB1RA1RC0RF0RD1LC1LB1LE1LA1RB---1RE | late 696 |
| 1RB0RE1RC0LF0RD1LC1LB1LE1RA1LA---0LD | aligned block width 7, L4 R4, 1382 states |
| 1RB1RF1RC1RA0RD1LC1LB1LE1RB1LA---0LD | late 18966 |
| 1RB1RF1RC1RA0RD1LC1LB1LE1RB0LD---0LD | late 13064 |
| 1RB1RF1RC1RA0RD1LC1LB1LE0RE1LA---0LD | late 19220 |
| 1RB0RF1RC---0RD1LC1LB1LE1RE0RA1LF0LC | late 2369 |
| 1RB1RE1RC1RA0RD1LC1LB1LE0LF0LD0RA--- | late 13319 |
| 1RB1RE1RC1RA0RD1LC1LB1LE0RF0LD---1LA | late 13319 |
| 1RB1RE1RC1RA0RD1LC1LB1LE0RF0LD---0RB | late 16169 |
| 1RB1RE1RC1RA0RD1LC1LB1LE1RF0LD---1RA | late 13065 |
| 1RB1RE1RC1RC0RD1LC1LB1LE1RF0LD---1RA | late 784 |
| 1RB0LD1RC---0RD1LC1LB1LE1RF1RA0RC1RE | aligned block width 7, L3 R4, 13904 states |
| 1RB0LC1RC---0RD1LC1LB1LE1RF1LA1LD1RF | late 602 |

The 12 finite witnesses and two block candidates leave exactly one hard table at this screening stage. The first-hole bound for the twelve smaller late leaves should exceed 19220. The slow F0 case now has the exact compressed computation below; a checked Cover remains pending.

## Final hard leaf: exact compressed first-hole computation (Agent 50)

For `1RB0LC1RC0RF0RD1LC1LB1LE1LA1RE---0RE`, the sole missing instruction is F0. The independent literal simulator reaches A0 immediately left of five ones after 12 transitions. Let a return section be A0 with blank tape on its left and right-side runs `[n1,...,nr]`, separated by one zero, all lengths at least 2.

### Local sweep identities

During an epoch write P for the completed positive runs strictly to the left of the current marker, a for the number of consecutive ones immediately to its left, n for the active right run, and m for the next right run (0 if absent); completed runs are separated by a single zero. The A0 marker is a zero. The following identities are obtained from the literal transitions and preserve arbitrary untouched tails:

* n=1: A0 writes 1 and goes right to B1, which erases the one and moves right to F0. First undefined query after 2 transitions.
* n>=4: A0, B1, F1 enter E on the fourth position counting the marker as position 0. E traverses the n-2 remaining ones and fills the next zero. A1 erases the old rightmost one, C moves left over n-3 ones, then C0,D1,E0 return to A0. The new marker is one cell right, and (P,a,n,m) becomes (P,a+1,n-2,m+1). Cost 2n+3. This also applies at the right boundary, creating the next run when m=0.
* n=2: A0,B1,F1,E0 take four transitions, placing a+1 on the completed prefix, with a reset to 0 and active run m+1.
* n=3: 15 transitions enter C immediately left of the now-cleared marker, with right-side tape 0 followed by m+4 ones, then the untouched suffix.
* In the C return phase, when a>0, C scans a ones and C0,D1,E0 shift the separator left, giving a new right run a+1 before the previous right run. Cost a+3. If a=0, C0,D0,B0 fill the two adjacent zeros and C scans the two written ones and the preceding completed run b (0 if absent), then C0,D1,E0 merge b+3 ones into the first right run. Cost b+8. In either case, if another completed run c remains, A1 clears its last one in one transition and the C phase repeats with a=c-1. Otherwise the new A0 is immediately left of the whole right-side run list.

The even case advances to the next active run and the odd case resets. Consequently the bulk transfer can be performed t=floor((n-2)/2) times in one arithmetic step, with exact cost t(2n+3-2(t-1)). All return sections have run lengths >=2: each new run created in C with a>0 has length a+1, the merge case increases an already positive run, and the untouched runs satisfy the original condition.

### Arithmetic halting gate

Let W=sum(2^i*n[i], i=0,...,r-1). The even sweep transfers n/2 into the next run and advances, exactly dividing the weighted remaining sum by 2. At the first odd active length the sweep either queries F0 (length 1) or returns (length >=3). A length-1 active run cannot occur with a positive unprocessed original tail because every original run is >=2. When the original list is exhausted, the same sweep operates on the carried integer. Thus a return section reaches F0 during its next epoch iff W is a power of two.

### Exact computation

Run `node oneLCOneLE-long-halter.cjs` in this directory (source commit 56e9961c25a4abe175825c26be282bdb7d377d9b). It uses exact BigInt counts, checks the arithmetic halting gate at every return section, and independently tests 599 small run-list sections against a direct literal simulator. The return section with zero-based epoch index 11248 is:

```
[78,4691,11629,9387]
W = 131072 = 2^17
entry = 147771918548
final epoch cost = 288191351
first missing F0 query = 148060109899
halt if F0 is the halt instruction = 148060109900
```

All prior epochs return without querying F0. In particular the 24 ordinary completions of F0 have no halt instruction, hence cannot halt; the halting completion has the displayed finite count under the convention counting the halt instruction. This establishes a compressed arithmetic candidate for the one-hole leaf; **it is not yet a Lean-accepted Cover**. A checked parent graft must raise the cutoff (e.g. to 150000000000 ordinary moves, or the appropriate weighted equivalent), verify the source-level macro semantics and the finite arithmetic trace, then integrate the other fourteen candidates. The community list does not contain this literal as a current holdout; this computation addresses the missing local Raw30 coverage edge, not a claim of novelty over external work.
