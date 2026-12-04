# Raw30 / ZeroRE / 1LD row 69: exact three-hole reduction

Frozen literal: `1RB0LC1RC0LB0RD0RE1LB---1LD1RA------` (D1, F0, F1 missing), first query D1 at ordinary time 1452. The older parent manifest was stale: the complete independent block proof had already passed on 4 December in run 47250706554 before these supplementary witnesses were discovered. These are alternative descriptions of the dynamics, not new covered mass.

## Supplemental mathematical witnesses (not a new closure)

There are 25^3 = 15,625 literal completions. A D1 halt is bounded. If D1 is an ordinary transition to A–E, the states A–E form a closed nonhalting subsystem for every F0/F1 completion (20 × 625 = 12,500). The four D1 transitions to F first query F0 (left moves) or F1 (right moves) at time 1453. A halt in that first F slot is bounded. The 96 ordinary first-F choices have the following exact partition, given in [LD69Witnesses.json](LD69Witnesses.json):

| Class | Number of one-hole cylinders | Literal completions |
|---|---:|---:|
| Symbolic affine return | 52 | 1300 |
| Exact configuration cycle | 2 | 50 |
| Arbitrary-left-tail pump | 3 | 75 |
| Final-hole query, ordinary time ≤ 2962 | 31 | 775 |
| Unresolved | 8 | 200 |

For the final-hole queries, a halting action halts at the recorded time, while an ordinary action makes the entire six-state table total and nonhalting. Thus each is bounded. All bounded cases have ordinary time ≤2962 (weighted upper bound 2968 using the existing first-one delay theorem). The descendants unresolved by this supplemental affine method alone are 0LF_0LA, 0LF_1LA, 0RF_0RB, 1LF_0LA, 1LF_0LC, 1LF_1LA, 1LF_1LE, 1RF_0RA. Together the closed-state, bounded and all-time mathematical witnesses account for **15,425 of 15,625** literal completions, leaving 200 for that method. All 200 are already covered by the prior accepted block proof. No new covered mass or global decrement is claimed.

## Affine witnesses

Let D(N,R) be the nearest-first zipper `D(1(0111)^N,R)` (left includes the current cell). Each affine row stores `[D1_firstF, N0, R, d, A, B, blankEntry, seedN]`. It establishes, for every k ≥ 0,

    D(N0+k,R) -> D(N0+k+d,R) in A*k+B primitive moves.

The exact symbolic alignment partitions every trajectory into finite prefix kernels and repeated four-cell sweeps with arbitrary untouched tails. The existing LF91 solver has been reused, adapting only the literal slots and module name. All 52 symbolic paths were found, including the two that require N0=2. Their correctness is not based on assuming constant differences in observed runtimes: the solver constructs explicit primitive symbolic actions and the source generator emits sweep soundness and composition lemmas. Every seed was replayed from the exact blank table.

Three additional fixed pumps use D/E configurations with an arbitrary untouched left suffix X:

| D1 / first F | State | Prefix P | Insert I | Cost | Blank entry |
|---|---|---|---|---:|---:|
| 0LF / 0RC | D | 000010 | 10 | 14 | 1967 |
| 0RF / 0RC | E | 001000 | 100 | 11 | 2880 |
| 1RF / 0RC | E | 001010 | 110 | 11 | 1693 |

In each case `(PX,[])->(PIX,[])` exactly, with no access to X. The other two cycles return to the exact D1 query configuration in two moves.

## Source boundary and next step

[LD69Sweep.js](LD69Sweep.js) emits original-source Lean certificates for the 57 nonhalting witnesses. The shared manual LD66 workflow was extended to route 69D groups, but its pilot was cancelled once the earlier complete block proof was found. These witnesses were checked symbolically in JS, not kernel-accepted. Use the existing accepted row69 block Cover (artifact 15802966171), not these alternate witnesses, for the 1LD parent. Do not spend further runner time on this already closed leaf.
