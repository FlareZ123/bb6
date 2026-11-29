# Raw45 B1=0RE, E1=1RE: six additional recurrence leaves

Literal five-hole parent: `1RB---_1RC0RE_0RD---_1LD1RB_---1RE_------`. Candidate weighted bound 10000. The 100/1000/9994-step scan with width 1–8 sparse n-grams has 540 first-hole splits, 9723 translated-cycle leaves, 2281 last-hole leaves, 411 sparse n-gram leaves and six growth leaves; maximum query time 135.

| Residual | Growth mechanism |
|---|---|
| `1RB0LE_1RC0RE_0RD0LF_1LD1RB_1LC1RE_1LA---` | Affine sweep: B, left zipper (010101010101)^n 01, empty right; entry 1, epoch 108n+80 |
| `1RB1LA_1RC0RE_0RD1LE_1LD1RB_1LF1RE_---0LA` | Two-zero squeeze, left-turn collision |
| `1RB1LA_1RC0RE_0RD1RE_1LD1RB_1LF1RE_---0LA` | Two-zero squeeze, right-turn collision |
| `1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RE_0LA1LC` | Singleton-top counter, six-step carry |
| `1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RE_0LA1RB` | Singleton-top counter, four-step carry |
| `1RB1LC_1RC0RE_0RD0LC_1LD1RB_1RF1RE_1LA---` | Doubled-bit counter, two-step carry |

## Two-zero squeeze

Write O(k)=1^k. For arbitrary untouched L,R, in either C1 direction,

A(0 L, O(2k+2) 0 R) → A(01 L, O(2k) 01 R) in 4k+5 steps.

The E sweep moves right, E0/F1 moves the right zero left, the A sweep returns to the left zero, which has moved right. Induction gives A(0 L,O(2n)0 R) → A(0 O(n)L,0 O(n)R) in S(n) steps, S(0)=0, S(n+1)=4n+5+S(n). From authentic entry A([],O(4)01) at time 21 (left) or 19 (right), squeezing n+2 pairs and joining the two blocks at collision returns to A([],O(2(n+3))01). Costs S(n+2)+3n+15 and S(n+2)+3n+13, respectively. Exact lists and arbitrary-tail sweeps: [Raw45D2RE1REPair.lean](Raw45D2RE1REPair.lean).

## Counter mechanisms

[Raw45D2RE1RDCounter.lean](Raw45D2RE1RDCounter.lean) now also contains E1=1RE variants with F1=1LC or 1RB; the same binary traversal works with carry lengths 6 and 4, fixed shift 2, turn costs 15 and 11, blank-reachable entry 33 and 27. The four E1=1RD variants are unchanged.

[Raw45D2RE1REDoubleCounter.lean](Raw45D2RE1REDoubleCounter.lean) uses Z=00, I=11. E scans the next bit, left frame I^n 1011. Carry consumes I in 2 steps; reset maps A(n,Z R) to A(0,Z^n I R) in 2n+10 steps, with the identical reset on blank creating the high I sentinel. Starting at time 18 in A(0,I), traversal cost T(n+1)=2T(n)+(2n+10)+2, T(0)=0, and epoch T(n)+2+(2(n+1)+10) produces A(0,Z^(n+1)I). The omitted F1 is never read.

## Source gate

Lean 4.36.0-rc2 local checks of all six entry/growth lemmas used the matching extracted zipper, sweeps and counter proof, with propext and Quot.sound only. The local interface for the original-machine bridge was an axiom; the committed files introduce no axiom. The affine proof is deterministically generated with finite packets of at most five steps. Replay with `python im-results/agent24-raw45/generate_depth2_re.py re1re im-results/agent24-raw45/generated` and existing workflow target `depth2-re1re`. The original-source/axiom gate [46262656434](https://github.com/FlareZ123/bb6/actions/runs/46262656434) is queued on `d3947d192879d09845eb2990aba9e4268021e85a`. No global roster decrement is implied.
