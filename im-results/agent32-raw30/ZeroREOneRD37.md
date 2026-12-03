# Raw30 / ZeroRE / 1RD row 37: five-phase positive growth

**Claim:** the exact partial table `1RB0LC1RC0LD0RD0RE1LB0LA1RD0RF1RC---` never queries its sole missing transition F1 from blank, so **every compatible completion is nonhalting**. This is an all-time paper proof, with seven opaque-tail finite computations independently checked by JavaScript. Lean source accepted by [focused run 47050612400](https://github.com/FlareZ123/bb6/actions/runs/47050612400), pinned source 39fd74eb975f82bae5547d391e85cf6b6a8bc79e. Parent Cover integration is separate. No global decrement is claimed.

## Exact return law

Use nearest-first zipper notation A(L,R) with L strictly left of the head and R including the scanned square. Define

- p = 0111111 (left packet), P = 1101010 (right packet).
- X = 000101, J = 100101010.
- U(k) = 1(01)^k; S = 110101.
- C(n,T) = A(blank, X P^n T), where the suffix is blank after T.

The literal finite blank prefix reaches C(5,U(14)) after exactly 1586 primitive moves. For every n >= 1 there is an exact five-phase return:

| Start | End | Positive primitive cost |
|---|---|---:|
| C(n,U(14)) | C(n+2,U(9)) | 46n+58 |
| C(n+2,U(9)) | C(n+4,U(4)) | 46(n+2)+58 |
| C(n+4,U(4)) | C(n+5,S) | 46(n+4)+58 |
| C(n+5,S) | C(n+7,U(0)) | 46(n+5)+100 |
| C(n+7,U(0)) | C(n+5,U(14)) | 46(n+7)+192 |

The combined recurrence is C(n,U(14)) -> C(n+5,U(14)) in 230n+1294 moves. Hence the authentic orbit has arbitrarily long fully defined prefixes. No completion can halt or first query F1. The proof does not extrapolate a fit to empirical times.

## Finite primitive kernels and induction

The following equations are exact. L,T are arbitrary untouched tails. The right of a word in the last two entries is blank, and the left of the boundary is blank.

```
A(L, XP T)       -> A(p L, X T)       27
A(p L, J T)      -> A(L, JP T)        19
A(blank, J T)    -> A(blank, XP T)    26
A(p L, X1010 T)  -> A(L, JP1 T)      51
A(p L, XS)       -> A(L, JPP1)       93
A(p^3 L, X1)     -> A(L, J U(14))    223
blank            -> C(5,U(14))       1586
```

The [literal kernel checker](ZeroREOneRD37.js) verifies the finite premises without reading an opaque tail. It also checks 60 independent finite phase examples, which are regression tests only.

For any n, apply the first kernel n times to move P^n to p^n. This costs 27n. The second kernel iterated m times moves p^m back to P^m at cost 19m, and the third adds one more P and restores X at cost 26.

For k >= 2, U(k)=1010 U(k-2). When n>=1, the fourth kernel consumes one p and returns A(p^(n-1), JP1 U(k-2)); the left sweep and boundary yield C(n+1, 1 U(k-2)). Total cost is 27n+51+19(n-1)+26=46n+58. For k=14 or 9, 1 U(k-2)=P U(k-5), while for k=4 the residual is S. This proves the first three phases.

For S, the fifth kernel consumes one p and returns A(p^(n-1), JPP1). The left sweep and boundary return C(n+2,U(0)) in 27n+93+19(n-1)+26=46n+100.

For U(0)=1 and n>=3, the sixth kernel consumes three p packets and returns A(p^(n-3), J U(14)). The left sweep and boundary return C(n-2,U(14)) in 27n+223+19(n-3)+26=46n+192. The five-phase itinerary always enters this exceptional branch with n+7>=8.

Summing the five costs yields the displayed recurrence. Induct on the number of cycles from the exact 1586-step seed. Each kernel's steps are defined, and every cycle cost is positive; determinism and compatibility therefore imply nonhalting at every primitive time. This closes a literal cylinder of the canonical cut, not the whole 1RD child.

## Reproduction and integration

- Accepted original-source module: [Raw30ZeroREOneRD37.lean](Raw30ZeroREOneRD37.lean). It imports the existing SweepPumping soundness bridge and ends in `BB6.Agent32Raw30ZeroREOneRD37.never` for every compatible machine.
- Run `node im-results/agent32-raw30/ZeroREOneRD37.js`.
- Focused manual workflow: `agent32-raw30-parallel.yml`, branch input `ZeroREOneRD37`, pinned source.
- This exact row is now in the 1RD manual proof roster, preserving separate block and late-query proof obligations. Remaining hard rows are 31,33,77,79; no need to redo row 37 discovery.
