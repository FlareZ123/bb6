# 31/33 coupled tape experiments — historical obstruction

**Superseded mathematical approach:** see [joint seven-phase return proof](ZeroREOneRD3133Growth.md). Both rows have all-time paper proofs, with original-source Lean acceptance pending. The older experiments below did not decide either literal. The already accepted common right sweep (Raw30ZeroREOneRD3133Sweep.lean) is the productive starting point. For row31, use A(L,R) with L nearest-first excluding scanned cell, R including it; omit trailing zeros.

Opaque-tail first-return rules for A0, using prefix replacement on L,R and preserving the remaining tails:
| L,R before | L,R after | steps/state |
|---|---|---|
| 1,01 | empty,100 | 3/A |
| 0,01 | empty,000 | 3/A |
| empty,0011 | 011,1 | 3/E |
| empty,00101 | 011,10 | 5/A |
| 1,00100 | empty,100101 | 9/A |
| 0,00100 | empty,000101 | 9/A |
| empty,0001 | 11,00 | 4/A |
| empty,00001 | 0111,1 | 6/E |
| empty,000001 | 0111,10 | 8/A |
| empty,000000 | empty,100101 | 12/A |

These finite rules were computed in JS; formalize with arbitrary-tail rfl kernels before using. Blank boundary is interpreted via implicit zero padding. Sampled A/E1 configurations suggest canonical left words 1^m(01^{>=2})* plus the exceptional entire word 01. Right tokens x=001,y=01,z=011; a greedy maximal pure suffix apparently excludes zy, while yz was seen only at A1 with right prefix 1yz and left prefix 01110 in a two-million-step sample (109 times). These are empirical observations only. An explicit product-grammar counterexample is A(101111011,0010010100101) -> A(01111011,10010110100101) in nine moves, producing zy; the input was an abstract candidate, not established reachable. Thus a right-language invariant independent of the left packet boundary is insufficient.

Reverse-NFA tape abstraction plus bounded prefixes and macro expansion until A/E1 was tried. Token n-gram grammars of lengths 3–7, after separating leading yz transients, were learned from 800k steps (6551 distinct right-word patterns); none gave closed abstract reachability. At k=7, example invalid output A(101111011,0010010100100101101101100101) -> A(01111011,10010110100100101101101100101) in nine moves. Increasing n-gram length blindly is not recommended. Instead use paired regular language indexed by left boundary type, or group macro returns across the transient A sections; use the shared sweep for both variants and check each exact transition in Lean. No global decrement from these experiments.

## Shared symbolic macro source

Generated 30 common finite prefix kernels for both variants in Raw30ZeroREOneRD3133Local.lean, with independent arbitrary L and R tails; symbolic simulation refuses to inspect opaque tails. The definitions reuse the accepted sweep table, but this new module itself has not yet been CI-checked. Use it to avoid rederiving the local rules when constructing the coupled invariant.
