# OneRE ZeroLD discovery and two exact recurrence certificates

Candidate census (untrusted finite discovery only): 566809 cut nodes; 22374 open; 20522 NGram; 1811 symmetric run/block; 41 residual. Exact 200000-step scan partitions these as 27 first-hole, 9 side-cycle, 5 still open. Two of five have source-level nonhalting proof candidates.

- `1RB---1RC1RF0RD1RE1LB1LD0LD0RB1RA0LF`: B at blank left boundary, with right word in four families. Write (T=1^6 0). S(a,b)=1^(8+4a) 0^(1+b) T; U(b)=1^6 0^(4+2b) T; V(a,b)=1^6 000 1^(3+8a) 0^(1+2b) T; W(a,b)=1^6 000 1^(8+8a) 0^(1+2b) T. Entry S(1,3) at step149. Exact return rules: S(a,b+2)->S(a+1,b), cost12a+34; S(a,0)->U(1+2a), cost12a+45; S(a,1)->U(4+2a), cost12a+77; U(b)->V(0,b), cost43; V(a,b+1)->W(a,b), cost24a+59; V(a,0)->S(1,2+8a), cost24a+54; W(a,b)->V(a+1,b), cost24a+67. The seven independent-exponent symbolic traces were discovered by sample alignment but checked by exact finite computation of the AutoN action semantics and soundness theorem, not by extrapolation. Shape equality lemmas locally checked using copied original definitions; full source gate pending.
- `1RB---1RC0LB0RD1RE1LB1RF0LD1RD0RE0RA`: B at blank left boundary with right word 0^(9+4k)(100)^(1+2k)1010, authentic seed step189; exact return to k+1 costs152k+326. Eight variable sweep transfers and 21 fixed/frame chunks. Source gate pending.

Other three residual literals: `1RB1LD1RC0LD0RD1RE1LB0LA0LD1RF0RB---`, `1RB1LD1RC---0RD1RE1LB1LF0LD0RB0LA0RC`, `1RB0LB1RC---0RD1RE1LB1LF0LD1RA0RA0LF`. They appear counter-like, not yet proved. No full child cover or global decrement claimed.

Source gate 47303479072 accepted R1 and R4. Third residual R3 (`1RB0LB1RC---0RD1RE1LB1LF0LD1RA0RA0LF`): correlated grammar, not independent side projections. Let A = 0* or 0^(3+5n)10 A or 0^(4+5n)1 A. Section E has current bit b and left b 1^m 0, right R. Three families: b=0,m=4+5k,R in A; b=0,m=5+5k,0R in A; b=1,m=4+5k,R in A. Authentic seed at23 is second family k=0,R=empty. Exact return rules via F left erasure (m+2 steps) and bounded scan kernels give positive closure under all grammar cases, including all-zero terminal words. In particular the 0^(3+5n)10 production retains the extra zero that is needed after a three-gap scan; independently allowing every gap in {3,4,0} mod5 is unsound. Full local kernel proof including shape closure passed; source-connected transfer gate pending. See Raw30OneREZeroLDR3.lean.

R3 source-connected Lean gate [47305115838](https://github.com/FlareZ123/bb6/actions/runs/47305115838) passed at 903017dcdc2eea03ff28d1f39c44412d2a03330c. Three of the five hard leaves are now accepted. Two still open; finite leaf integration is separate.

## Partial R0 carry lemma and exact finite candidates

R0 remains open. Let P=1100, I=0111, B(W)=B at blank left boundary with right W. Two exact arbitrary-tail returns have been checked locally in Lean against copied original zipper primitives:

- B(P^n 1101 R) -> B(P^(n+1) 10 R), cost 8n+10.
- B(P^n 10 R) -> B(P^(n+1) R), cost 8n+6.

The 4n-step forward sweep transfers P to I (zero current), the reverse sweep transfers I to P (111 at current). The finite bridge and finalization are verified reductions; source module Raw30OneREZeroLDR0Carry.lean, not yet source-connected. The hard remaining case is a right suffix beginning zero after the maximal P-prefix; this cannot be treated as arbitrary zero-containing suffix because e.g. 0011 causes F1. The observed first cycle of return tails is 110100 -> 11001000 -> 1100110000 -> 1100110101000, then the two carry rules repeat with a longer prefix. Need correlated grammar for the zero-leading bridge, not another brute force search. R2 remains separately open.

OneREZeroLD-late.tsv preserves the exact 41 candidates in scan order, with type (0=unresolved at 200000,1=first hole,2=side-cycle) and time (zero for open). R1/R3/R4 type0 rows have since been proved; 27 finite hole rows and 9 side cycles require actual checked replay. Maximum observed first-hole time 138172; use bound >= 138178 (or conservative 200000) after weight/delay check. No full parent cover yet.
