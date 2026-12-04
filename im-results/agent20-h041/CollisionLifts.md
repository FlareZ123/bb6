# H041: generalized separated suffix lifts and collision reduction

This is a mathematical extension of [DirectDeficit.md](DirectDeficit.md), not a source-level Lean acceptance or an all-time safety argument.

Write A=02, P=002, B=22 and N(V)=F^c(V)=A^p U for the complete suffix zero-stop normalization, where c is the number of F calls, p the leading A count in its normal form, and U has no leading A. Let D(V) denote the complete deficit. Write L,S for the sum of scanned pairs and first digits.

## Separated lifts

If b>D(V), b>=1, then
```
N(P A^b V) = A^(2c+2) B A^(b-c-1+p) U,
c' = 4c+3, p'=2c+2, D'=2c+1,
L' = 7c(c-1)/2+(b+13)c+L+5, S'=4c+S+2.
```
The intermediate states (0<=j<=c, restricted to existing calls) are:
```
1+4j: A^(1+2j) 2 A^(b-j) F^j(V)
2+4j: A^(1+2j) P 2 A^(b-j-1) F^j(V)
3+4j: A^(2+2j) B A^(b-j-1) F^j(V)
4+4j: A^(2+2j) P A^(b-j-1) F^(j+1)(V)   (j<c).
```
Signed exponents in these displays cancel leading A pairs from the following word, never delete arbitrary digits. Each four-call block is justified by b>D(V); the initial C becomes A, and the final two calls consume one 0 from the remaining A prefix. The final normal word and counts follow by summing the blocks, including the leading A pair contribution.

There is also a separated B lift for b>=max(0,D(V)):
```
N(B A^b V)=A^(2c) B A^(b-c+p) U,
c'=4c,
L'=7c(c-1)/2+(b+6)c+L, S'=4c+S.
```
For c=0 the word is already normal. Otherwise the initial F on B invokes F on V; the next call converts C to A, leaving A 2 A^b F(V). Apply c-1 alternating blocks and the final two calls. The sufficient condition follows from D(F(V))<=D(V)-1 (whenever c>0). All statements are local; an arbitrary suffix is allowed.

## Even collision removes one defect without inspecting its tail

Let T=P A^b V satisfy the first lift's hypotheses. For even a=2l with 0<=l<=c,
```
N(P A^a T) = A^(3+3a+2c) B A^(b-c+p) U,
calls = 5+6a+4c.
```
Proof: for a>0, the first deficit crossing of T occurs at 2a=4l by the P-prefix profile theorem. (For a=0, no alternating blocks are needed.) Immediately after the initial C conversion and 4(2a) further calls, the word is A^(1+4a) 2 P A^(b-l) F^l(V). Four calls consume the two initial zeros of P, producing A^(3+4a) B A^(b-l) F^l(V). Set p_l=p(F^l(V)), V_l=stripA(F^l(V)). The B lift applies with gap b-l+p_l, because D(F^l(V))<=D(V)-l and the stripped-tail deficit is D(F^l(V))+p_l. Its remaining c-l inner calls contribute 2(c-l) A pairs and 4(c-l) F calls. Substitution proves the formula. Thus the collision's parity determines whether a whole defect can be removed with no dependence on the detailed tail.

## Odd collision at the root

If a=2l-1 with 1<=l<=c, the suffix state 2 A^a F(T) has the exact normalization
```
N(2 A^a F(T))=A^(3a+3+2c) B A^(b-c+p) U,
calls=6a+6+4c.
```
This is the root-event case after the three initial zero-stop returns. Since F(T) begins A then a digit 2, its first deficit crossing is at 2a+1=4l-1. After 4(2a+1) calls, the residual is 2 P A^(b-l) F^l(V), preceded by A^(4a+2). Four more calls consume the two zeros. The same B lift gives 2(c-l) additional A pairs and 4(c-l) calls. The formula follows, with the three initial root calls added separately if starting at an odd-3 terminal event.

These reductions preserve the exact tail normal form U, not just its length. They explain a substantial class of defect eliminations in the observed cycle without enumerating the intermediate zero-stop states.

Independent finite regression: all binary words of lengths 0..6 with optional terminal 1/3, and three admissible b values, gave 1,143 P lifts, 1,143 B lifts, 4,680 even collisions and 3,537 odd root collisions, all matching the exact evaluator. This is supplementary to the derivation. An odd internal collision, in contrast, leaves a 2 B residue after a six-call gap traversal; it is not covered by the even theorem. The remaining task is an inductive treatment of those collisions and terminal transitions for the actual root orbit.
