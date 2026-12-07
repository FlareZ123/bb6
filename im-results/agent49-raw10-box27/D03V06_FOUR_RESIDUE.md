# Third D3/6 residual: four-residue restoration proof outline

Machine [8,20,11,6,13,13,3,15,24,20,-1,12]; F0 is unknown. All words near-first. This is a new derivation to be formalized; not a source-accepted theorem.

Let W(n,m,R)=1^n 0 1^m R, n,m≥1. For A on left 0L/right W, the A0/B/C sweep reaches D on left 0^(n−1)1L/right 0 1^(m+1)R. D0 writes 1 and moves left to A; D1 writes 1 and moves left to D. A1/E1 sweep followed by E0,F1,C reaches D on left 1^(n+3)L/right 0 1^(m−2)R when m≥2. D1 then transfers all these ones left-to-right. These macro atoms are directly checkable from the table; count carefully in Lean. In particular A1 on left 10L and right W(n,m,R) reaches A on L/right W(n+4,m−2,R). On left 11L it reaches D on L/right W(n+4,m−2,R), stopping before inspecting L. No F0 query because E0 sees a zero followed by a one.

Claim simultaneous arbitrary-tail return R_n for every n≥1,m≥1: from A on 0L/W(n,m,R), stop at D on L if n is odd, or A on 1L if n is even. The output right word W(f(n),m+δ(n),R) has
* n=4j+1: f=n, δ=1;
* n=4j+2: f=n−1, δ=1;
* n=4j+3: f=n−1, δ=2;
* n=4j+4: f=n−2, δ=2.

The four cases agree with exact symbolic-sentinel traces through n=20, for m=1. The proof should not rely on that sampling.

Strong induction on n. Initial sweep above, then for n>1 D0 leaves A on 0^(n−2)1L with W(1,m+1,R). For any a=4i+1 with a+1<n, a block of four pending zeros can be consumed at once: apply R_a (odd, D on remaining 000 suffix, W(a,b+1)); D0 consumes next zero, leaves A with W(a+1,b+1); apply R_(a+1) (even, A on 1 followed by final pending zero, W(a,b+2)); A1/E/F1/C/D sweep consumes final zero and returns A with W(a+4,b). Thus four-zero restoration advances a by four and leaves b unchanged. All inner calls have index strictly below n. Handle the remaining zeros by residue:
* n=4j+1, j≥1: j−1 groups leave 0001L and a=4j−3. Apply odd R_a and D0, then even R_(a+1); A1 on 11L executes the second sweep and returns D on L, right W(a+4,m+1,R).
* n=4j+2: j groups leave 1L, a=4j+1, b=m+1, so stop at A as desired.
* n=4j+3: j groups leave 01L, a=4j+1, b=m+1. Apply R_a then D1, stopping D on L, with W(a+1,m+2,R).
* n=4j+4: j groups leave 001L, a=4j+1, b=m+1. Apply R_a then D0, stopping A on 1L with W(a+1,m+2,R).
* n=1 base: initial sweep yields D on 1L and W with zero prefix, then D1 returns D on L/right W(1,m+1,R). n=2 base follows initial sweep and D0.

Outer orbit from blank after 4 steps A on empty left/right W(1,1,[]). For any j≥0 odd front W(4j+1,1,[]) returns through R_(4j+1), then D0 on implicit blank, to W(4j+2,2,[]). Even front returns through R_(4j+2) to A on [1] and W(4j+1,3,[]); the A1 sweep and implicit D0 return A on empty left and W(4j+5,1,[]). This gives a positive two-return invariant and should prove nonhalting for every F0 completion. For the odd front, justify replacing explicit current 0 with empty left via the positive first transition (as in Box27D03V06Unary.front). This outline's atom count and list boundary identities have not been formally checked; implement via sweepR and join0, with a generalized block-fill lemma and strong induction as in existing unary proof.
