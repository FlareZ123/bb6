# Counter contacts at a fixed ternary scale

This is a conditional all-parameter arithmetic reduction for the H023 original-table D-section. It does not settle the authentic H023 trajectory or change the global cover. It uses the grammar and strict C-index monotonicity in [AdmissibleFrontier](AdmissibleFrontier.md) and [FrontierMonotonicity](FrontierMonotonicity.md). The new standalone Lean file [CBlockRun.lean](CBlockRun.lean) checks the arithmetic implications below; source/atlas integration remains separate.

## A completed odd-unary block

Write C(J)=D(A(J),0,U(1,5)), U(p,m)=(10)^p 1^m and A(j)=(10)^j 1. In a historical odd-unary O block let its terminal word be U(P,1), and W its fixed right frontier. A C contact at depth d has right word 0 U(pc,m), with pc+m=P and m=2r+1. The distinguished successor of this historical block is Jb=2P+4, and d+m=2P+1-W, hence Jb=W+d+m+3.

For a direct distinguished gate at level s, N=3^(s+2), J+s+10+d=N, 2k+3d+9=2N. A completed historical block has Jb<=J by the established strict distinguished-index increase. After transplanting the C marker, the new counter is (j,p,r)=(k-3,pc+2,r). Necessarily k>m+2, hence j>2r: **the first full reset is forced**, not a case split.

After the reset set L=p+3r+2, j1=j-(2r+1), T=j1+L. Then

    2L+d+W+2=2Jb
    2T+2d+11=2N+W.

Each additional full reset triples r+1 and increases j+r+1 by one. After e additional resets, r_e+1=L*3^e, j_e+r_e+1=T+e, and the stopping criterion is T+e+2 <= 3^(e+1)*L. These formulae are exact, with no simulation horizon. For odd terminal j_e the next distinguished J'=3+T+e+3^(e+1)L>N; for equality j_e=2r_e, J'=12*(r_e+1)+2>N. Neither can yield a direct gate at the old scale. The nested even-gate exit is not eliminated.

## The remaining same-level C branch

For the safe-even terminal branch, 2J'=2+T+e+3^(e+1)L. Put a=3^(e+1) and write d' for the next eligible direct gate depth at the same scale. Then

    4d' + 2aJb + W + 4s + 33 + 2e
        = 2N + (a+2)d + aW + 2a.

Moreover 2(d-d') >= 2s+W+13+2e, so the depth strictly decreases. In particular the minimum additional-reset count cannot increase while staying in the same historical O block: decreasing d by 2h increases L by h and T by 2h, and the stop inequality is monotone because a>=3.

On one fixed-e phase define

    A=2aJb - 2N - (a-1)W - 2a + 4s + 33 + 2e,
    X=A-(a-2)d.

A and X are positive whenever the depth decreases. The return is 4d'+A=(a+2)d, or 4X'=(a+2)X. Since the safe-even terminal has even e, a=3 mod 4; with odd N, even Jb, W=1 mod 4, A=3 mod 4 and eligible d=3 mod 4, X is divisible by four. Thus n successive eligible maps in this fixed phase imply 4^(n+1) divides X0 and 2(n+1)<=floor(log2 X0). This bounds the length of a repeated C-contact phase without expanding it, complementary to the D-block affine bound. It does not exclude crossing into a B label.

## Evidence and limits

The arithmetic file was compiled locally with Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a), using only Std. The printed theorem dependencies are standard propext, Quot.sound and Classical.choice; there is no sorry. The above proof assumes the grammar relations and completed-block provenance, not arbitrary legacy contacts.

A targeted check using the existing full-frontier evaluator through 20,000 post-seed events found 324 direct C contacts, all forcing the first reset, and 22 same-scale safe-even returns (21 with one total reset, one with three). This is a finite regression, not evidence that the hypothesis holds for all authentic requests, nor a nonhalting certificate.

The remaining priority is to exploit the normalized mass and contact genealogy across blocks, rather than merely increase the finite trace.
