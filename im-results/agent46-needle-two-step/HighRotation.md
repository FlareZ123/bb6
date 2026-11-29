# Large-denominator rigidity for affine cancellation ancestry

This is an intermediate research checkpoint, not a halting/nonhalting decision. It concerns the Space Needle cancellation reverse tree and the same three-term rotation as Agent20's GenericHistory/AsymmetricResonance. No canonical holdout has been removed.

## Theorem

Use N=3^(2r), a=(N+5)/2, A=2^a, E=(2r+1)a, c=2^x, L odd, d even, and 2Lb=cAP+d with (A+3)P+N=A^(2r). The reverse-history update for denominator index m is

    (L,x,d) -> (L(2^m+3), x+m, 2^m(d+L(5-2m))).

Starting at (1,0,0), every history satisfies L>=c and d<=2(L-c). Indeed 2^m(5-2m)<=6 for m>=1, and substitution into the update preserves the bound. Consequently C=d+L(5-2m)<=c(5-2m) for m>=2. For m>=4 set K=-C>0; K is odd, K>=c(2m-5).

For r>=3, a<2m, 0<x<m, and a zero rotated sum
    (-3)^q 2^U + (-K-cN)(-3)^p 2^B - 3K 2^h = 0,
where p=floor((a+h)/m), q=floor((E+h)/m), B=(a+h)%m, U=(E+h)%m+x, h<m, the only possibilities are
    m=a, or (x=2r and 2m=a+1).
In particular there is no m>a.

All four nontrivial resonance cases are proved in the accompanying arithmetic Lean file. This replaces a potentially large divisor search in the high region with two explicit candidates (under the good-rotation condition). For the low region 2m<=a, see AffineThreeAdic.md for the separate exact 3-adic congruence filter.

## Proof outline

The coefficients in the rotated equation are odd. If m!=a, then B!=h. The minimum binary exponent must occur twice, so either U=h<B (constant resonance) or U=B<h (middle resonance).

* m>a, constant: Jm=E+x, J<=2r+1, (-3)^J=(K+cN)2^a+3K, impossible.
* m>a, middle: Jm=2ra+x, J<=2r, K(2^(m-a)-1)=cN-(-3)^J. The correction lower bound excludes m-a>=2; gap one forces J=2r and a contradiction.
* a/2<m<a, constant: Jm=E+x and 2r+2<=J<=4r+2. The rotated equality gives c 2^(a-m)<=3N. Thus x+a-m<4r+4 and the resonance forces a<(4r+4)^2, contradicted for r>=3.
* a/2<m<a, middle: Jm=2ra+x, J<=4r, K(3+2^(2m-a))=3((-3)^J-cN). This yields c<N and x+2m-a<4r+4; the resonance forces J=4r. Then 4r(2m-a)=2x and 0<x<4r, giving 2m-a=1 and x=2r.

## Evidence and next steps

Locally checked with Lean 4.36.0-rc2. Nine declarations (history_upper, correction_upper, above_constant, above_middle, below_constant, below_middle, minimum_resonance, a_large_of_r, high_rotated) have only the standard Lean axioms propext, Classical.choice and Quot.sound. Restore via `python restore_high_rotation.py` then run `lean HighRotationArithmetic.lean`. Raw SHA-256: 455d602e9dfa42b2b832ae545a426ac058ab6f518c7192e4ad1a878c6813ce60.

The arithmetic file is standalone. The bridge from actual AffineNode and the existing good-rotation theorem is the next task; this checkpoint by itself does not assert a source-connected inverse enumeration or eliminate the two exceptional indices. In particular m=a must be tested before multiplication by A+3, which can introduce a spurious divisible congruence.
