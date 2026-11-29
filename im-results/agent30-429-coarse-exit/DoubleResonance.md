# Exact double-resonance elimination and the third Cantor obstruction (#429)

## Result and scope

For the separated prepared-state excursion already studied in this directory, the two successive exceptional words determine the next deviation and rank error **exactly**. Eliminating the scale yields a necessary Cantor equation with only the two finite digit words and the candidate third word. An arbitrary-length low-digit pruning theorem then certifies that a rejected prefix excludes the entire third resonance. This is a conditional return result in the exact accelerator, not a blank-root reachability result, nonhalting certificate, or BB(6) upper bound.

## Exact formulas

Use low-to-high base-four digit lists. Write the first complementary word as C=sum f_r 4^r, c=1+12C (initial d=18c), and let w_r=1+(r mod 2). Define N=sum w_r f_r, N_>r=sum_{k>r}w_k f_k, and

    A=sum f_r 4^r (36r + k_r + 12N_>r),  k_even=20, k_odd=46,
    Q=N+A.

At the first small-U midpoint, a=Uc(q) and Y0=Vc(q)-216*16^m satisfy

    Y0=72m+54c+42-12N,
    3a=72cm+54c^2+54-12Q.

If the second separated excursion resonates then a=18+54B, where B=sum b_r 4^r with b_r in {0,1}. In the unresolved second branch B=1 mod 4. Define M=sum w_r b_r, M_>r analogously, and

    P=sum b_r 4^r (18r+l_r-12M_>r), l_even=21, l_odd=45,
    G=36m+18c+23-4N.

At its actual endpoint p, with third deviation delta=p.2-p.1-12 and rank error z=Vc(p)-216*16^m, the exact relations are

    27B=12cm+9c^2-2Q,
    z=3G+12M,
    delta=(3B+1)G+4M-3-P,
    delta=0 mod 8.

Here the second power factor is 2^K, with K+2I=4m+3, I the padded second word length. Q=0 mod 3 and Q=N mod 4. Thus the integer scale condition is equivalent to B=((9c^2-2Q)/3)*9^(-1) mod 4c, with the scale determined by the first equality. In particular N is odd when B=1 mod 4.

Let P'=P+12MB=sum b_r 4^r(18r+l_r+12M_<=r), and L=-9c^2+6Q+c(23-4N+4M). Then

    F(B)=(3B+1)(81B+L)-75c-cP'=c(delta-72).

The third separated excursion has a true phase, with lead-zero forcing two final zero ordinary digits and delta=72+216D for a base-four 0/1 word D. Thus any such third obstruction must satisfy

    F(B)=216cD.

All scale and padding variables have been eliminated from this equation.

## Lossless low-digit pruning

Fix total M. Given a low prefix B with accumulated weighted count n, append a one at position r. The exact difference in F is

    4^r [486B+81+3L-c(18r+l_r+12(n+w_r))] + 243*16^r.

The bracket is 2(N-r) mod 4. Therefore any suffix beyond prefix length p changes F by a multiple of 8*4^(p-1), and

    ((F_prefix/8) * inverse(27c,4^(p-1))) mod 4^(p-1)

must consist only of base-four 0/1 digits. No probabilistic argument is used in this pruning.

## Uniform third-excursion return

After J low cycles at the double endpoint the exact third coordinate errors are x=2(z/3)-6+48J, y=z+72J, with defect -18. For m=4s+t, 0<=t<4, s>=6, choose J=3s+t. When 6<=delta<=16^s, delta=0 mod8, 0<=z<=16^s and the true phase holds, all cycle and separation inequalities follow from the scalar bounds. In particular the error budget is at most 4*16^s and the amplified cap plus margin is at most 187500*400^s+39<4096^s<=16^J. The intended uniform return bound is 8m+28 accelerator steps if the third Cantor equation has no solution for delta.

The pure arithmetic envelope gives 6<=delta<=512*c*m^2 and 0<=z<=315m under c<=m and I<=2m+1 (or the exact K+2I relation). Also 512m^3<=16^floor(m/4) for m>=24. This discharges the uniform third budget for actual double-resonance traces satisfying c<=m, m>=24.

## Evidence and files

- [BB429DoubleResonance.lean](BB429DoubleResonance.lean): exact lower-error fold identities, elimination, mod-eight deviation.
- [BB429DoubleResonanceSource.lean](BB429DoubleResonanceSource.lean): exact original accelerator phase-trace bridge, including full endpoint z and delta.
- [BB429TripleFilter.lean](BB429TripleFilter.lean): prefix_necessary and no_third_of_prefix.
- [BB429TripleReturn.lean](BB429TripleReturn.lean): return_nonresonant_mod8 and third_return_of_prefix.
- [BB429ThirdCycle.lean](BB429ThirdCycle.lean): exact third-cycle coordinates and double_endpoint_return / double_endpoint_return_of_prefix.
- [BB429ThirdLarge.lean](BB429ThirdLarge.lean), [BB429DoubleBounds.lean](BB429DoubleBounds.lean), [BB429DoubleEndpoint.lean](BB429DoubleEndpoint.lean): uniform budget, polynomial error envelope and final source composition.

The original dependency CI [46276996246](https://github.com/FlareZ123/bb6/actions/runs/46276996246) passed through TripleReturn, with standard Lean axiom profiles and no admitted facts. Expanded CI [46278177140](https://github.com/FlareZ123/bb6/actions/runs/46278177140) checked the full exact source endpoint theorem, all prefix theorems, ThirdCycle and third_large_budget, then failed on a sum-associativity mismatch in the uniform return wrapper. The mismatch was patched; final expanded CI status is tracked separately. The pure DoubleBounds module passed local Lean 4.36.0-rc2; do not infer acceptance of the integrated DoubleEndpoint wrapper from that.

## Reproducible finite experiment

[triple_resonance_search.py](triple_resonance_search.py) enumerates second words of specified maximum length for specified first masks (binary mask encodes the positions of 1 in C). Fix total M, apply the lossless prefix filter, then exact congruence, scale and full third-word test.

    python triple_resonance_search.py --first-masks 1 3 9 11 23 31 33 41 43 63 --max-length 64 --min-scale 24

Local output, 2026-11-29:

| First mask | Search nodes | Full survivors of prefix + scale checks | Third hits |
|---:|---:|---:|---:|
|1|653836|37|0|
|3|672225|13|0|
|9|574547|0|0|
|11|475482|0|0|
|23|627888|0|0|
|31|611002|0|0|
|33|652008|0|0|
|41|581998|0|0|
|43|622029|0|0|
|63|540939|0|0|

The finite experiment is exact arithmetic, not a kernel-certified exhaustive unbounded exclusion. It covers only the named first words and second lengths at most 64. A survivor is not necessarily source-reachable.

## High-digit exclusion: six unbounded arithmetic families

[BB429LeadingGap.lean](BB429LeadingGap.lean) was checked locally in Lean 4.36.0-rc2 with only standard axioms. Every Cantor word below 4^n has three times its value below 4^n, including arbitrary zero padding. Put A=4^k, H=4^ell, J=4^(2ell-k-2), where k and ell are the highest nonzero positions of C and B. When C begins with 10 (or is C=1), 12A<=c<=53A/4; H<=B<=4H/3. If 99*243*B²<=100F<=101*243*B², the theorem leading_gap_no_third proves that a hypothetical D=F/(216c) would obey 4J/3<D<4J, contradicting the Cantor gap. This is valid for every length satisfying 2ell>=k+2.

The checked leading_gap_error_budget proves the needed relative error whenever |L|<=Lmax, 0<=P'<=S*B, B>=1 and 100(81+4Lmax+75c+cS)<=243B. For fixed first C, take the following explicit bounds from the digit definitions:

    Lmax=9c²+6Q+c(23+4N+8(ell+1))
    S=42ell+69
    T(ell)=100(81+4Lmax+75c+cS).

Indeed M<=2(ell+1), the nonnegative second digit cost is <=18ell+45+12M, and Q,N>=0. Since T is positive affine in ell, if 243*4^ell>=T(ell) and T(ell+1)-T(ell)<=3T(ell), induction shows the budget at every larger ell. Thus every fixed leading-10 first word admits a finite cutoff. The kernel-checked generic gap and budget are separate from these digit-bound substitutions and the finite enumeration.

For the following six first words, evaluating this budget and completing the finite exact search below the cutoff excludes the third Cantor equation **at every second-word length**, under B=1 mod4 and the positive integer scale condition m>=1. This is a paper/computational corollary, not a formally packaged finite enumeration.

| Mask | c | N | Q | cutoff ell | 243*4^ell | T(ell) | Short-search survivors |
|---:|---:|---:|---:|---:|---:|---:|---:|
|1|13|1|21|7|3981312|1709500|0|
|9|781|3|9903|12|4076863488|2313667300|0|
|11|829|5|10353|12|4076863488|2601387300|0|
|33|12301|3|231471|16|1043677052928|547133252100|0|
|41|13069|5|242889|16|1043677052928|617460652100|0|
|43|13117|7|243435|16|1043677052928|622036231300|0|

The complete cutoff-plus-search driver is [leading_gap_search.py](leading_gap_search.py); run `python leading_gap_search.py 1 9 11 33 41 43`. Reproduce each short search with triple_resonance_search.py --first-masks MASK --max-length CUTOFF --min-scale 1. For all six rows 2ell>=k+2 and T's slope=7400c<=3T(ell); all remaining longer words are excluded by the gap, not by extrapolating finite evidence. The short-search survivors column counts prefix and scale checks before the final Cantor test. This gives a finite decision procedure for any fixed leading-10 C, with the unbounded high-length sector proved away. It does not handle arbitrary leading-11 first words or give authentic-root closure.

## Next

Prove exclusion of F(B)=216cD without a word-length cap, or characterize its solutions and subsequent return. Leading Cantor gaps give a potential complementary high-digit filter to the rigorous low-digit sieve. The authentic root must still be shown to re-enter a closed family; even the uniform return theorem alone does not establish this. Preserve this work as an intermediate result rather than promote it to a resolved holdout.
