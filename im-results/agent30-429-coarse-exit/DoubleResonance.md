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

The original dependency CI [46276996246](https://github.com/FlareZ123/bb6/actions/runs/46276996246) passed through TripleReturn, with standard Lean axiom profiles and no admitted facts. Expanded CI [46278177140](https://github.com/FlareZ123/bb6/actions/runs/46278177140) checked the full exact source endpoint theorem, all prefix theorems, ThirdCycle and third_large_budget, then failed on a sum-associativity mismatch in the uniform return wrapper. The subsequent expanded run [46278572880](https://github.com/FlareZ123/bb6/actions/runs/46278572880) failed at ThirdLarge.lean:146 because unqualified add_assoc is unavailable. The pure DoubleBounds module passed local Lean 4.36.0-rc2; do not infer acceptance of the integrated DoubleEndpoint wrapper from that.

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

## General high-prefix separation: 31 further unbounded arithmetic exclusions

The leading-10 scalar gap is a special case of a more powerful two-word interval cover. Write A=4^k, H=4^ell, J=4^(2ell-k-2), x=B/H, y=D/J. Under the previous 1% relative error bound and 12A<=c<=17A, the candidate D has leading power J. Thus both x and y have leading 1 and remaining base-four digits in {0,1}. A prefix p with t=4^d gives the closed interval [p/t,(3p+1)/(3t)]. The normalized leading equation is 18A*x²-c*y=0, with perturbation at most 8AE/(81H) when |F-243B²|<=EB and B<=4H/3. Here E=T(ell)/100 from the previous section.

For each pair (p,q) at depth d, the exact lower and upper bounds of 9t²(18A*x²-c*y) are

    lo = 162*A*p² - 3*c*t*(3*q+1)
    hi = 18*A*(3*p+1)² - 9*c*t*q.

If lo>0 or hi<0, the entire rectangle is separated from zero by at least max(lo,-hi)/(9t²). Otherwise split each prefix into its two children. A finite empty frontier certifies a common positive rational gap g/h; every longer second and third word is excluded once 8AEh<81Hg and the two leading exponents accommodate the cover depth. E is positive affine in ell, so the checked cutoff inequality persists under ell→ell+1 when E(ell+1)-E(ell)<=3E(ell). The relative-error inequality persists by the same argument.

[BB429PrefixSeparation.lean](BB429PrefixSeparation.lean) is a standalone generic proof checked locally with Lean 4.36.0-rc2 (standard axioms only). The theorems positive_rectangle, negative_rectangle, separated_sound, positive_repr, third_leading_bounds and all_words_no_third prove the arithmetic, the recursive finite cover, normalization including arbitrary zero padding, and its unbounded exclusion consequence. The source-specific substitution of the exact numList, concrete cover roster and the finite short-length search are not yet formally composed.

[prefix_gap_search.py](prefix_gap_search.py) combines exact rational prefix separation with the existing lossless low-prefix search. For the following 31 leading-11 masks with odd weighted N and k<=6, all second lengths and positive integer scales are excluded (B=1 mod4). No third hits occurred below the respective cutoff; mask 3 has 14 low-prefix/scale survivors, all fail the final exact Cantor test. Every other row has zero survivors. Reproduce with:

    python prefix_gap_search.py 3 6 12 14 24 26 29 31 48 50 53 55 56 58 61 63 96 98 101 103 104 106 109 111 113 115 116 118 121 123 124 126 --max-depth 256

| First mask | Cover depth | Cutoff ell |
|---:|---:|---:|
|3|60|68|
|6|2|11|
|12|2|15|
|14|5|16|
|24|9|23|
|26|2|15|
|29|4|17|
|31|4|18|
|48|9|25|
|50|2|17|
|53|2|17|
|55|6|21|
|58|4|19|
|61|32|48|
|63|10|26|
|96|9|27|
|98|2|21|
|101|2|19|
|103|2|19|
|104|2|19|
|106|2|19|
|109|2|21|
|111|9|26|
|113|37|55|
|115|5|22|
|116|4|21|
|118|49|67|
|121|11|28|
|123|5|22|
|124|4|21|
|126|68|85|

Mask 56 remains inconclusive at depth 256 (9893 rectangles examined), so no claim is made for its unrestricted lengths. These are exact-arithmetic/paper corollaries of the generic theorem and finite search, not a complete source-checked #429 decision. The gap cover concerns a third prepared resonance, and the authentic blank-root orbit still needs a closed invariant.

## Next

Connect the kernel-checked high-prefix checker to numList, prove the explicit cutoff and certify the finite remainder; then investigate persistent overlapping cylinders (especially mask 56) and source-root re-entry. The authentic root must still be shown to re-enter a closed family. Preserve this work as an intermediate result rather than promote it to a resolved holdout.
