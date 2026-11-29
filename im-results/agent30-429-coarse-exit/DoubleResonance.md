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

## General high-prefix separation and complete fixed-mask roster (2026-11-29)

Write A=4^k, H=4^ell, J=4^(2ell-k-2), x=B/H, y=D/J. Under the preceding 1% relative error bound and 12A<=c<=17A, the candidate D has leading power J. The normalized leading equation is 18A*x²-c*y=0, with perturbation at most 8AE/(81H) when |F-243B²|<=EB. For each pair (p,q) at depth d with t=4^d, the Cantor cylinders have lower endpoints p/t,q/t and upper endpoints (3p+1)/(3t),(3q+1)/(3t). The cleared bounds on 9t²(18A*x²-c*y) are

    lo = 162*A*p² - 3*c*t*(3*q+1)
    hi = 18*A*(3*p+1)² - 9*c*t*q.

If lo>0 or hi<0, the rectangle is separated; otherwise split both prefixes. A finite empty frontier certifies a positive gap g/h. Exclusion follows when 8AEh<81Hg and both significant exponents accommodate the cover depth.

- [BB429PrefixSeparation.lean](BB429PrefixSeparation.lean): kernel-checked generic rectangle and arbitrary-length cover soundness.
- [BB429PrefixSeparationSource.lean](BB429PrefixSeparationSource.lean): exact numList error, propagation of cutoff inequalities, arbitrary padding.
- [BB429PrefixFrontier.lean](BB429PrefixFrontier.lean): breadth-first frontier checker.
- [BB429FiniteScan.lean](BB429FiniteScan.lean): generic sound finite prefix/scale/third-word checker, linked to prefix_necessary.

[fixed_roster.csv](fixed_roster.csv) gives the exact-arithmetic all-length exclusion of **all 64 odd-weight first masks 1..127**, under B=1 mod4 and m>=1. This supersedes the previous 31-mask result and the depth-256 inconclusive mask 56. The latter separates at depth 378, with cutoff ell=394; its finite complement visits 9,686,906 nodes. Total across all masks: 9,981,750 nodes, 14 prefix/scale survivors (all mask 3), zero third-Cantor hits. Even-weight first masks are excluded by the scale parity condition.

Reproduce:

    python verify_fixed_roster.py
    python verify_fixed_roster.py --lean > /tmp/EvalMasks.lean
    LEAN_PATH=. lean /tmp/EvalMasks.lean

The latter requires compiled Lean dependencies. All 64 finite checker evaluations independently returned true locally. This is computational evidence with a kernel-proved checker; not every large concrete evaluation is kernel-reduced. A direct kernel decide for mask 1 succeeded; the larger concrete reductions tested were impractical. High certificates are exact rational arithmetic; use the generic soundness theorem to turn individual reduced certificates into Lean corollaries. The complete roster is not an unconditional raw-machine nonhalting certificate.

## Uniform first-prefix families (kernel checked)

[BB429PrefixRange.lean](BB429PrefixRange.lean) generalizes the rectangle checker to all c/A in an interval. If the first normalized prefix is p at depth f, T=4^f, then c/A lies in [12p/T,(12p+4)/T], including the additive 1 in c=1+12C. One accepted range certificate separates every first-word continuation, at every first-word length. [BB429RangeCutoff.lean](BB429RangeCutoff.lean) proves

    E(c,N,Q,2k+b) <= (22000+1300b)*A².

Thus one b suffices for every k whenever b>=max(n,2), the relative-error bound 100(22000+1300b)<=243*4^b holds, and 8(22000+1300b)*T*h<81*4^b*g. This excludes the third equation for B>=4^(2k+b), including every larger B by the propagated cutoff.

[BB429RangeRoster.lean](BB429RangeRoster.lean) contains 21 pairwise-disjoint prefix families, covering 827/1024 depth-ten continuations (counting ten digits after the leading one). The roster theorem rangeRoster_valid is kernel-reduced and axiom-free. The actual physical scale equation forces B>=4^(2k+b) when m>=4^b*A, so [BB429RangeReturn.lean](BB429RangeReturn.lean) gives actual_double_range_return: under the exact double-resonance trace hypotheses and a matching roster prefix with this scale ratio, a positive section return occurs within 8m+28 accelerator steps. There is no third-equation hypothesis left. Offsets b are 7..17. This is an infinite family of source-level conditional return theorems, not an invariant of the whole blank-origin orbit.

The preceding source wrapper actual_double_large_return passed full original-source CI [46281819886](https://github.com/FlareZ123/bb6/actions/runs/46281819886). All newly added generic and range modules compiled against the original dependency chain in [46285312588](https://github.com/FlareZ123/bb6/actions/runs/46285312588), including actual_double_range_return with only propext, Classical.choice, Quot.sound. That run's exit failure was a grep expecting the words "depends on axioms" for the axiom-free roster theorem. The workflow check was repaired; full original-source CI [46285764332](https://github.com/FlareZ123/bb6/actions/runs/46285764332) passed, including the corrected error theorem.

## Sharper quadratic for comparable scales (source-checked certificates)

[BB429CorrectedQuadratic.lean](BB429CorrectedQuadratic.lean) proves that, when B>=c, the main numerator should retain the substantial correction -27c²B:

    correctedMain = 243 B² - 27 c² B
    E' = 81 + 24Q + c*(277+16N+74ell)
    |F-correctedMain| <= E' B
    E' <= (3500k+1300ell+8800)*A.

For ell=2k+b, H=A²R, R=4^b, c/A=z, the normalized equation becomes G=18x²-2z²x/R-z*y. The residual perturbation is at most 8E'/(81H), tending to zero with k for fixed b. For b>=3 and z<=17 the function is increasing in x>=1 and decreasing in z,y. For z in [L/T,U/T], the exact interval endpoints times 9t²T²R are

    lo = 162T²R p² - 18U² t p - 3UTR t(3q+1)
    hi = 18T²R(3p+1)² - 6L² t(3p+1) - 9LTR t q.

The candidate leading exponent J remains valid for sufficiently large k: the corrected main is at least (1-289/(9R))*243B², hence for R>=64 and 100E'<=243H the numerator lies between 0.4*243B² and 1.01*243B². With 12A<=c<=17A and H<=B<=4H/3, this implies J/3<D<4J. The Cantor gap then forces J<=D<=4J/3. [BB429CorrectedRectangle.lean](BB429CorrectedRectangle.lean) proves exact corrected-polynomial rectangle extrema using a common integer denominator; [BB429CorrectedLeading.lean](BB429CorrectedLeading.lean) proves the third leading bound J<3D and D<4J and then the exact exponent uniqueness for Cantor words. Both passed local Lean 4.36.0-rc2 with standard axioms. The interval extrema and leading exponent now compose with [BB429CorrectedCover.lean](BB429CorrectedCover.lean), whose correctedSeparated_sound proves finite-cover exclusion for every compatible pair of Cantor words, and [BB429CorrectedRange.lean](BB429CorrectedRange.lean), whose correctedCert_no_third directly excludes the original numList equation for all first exponents above the certified cutoff.

[corrected_range_search.py](corrected_range_search.py) reproduces exploratory rational covers at first-prefix depth <=10 and rectangle depth <=12. Counts of separated first-prefix families and covered depth-ten cylinders: b=3: 73/308; b=4: 40/403; b=5: 32/646; b=6: 22/723; b=7: 25/763; b=8: 27/766 (family count / covered count). These cover positive gaps of the corrected leading equation. The driver now computes explicit per-cylinder thresholds k0 satisfying both prefix-depth constraints and the two numeric error bounds; maxima across b=3..8 are 17,15,13,12,12,10. [BB429CorrectedThreshold.lean](BB429CorrectedThreshold.lean) proves propagation of these inequalities to all k>=k0 (local kernel check, standard axioms). [BB429CorrectedRoster.lean](BB429CorrectedRoster.lean) contains all 219 certificates, with all six roster validity theorems proved by ordinary kernel decide, no axioms. [BB429CorrectedScale.lean](BB429CorrectedScale.lean) derives c≤m and m≥24 directly from the physical scale equation when b≥4 and k≥1. [BB429CorrectedReturn.lean](BB429CorrectedReturn.lean) composes the arithmetic exclusion with actual_double_large_return, giving a positive section return within 8m+28 accelerator transitions. Full original-source CI [46288133771](https://github.com/FlareZ123/bb6/actions/runs/46288133771) succeeded, including all corrected modules and source return; the workflow rejects sorryAx, native_decide and Lean.ofReduceBool. No blank-root closure is claimed. A uniform three-variable search with completely unrestricted first prefixes did not finish at depth 16, leaving 30,576 rectangles; this finite result neither proves an intersection nor excludes the possibility of a deeper finite cover.

## Exact comparable offset and wide-scale return

[BB429ComparableOffset.lean](BB429ComparableOffset.lean) proves that every physical scale equation with C nonzero and m≥0 has B≥4^(2k+3). If c≤m, then B≥4^(2k+4). Indeed 0≤Q≤142A², c≥12A, and therefore 27B≥1012A² (or ≥2740A² if c≤m). The Cantor gap below 64A² (or 256A²) contradicts this bound. Together with corrected_scale_large, for k≥1 the old c≤m regime is exactly the offset≥4 sector. Offset 3 is the first possible comparable case and requires a different endpoint budget.

[BB429DoubleWideBounds.lean](BB429DoubleWideBounds.lean) removes c≤m from the double-error envelope: writing L=m+c, delta≤512cL² and z≤315L, with delta≥6 and z≥0. For m≥64 and c≤16^floor(m/16), both bounds are at most 16^floor(m/4). The simple uniform sufficient condition m≥16k+32 follows from c≤17*4^k. These pure arithmetic modules passed local Lean with only standard axioms. [BB429DoubleWideEndpoint.lean](BB429DoubleWideEndpoint.lean) substitutes the wide budget in the existing exact-source return proof; [BB429CorrectedWideReturn.lean](BB429CorrectedWideReturn.lean) then applies any corrected certificate (including b=3) at m≥64, m≥16k+32, with the same 8m+28 bound. The new integrated source workflow has been dispatched; full source acceptance pending at this checkpoint.

## Next

Develop a uniform cover for all offsets b beyond a prefix-specific cutoff, reduce the finite remaining first-prefix frontier using exact arithmetic, and connect the safe section return to a forward-invariant genuine blank-origin family. The source return theorems do not prove that any reachable first word belongs to a roster or that the next section lies in a closed family. Prepared-state halts exist; unrestricted closure of all sections is impossible. Keep intermediate until genuine root resolution; no holdout retirement or BB(6) bound follows.
