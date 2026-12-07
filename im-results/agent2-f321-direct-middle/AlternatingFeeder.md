# Alternating High–Far–High feeder

## Scope

This extends the monotone feeder and Agent31's single-Far trailing-High calculation to arbitrary positive Far-block length. It is not a decision of F321 or a global Cover.

Write the dangerous target as 7T_anchor+168k+176=64P, m=24k+21, P=2^m. A source history H^h F^r H^b M with h,r,b>0 begins at a small shifted anchor A of phase c in {1,2}. Write u for the shifted first counter after the leading High block, W=2^h(c+3), R=4^r, z for the shifted second counter after the Far block, T=2^b, and U,V for the shifted counters immediately before Middle. Its exact balances are

    7U+42k+44=16P,
    W+6r+u=Ru+z,
    U+V=Ru+z+b,
    V=Tz, U+2<=V, V+2<3U,
    u>=2, z>=4,
    A+c+3+h=u+W.

## Uniform length bounds

The leading possibilities are exactly contained in (c,h)=(1,m),(1,m+1),(2,m), so W=CP with C in {4,8,5}. For k+1<=2^j the following are proved for every actual such feeder:

    b<=m, 2r<=m+2,
    2b<m+18+j,
    4r<m+b+2j+32,
    2r+b<m+7 (k>=1).

See AlternatingBudget.lean, FarBudget.lean, ProductBudget.lean, and the original-source bridge AlternatingSource.lean (source_alternating_full). All accepted by [full source closure 47747666698](https://github.com/FlareZ123/bb6/actions/runs/47747666698).

The two individual bounds use opposite elimination identities and small-remainder cancellation. For q=R-1, l=42k+44+7b, Q=7RC-16q, the first identity is

    7z+l+T(7qz)=QP+R(l+42r).

If the trailing High scale is too large, dyadic cancellation gives 3 | QP, impossible. The other identity is

    7TRu+l=(16+7C(T-1))P+(T-1)(7u+42r).

When the Far scale is too large, cancellation gives 7 | 16P, impossible. For the combined bound assume RT>=128P. If R divides T then R divides 7z+l, but 0<7z+l<R. Otherwise T<=R and comparison of residues modulo the common dyadic divisor of R and P forces W=Ru and z=u+6r. The remaining balance contradicts the possible dyadic ratios T/R.

## Exact inverse

AlternatingInverse.lean proves candidate_source_iff, without assuming the target is dangerous. For fixed target T_anchor, c,h,r,b, put U=T_anchor/4 and D=1+2^b(4^r-1). The only possible u,z,A are

    N=U+(2^b-1)(W+6r),
    u=(N-b)/D,
    z=W+6r-(4^r-1)u,
    A=u+W-(c+3+h).

The decidable candidate predicate checks every guard and exact balance, including divisions and phase. Full source closure: [47748187548](https://github.com/FlareZ123/bb6/actions/runs/47748187548). With the uniform bounds, this gives O(k^2) length choices and one reconstructed predecessor per choice (three leading labels). This is an exact structural reduction, not a proof that those predecessors are unreachable.

## Authentic-root cuts

AlternatingLow.lean proves the denominator-free balance 7A+L=16P+7Tz, where L=42k+44+7(c+3+h+6r+b). Thus A>=P and 2^b divides 7A+L. AlternatingResidue.lean recovers a window of any width p<=m by using the odd inverse denominator D: set K=7D(c+3+h)+42k+44+7b+42r. If (D*l+42r*2^b) mod 2^p = K mod 2^p, then 2^p divides 7A+l. This allows inexpensive virtual windows even when b is small. AlternatingRoot.lean proves alternating_root_cut and alternating_root_excluded using authentic Root, existing Far/Equal virtual rejection, and the impossibility of Middle when l is not divisible by four. Accepted [47750430438](https://github.com/FlareZ123/bb6/actions/runs/47750430438).

### One trailing High: logarithmic search

OneTailRoot.lean proves c=1, h=m, A mod 8=0, r mod 4=(k+2) mod 4 for every authentic H^h F^r H M. No bounded experiment or unproved density assertion. Accepted [47750700351](https://github.com/FlareZ123/bb6/actions/runs/47750700351).

For this label D=2^(2r+1)-1. Set q=2r+1 and s=m mod q. The exact inverse implies (44*2^s+42r) mod D = (42k+51) mod D. If B=2^(q-6)>42k+42r+80, write 44*2^s+42r=42k+51+D*v, with 1<=v<=22. If s<q-6, the left side is less than D, impossible. Otherwise B divides both dyadic terms, so comparison of low parts forces 42r+v=42k+51, hence v=9 and 44*2^s=9*2^q, impossible mod 3. Therefore 2^(2r+1)<=64*(42k+42r+80), and the previous linear bound yields 2r+1<=16+j whenever k+1<=2^j. MersenneTail.lean and MersenneRoot.lean: [47751376721](https://github.com/FlareZ123/bb6/actions/runs/47751376721) accepted. This replaces the linear Far-length search by logarithmically many lengths in one residue class, for all k and r.

### Other tail lengths

AlternatingPhaseRoot.lean: [source closure 47751630279](https://github.com/FlareZ123/bb6/actions/runs/47751630279) accepted. For b>=3 and L=anchorLow, genuine root histories satisfy one of:
- c=1,h=m,b odd, and either L mod8=0 or (L mod4=2 and b mod6=5);
- c=1,h=m+1,b even, and either L mod8=0 or (L mod4=2 and b mod6=4);
- c=2,h=m,b even,L mod4=0.
For b=2, TwoTailRoot.lean is source-accepted [47751977947](https://github.com/FlareZ123/bb6/actions/runs/47751977947): c=1,h=m+1,A mod8=0,k+r divisible by4, or c=2,h=m,A mod4=0,k+r even. First attempt failed only on a shifted-coordinate equality; correction 46bf68da2504ba15ec73d2733c4e1944aeff318a. The corrected run succeeded. These are necessary cuts, not an assertion that surviving classes are empty.

### General trailing High length: exact separation and quadratic window

Let q=b+2r, a=2^b-1, D=2^q-a, m=24k+21, t=floor(m/q), s=m mod q, L=42k+44+7b, and K=(16+7Ca)a^t. From the exact inverse, (K*2^s+42ra) mod D = L mod D. The new [SeparatedModulus.lean](SeparatedModulus.lean) is a generic radix separation theorem; [GeneralTailArithmetic.lean](GeneralTailArithmetic.lean) applies it with E=6+b(t+1), d=b+max(j+9,E)+1, k+1<=2^j. If q>=d+E+2, then one of the following exact equations holds:

    K*2^s+42ra=L,
    K*2^s=2^q*v and a*(42r+v)=L for some v.

Indeed K<2^E, 42ra+aK<2^d, L<2^d, and K*2^d+42ra<D. If s<=d the reduced numerator is below D; otherwise compare the low parts modulo 2^d using the quotient v<=K. In the first branch t=0 would make 2^s=2^m>L, impossible; hence a divides L in either branch. Consequently every exact guarded feeder satisfies the alternative

    (2^b-1) divides (42k+44+7b), or
    q^2 < 2bm+(3b+15)q, or
    q^2 < bm+(2b+j+18)q.

The quadratic alternatives follow by clearing t<=m/q in the short-q region. For b=2 the divisibility branch is impossible (42k+58 is 1 mod3), giving q^2<4m+21q or q^2<2m+(j+22)q, i.e. r=O(sqrt(k)+log k) uniformly, rather than O(k). More generally, if b is divisible by 3 then 7 divides 2^b-1 but not L; if b is even and b is not 1 mod3, 3 divides 2^b-1 but not L. The large-q exceptional branch can occur only for logarithmically small b, because a<=L<256(k+1).

All seven exported arithmetic declarations in the two new arithmetic modules compile locally on Lean 4.36.0-rc2 with only propext and Quot.sound. [GeneralTailSource.lean](GeneralTailSource.lean) supplies the exact source seam, locally typechecked against the matching interface declarations only; the full original-source closure passed in [run 47754609384](https://github.com/FlareZ123/bb6/actions/runs/47754609384). This proves an all-parameter arithmetic restriction, not the exclusion of every feeder or a decision of the original machine.


### Complementary signed folding for arbitrary Far length

Write Q=4^r-1, H=(7C-16)Q+7C and L0=Q(L+42r)+42r. The exact inverse congruence implies

    Q*2^b+1 divides H*2^m+L0.

This follows from the complementary identity Q*N+(H*P+L0)=(Q*2^b+1)(7C*P+42r)+Q*L with N=(16+7C(2^b-1))*P+42r(2^b-1). In particular H≤60Q, H is nonzero modulo 3, and L0 is zero modulo 3. Generalizing Agent31's one-Far signed fold, with t=floor(m/b), s=m mod b, the modulus divides (-1)^t H*2^s+Q^t L0, a nonzero signed integer. If s+6≤b its magnitude bounds the modulus directly; otherwise multiply the original congruence by 2^(b-s) and fold t+1 times. This gives

    2^b ≤ 60+32*Q^floor(m/b)*L0,
    b^2 < 2rm+(2r+j+17)b.

The second inequality uses L0≤2048Q(k+1), Q≤2^(2r), and k+1≤2^j. For fixed r, b=O(sqrt(k)+log k); no assumption that r=1 is made. [DualFold.lean](DualFold.lean) and [DualTailArithmetic.lean](DualTailArithmetic.lean) are kernel-checked locally with only propext, Classical.choice and Quot.sound. [DualTailSource.lean](DualTailSource.lean) bridges to the exact guarded relation; full source closure passed in [47756057276](https://github.com/FlareZ123/bb6/actions/runs/47756057276). Together with the preceding window, both axes of the two-run inverse problem now have rigorous sublinear restrictions for fixed opposite run length (subject to the specified divisibility alternative on the Far-length side). Neither window proves the absence of all feeders.


### Exact long-region candidates and leading-scale guard cuts

For b≥2, the separated low branch gives t=floor(m/q)>0, t<j+8, s=m mod q<j+8, and m=qt+s. In the high branch K=(16+7Ca)a^t is not divisible by 16, because a is odd and C is 4, 5 or 8. Therefore delta=q-s is between 1 and 3. Since K=2^delta v with v≤L, t<j+11 and m+delta=q(t+1). Both branches require b≤j+8 from a|L. Thus the entire long region is covered by O((log k)^3) length choices: enumerate b,t,s and q=(m-s)/t, or b,t,delta and q=(m+delta)/(t+1), retaining integral q>b of matching parity. The small exact split equations can be checked without constructing the giant 2^m. [LongTailCandidates.lean](LongTailCandidates.lean) is locally kernel-checked (propext, Quot.sound); source bridge in [LongTailSource.lean](LongTailSource.lean) accepted [47757245363](https://github.com/FlareZ123/bb6/actions/runs/47757245363).

The actual Middle guards strengthen the leading scale classification dramatically. For W=4P, r≥2 implies 16u≤4^r u, so 15u≤4P+6r. The lower Middle guard gives 2U+2≤4P+u+6r+b. Combining these with the target equality and the linear b,r bounds contradicts the exponential scale P. Hence r=1. Conversely W=8P and r=1 would imply 3u+z=8P+6, V≥2z, U+V=8P+u+6+b and V+2<3U. These contradict 7U+42k+44=16P. Hence r≥2. [LeadingFarPartition.lean](LeadingFarPartition.lean) proves both arithmetic facts and the source bridge; full source closure passed in the same run. In particular every authentic odd b has c=1, h=m, r=1, by the already accepted phase cuts. With b=1, this forces k=3 mod4, replacing the earlier logarithmic Far search by a single length. The remaining even-tail families are C=5 with arbitrary positive r and C=8 with r≥2.


### Authentic-root exclusion of the entire separated long region

The exceptional divisibility branch is now eliminated for authentic roots, not merely compressed. Odd b forces r=1, so q=b+2 is strictly below the long-region threshold. For even b, the divisibility 2^b-1 | L forces b=4 mod6, hence a=2^b-1=1 mod7. Thus K=2 mod7 and L=2 mod7. In the high split, K=2^delta v with 1≤delta≤3; a(42r+v)=L gives v=2 mod7 and v even. Consequently delta=3, so 16 divides K, contradiction. In the low split, s is odd (m odd, q even); s=1 is impossible mod7, hence s≥3. The equation K2^s+42ra=L then gives L+42r=0 mod8. Both authentic even-tail leading labels have c+3+h=24k+26. The exact anchor balance therefore forces A=6 mod8. Phase two requires A=0 mod4. In phase one, A=6 mod8 would require an Equal predecessor b0=(A-6)/2 divisible by four; for b0>1, Root(b0,b0) has no possible last step: High outputs odd second, Far outputs first 2 mod4, all resets output second 1 or 2. Thus no authentic anchor with this residue exists.

The four arithmetic declarations in [EvenLongObstruction.lean](EvenLongObstruction.lean) are kernel-checked locally with only propext and Quot.sound. [RootTailWindows.lean](RootTailWindows.lean) supplies the full source/root bridge, accepted [47758966494](https://github.com/FlareZ123/bb6/actions/runs/47758966494). In particular every authentic H^h F^r H^b M feeder satisfies the two simultaneous quadratic windows without the previous divisibility exception:

    q^2 < 2bm+(3b+15)q  or  q^2 < bm+(2b+j+18)q,
    b^2 < 2rm+(2r+j+17)b.

The earlier O(log^3 k) long-region list remains applicable to prepared feeders; authentic feeders have no such long candidates. This is a uniform elimination of an infinite family, not yet a full exclusion of the alternating epoch or a decision of F321.

### Full-width valuation tests on the authentic predecessor

An even nontrivial diagonal (a,a) must have been produced by Far, and a+2=4^n*v with n>=1 and v odd, using the entire forced Far run. A phase-one anchor A=2 mod4 has an Equal parent a=(A-6)/2, so A-2=2*4^n*v. A phase-two anchor has A=4^n*v, n>=1. These exact valuations are stronger than mod8 signatures.

For any odd-denominator window p<=m obtained by AlternatingResidue, 2^p divides 7A+L. If phase two and v2(L)<p then v2(L) must be positive even. If phase one and L=2 mod4, then 2^p divides 7(A-2)+(L+14); if v2(L+14)<p it must be odd and at least three. Unlike tests restricted to the trailing High length b, these tests can look all the way to m. ExactTwo.lean checks the elementary dyadic valuation transfer locally; RootValuationWindows.lean supplies source lemmas, accepted [47760978611](https://github.com/FlareZ123/bb6/actions/runs/47760978611).

For b=r=1, c=1,h=m, the original exact equations yield 49u+42k+9=44P and 49A+1218k+1234=240P. Since P=1+7k mod49, k=3 mod7. Together with k=3 mod4 this gives k=3 mod28, leaving a single arithmetic progression, not just a necessary mod4 condition.

### Beyond one Far run: arbitrary packet leading partition

Using Agent31's literal guarded Packets relation, let j be the total number of Far letters in any interior suffix following the initial High block; every following High block has length <=m, so rank increases by at most (m+6)j. At W<=4P, a second consecutive Far after the first implies 15(a+2)<=W+6 and therefore initial shifted sum X0<= (64P+6)/15. A Middle target requires 7X>=32P-84k-74; hence P<4(m+6)j. Thus at low scale, if j>=2 and 4(m+6)j<=P, a High must follow the first Far. At W>=8P a High after the first Far would imply 7X0>=8W+7>=64P+7, impossible under the final Middle rank cap 7X<64P. If j>=2 the first two Far letters must therefore be consecutive, regardless of j. This extends the two-run guard partition to arbitrarily alternating suffixes, and both terminal Middle phases. ArbitraryLeadingArithmetic.lean checked locally; ArbitraryLeadingPartition.lean original-source closure accepted [47760056557](https://github.com/FlareZ123/bb6/actions/runs/47760056557).

### Exact affine reconstruction for arbitrary words

For each suffix word w over H,F, the shifted coordinate transform has the form U'=pU-qV+f, V'=U+V+s-U', with p>=1, q>=0. Initial coefficients (p,q,s,f)=(1,0,0,0); append H -> (2p-1,2q+1,s+1,2f-s+1); append F -> (4p,4q,s+6,4f). These executable recurrences are kernel-checked in [WordAffine.lean](WordAffine.lean). In particular p is odd after a final H and is multiplied by four by each final F. For incoming shifted anchor X, H0=c+3+h, leading W=CP and target 7U'+42k+44=16P, the exact equation is

    7p X + (42k+44+7p H0+7f) = (16+7(p+q)C)P.

Thus for each arbitrary suffix word and leading label the candidate anchor is unique; integrality and low residues can be checked without constructing the full P. [WordAffineSource.lean](WordAffineSource.lean) proves equivalence between the new word-indexed Guarded relation and Agent31's literal SourceInterior (existential in the word), bridges the equation and uniqueness to unchanged HighBlock. Full source closure accepted [47760983927](https://github.com/FlareZ123/bb6/actions/runs/47760983927).

[WordEncoding.lean](WordEncoding.lean) proves p-1 is the literal binary encoding with H appending 0 and F appending 11, and p+q=2^weight where weight=#H+2#F. For a Far-leading suffix the bit length of p-1 is precisely weight; no leading zero ambiguity. This is kernel-checked locally. The target equation therefore needs only one word coefficient plus its offset and the weighted length; one can decode a candidate coefficient by reading 0 or 11 from the low end. These results do not bound the number of possible words or assert any candidate is reachable.

### Arbitrary-word dyadic windows, including final Far runs

[WordDyadic.lean](WordDyadic.lean) proves that every suffix word has a decomposition w=v F^t where v is empty or ends in H, so its coefficient p_v is odd. The final Far moves multiply p, q and f by B=2^(2t). For the exact target with L=42k+44 and m=24k+21, the affine equation implies B | (16*2^m-L), hence 2t<m and B | L (since 0<L<2^m). In particular **2t <= floor(log2 L)**. Dividing by B gives

    7 p_v X + K = (16+7 B(p_v+q_v)C)2^(m-2t),
    K=L/B+7 p_v H0+7 f_v.

For every n<=m-2t, the unique low residue ell in [0,2^n) solving p_v ell = K mod 2^n satisfies 2^n | 7X+ell. Unlike the two-run odd-denominator calculation, this is valid for arbitrarily many alternations and for a final Far block as well as a final High block. The loss of precision depends only logarithmically on k, not on the total word length. The executable lowInverse uses bit lifting and its existence, bounds and uniqueness are proved, not sampled. All nine exported arithmetic declarations are locally kernel-checked with Lean 4.36.0-rc2 against the byte-identical WordAffine blob d22546aaf5f94f971fe15237d082a207f1b3ce3d (standard axioms only). The original-source and authentic-root producer wrapper is the next proof obligation. No actual all-word or root exclusion is asserted.

## Remaining work

Exclude the surviving authentic predecessor classes, especially Middle-produced predecessors; eliminate the remaining short-region even-tail and one-Far odd-tail survivors, extend to multiple alternating Far blocks, or prove that genuine histories cannot contain them. The infinite initial multiple-1024 target restriction from InfiniteFE and MonotoneRoot remains relevant.
