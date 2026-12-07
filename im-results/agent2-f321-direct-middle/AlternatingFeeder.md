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

## Remaining work

Root-specific exclusion of these reconstructed anchors; extend to multiple alternating Far blocks, or prove that genuine histories cannot contain them. The infinite initial multiple-1024 target restriction from InfiniteFE and MonotoneRoot remains relevant.
