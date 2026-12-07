# F321 separated arbitrary alternating feeders: parametric obstruction

2026-12-07, agent 2. Scope: one-hole F321, H088, dangerous non-Equal phase-one Middle entry. **No root nonreachability or Cover verdict is claimed.** This is an intermediate research result, not a BB(6) value.

## Exact reduction

Use shifted coordinates U=a+2, V=d+3. H sends (U,V) to (U−V+1,2V), F to (4U,V−3U+6). From a small root anchor (z,c) with c=1 or 2, the leading High block has length h and final V=W=2^h(c+3); its shifted total is B=z+2+c+3+h. The remaining word has shape F^r v F^g with v H-leading/H-ending and weight b>=2. Define q and f from the affine first-coordinate formula, q=0,f=0,S=0 initially; H changes (q,f,S) to (2q+1,2f−S+1,S+1), F changes it to (4q,4f,S+6). Weight b=#H+2#F. Thus q is odd, 2^b<=2q, q<2^b, −3bq<=f<=q.

Let m=24k+21, P=2^m, L0=42k+44. The final pre-Middle coordinate has 7Ufinal+L0=16P. Let G=4^g, M=m−2g, L=L0/G, n=b+2r, Y=2^n, t=M div n, s=M mod n. Terminal F can be stripped: G divides L0 and M>=3. For any necessary dyadic bound k+1<=2^j, the separated region is

    E=7+2g+b(t+1), cut=b+max(j+12,E)+1, n>=cut+E+2.

The source guards and final rank bound force r>=2 and W=C P with C=5 (c=2,h=m) or C=8 (c=1,h=m+1). For root-reachable anchors, B mod 8 is nonzero, B even, b even. Exact balance:

    7(Y−q)B=(16+7Y C G)2^M+42r q−(L+7f).

Signed separation modulo Y−q gives a small-exponent remainder equation, with no limitation on the number of alternations in v.

### g=0

Only two alternatives survive:
- C5: s=1, e=t, delta=−1, alpha=2(16+35q).
- C8: n−s=1, e=t+1, delta=1, alpha=4(2+7q).

Both have alpha*q^e+42rq=L0+7f, e>12q, e<=j+10, q^e<88(k+1), #H=4 mod6, b>=6, q>=39, 2^b<=2(j+10). Consequently k+1>2^2470. Source proof: [LongParametricSource.lean](LongParametricSource.lean), full closure [47903682369](https://github.com/FlareZ123/bb6/actions/runs/47903682369).

### g>=1

The low split is impossible, and the high split gives delta=n−s odd positive, e=t+1, 16+7CGq=2^delta*alpha, alpha even positive and not divisible by eight. This determines delta uniquely from the exact 2-valuation of 16+7CGq.

    alpha*q^e+42rq=L+7f,
    e>12Gq, e<j+7, G*q^e<L0, 2^b<=2(j+7).

The mod-three invariant gives #H=4 mod6, hence b>=4, q>=15, and k+1>2^2813. [TerminalLongSource.lean](TerminalLongSource.lean), full closure [47906371464](https://github.com/FlareZ123/bb6/actions/runs/47906371464). [TerminalLongFilters.lean](TerminalLongFilters.lean) adds the floor (full closure [47908884041](https://github.com/FlareZ123/bb6/actions/runs/47908884041), head 80bb9072).

### Unified parameterization

    m=n e+2g−delta
    14r(e−12Gq)=4G alpha q^e−7be−14g+7delta−29−28Gf.

For any (v,g,C,e), this determines r and k, with exact divisibility checks. No need to construct P or the exponentially longer tape counters. A finite bound on k makes e and b small; for a genuinely uniform nonreachability proof, e remains unbounded.

## Geometric reconstruction and legal relaxed candidates

The leading block ends at U=B−W. The exact split yields

    7(Y−q)U=alpha(Y^e−q^e),
    7U=alpha sum_{i=0}^{e−1} Y^(e−1−i) q^i.

[GeometricReconstruction.lean](GeometricReconstruction.lean) proves this identity and the modular resonance: if Y=q mod7 with q,alpha nonzero mod7 and e>0, integral U exists if and only if e=0 mod7. It also proves Y^i <= geom(Y,q,i+1) <= 2Y^i when 0<=2q<=Y.

[separated_roster.py](separated_roster.py) uses exact Python integer arithmetic for r,k,q^e and sparse polynomial arithmetic in Y for all source counters. Signs are determined by the leading coefficient only when Y exceeds the sum of absolute coefficients; otherwise it evaluates exactly or fails closed on a bit cap. It checks every core guard, the last guard of each F block (sufficient for all earlier F guards), leading H feasibility, target equality, Middle parity, and the known phase-one/phase-two root valuation signatures. **It does not prove root reachability or unreachability.** The finite sweep

    python separated_roster.py --bmax 8 --gmax 1 --emax 10000

gives 25 nonintegral U, 5 phase-two valuation rejections, and these three surviving legal feeders:

| v | q | f | C | g | e | delta | alpha | bitlength(r) | bitlength(k) | root v2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| HFHHH | 39 | -14 | 5 | 0 | 469 | -1 | 2762 | 2489 | 2494 | 2 |
| HFHHH | 39 | -14 | 8 | 1 | 1925 | 3 | 1094 | 10179 | 10187 | 6 |
| HHFHH | 51 | 10 | 8 | 1 | 9331 | 3 | 1430 | 52928 | 52937 | 7 |

The last column is v2(A0) or v2(A0−2) as appropriate for the phase-one Equal signature, where A0=z+2 is the shifted incoming anchor. These are exact compressed calculations, not a finite simulation of the authentic orbit. For the first row r=(11048*39^469−19342)/14, m=469(6+2r)+1, k=(m−21)/24. The enormous counters need not be materialized.

## Constructive guard proof

[GuardBand.lean](GuardBand.lean) proves that for the HFHHH core, with input shifted total R and first coordinate X, the band 5P<=R<=6P, P>=64, 0<L<=P and target equation 7(64X−39R−14)+L=16P imply all five exact source guards and the final Middle inequalities. [BlockConverse.lean](BlockConverse.lean) proves the converse of the leading H rank/scale balances, and of F rank/scale balances given final interiority and the final F guard. [HFHHHFeeder.lean](HFHHHFeeder.lean) composes them into an actual guarded feeder sufficiency theorem with parity, conditional on the arithmetic balances of a specified anchor. Full source closure accepted [47909212470](https://github.com/FlareZ123/bb6/actions/runs/47909212470), including the block converses. This theorem does not assert Root for the specified anchor and does not by itself certify the concrete rows; use the sparse computations as a guide to a formal witness if useful.

## Next mathematical target

The first relaxed survivor demonstrates why local guards, simple root phase and root valuation are not a complete obstruction. For a solution, prove the incoming anchor cannot be authentic (e.g. stronger backward root cut), or derive a genuinely uniform bound. Nonseparated region, b=1, other entry shapes, and the authentic seed reachability all remain distinct obligations. Avoid repeating a bounded scan of k or enumerating all long words. The new parameter roster and constructive converses provide a direct route to testing stronger root-specific cuts on exact symbolic families.

The combined theorem [UnifiedLongFloor.lean](UnifiedLongFloor.lean) (full source closure [47909568226](https://github.com/FlareZ123/bb6/actions/runs/47909568226) accepted) packages the common floor 2^2470<k+1 and word filters for every g>=0 under the scaled separation hypothesis. The specialized g>=1 theorem retains its stronger floor.
