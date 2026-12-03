# Complete bounded-positive, unrestricted-zero-run eventual two-positive exclusion

**Result (3 December 2026; paper reduction and exact integer census).** No infinite successful genuine #746 reset trajectory, prepared or rooted, can have an eventual primitive valuation word (0^m,u,0^n,v) with 1<=u,v<=4096 and **arbitrary nonnegative zero-run lengths m,n**. This extends the previous [no-zero alternating census](AlternatingValuationTrap.md), which is not rerun. For each of these fixed words the sharp maximal prepared block length is L0*k/(s+L0)+O_W(log(k+2)), with upper additive error O_W(1), as in [GroupedSeamTrapping.md](GroupedSeamTrapping.md). The new census covers all remaining nonzero zero-run patterns in this valuation range, not a bounded zero-count slice. It does not decide the actual blank-root orbit or arbitrary unbounded positive valuations.

## Exact completeness of the group list

For a>0, m>=0, put R=3^a, d=bitlength(R)-1-a, E=a+m+1+d, C=2^(m+1)-1, c=R/2^E. By GroupedSeamTrapping.md the grouped ideal map has branches c(z+C), c(z+C)/2, normalized into (1/2,1). Its seam sigma=2^E/R-C is interior if and only if

    (R-2^(a+d))*2^(m+2) < R.

The factor in parentheses is a positive integer. Once this inequality fails for an m, it fails for every larger m; the group is uniform, and the all-size one-group theorem already excludes the eventual two-positive pattern regardless of the other group. Therefore only the finitely many split groups from this exact inequality need enumeration. Across 1<=a<=4096 there are 3269 such groups, with maximum m=12; there is no assumption that arbitrary input m is bounded by 12, because every omitted larger m is uniform. Equal group pairs reduce to the one-positive primitive valuation word, excluded earlier. Rotation exchanges the two groups. The no-zero pairs (m=n=0) are exactly the earlier covered alternating case. All other unordered distinct pairs number 3,897,396.

The exact omitted-image-gap test of GroupedSeamTrapping.md is first applied conservatively using outward-rounded 24-bit rational bounds. For each group, store floor/ceiling of M*sigma, ceil(M*R*(C+1)/2^(E+1)) for its bottom upper endpoint, and floor(M*R*(2C+1)/2^(E+1)) for its top lower endpoint. If either seam is certified in the other's closed omitted gap, the monotone-return theorem applies. This excludes 3,638,264 pairs and leaves 259,132 for the new component graph.

## Exact grouped component graph

For M=2^p use closed components [l/M,h/M] of the strict band's closure. For each of the two branches write f(z)=a0*z+b0 with a0=c or c/2 and b0=a0*C. Precompute floor/ceiling A_-,A_+ of M*a0 and B_-,B_+ of M*b0 exactly by BigInt division. The conservative candidate output interval in grid units is

    lower=max(M/2, floor(A_-*l/M)+B_- -1),
    upper=min(M, ceil(A_+*h/M)+B_+ +1).

Discard empty intervals, sort and merge closed intervals. This covers every ordinary ideal branch on the component (including any endpoint limit), independently of approximation errors. Because the branch is increasing, the interval operator is monotone under set inclusion. At p=24, products of slope coefficients and endpoints are less than 2^49, exact integers; division by M is an exactly representable dyadic. Intercepts and all rounded sums fit well within the exact integer range. At p=96 use full BigInt.

Start U_0=[1/2,1], V_i=F_1(U_i), U_(i+1)=F_2(V_i). By monotonicity these form nested phase unions. When every component of U_i and V_i has at most one nonempty branch candidate, each has at most one next component and one branch bit, because a connected candidate lies in a single merged next component; U_(i+1) subset U_i. A component with zero candidates is dead, not a surviving ambiguity. This is a finite partial deterministic graph for all ordinary ideal group paths once they have reached the nested unions. Infinite paths eventually cycle; their affine maps contract, so normalized coordinates converge to the unique phase cycle. The limiting cycle is a closed-relation cycle, thus strict and off-seam by the exact arithmetic argument of EventuallyConstantValuation.md. In particular no spurious boundary limit is counted as a real periodic source trajectory.

For transfer to actual source trajectories we do not assume zero tokens always have increment zero at finite levels. Instead, use the full phase-labeled closed relation of GroupedSeamTrapping.md. Every infinite closed-relation path visits the finite set of singular points only finitely often and then follows ordinary ideal grouped maps (zero increments then zero). All such paths converge to one of the finite strict graph cycles. The compact trapping argument of GroupedSeamTrapping.md gives uniformly bounded entry into small strict neighborhoods for arbitrarily late genuine finite source paths, even with vanishing errors at the individual-token level. Correct branches are forced thereafter as long as the valuation word continues. Hence an eventual valuation pattern would force eventual full-token periodicity, contradicted by TwoPositiveAbsoluteGamma.md for arbitrary zero runs and repetition. The finite run length argument including the zero residual is exactly the one in GroupedSeamTrapping.md, section 4.

## Executed census

Run `node grouped_seam_trap.mjs 4096`. The two precision stages executed here, with exact BigInt-derived coefficients and exact integer/dyadic component operations, gave:

| Stage | Pairs |
|---|---:|
| Unordered distinct split groups with at least one zero token | 3,897,396 |
| Exact separated-seam test | 3,638,264 |
| Remaining component-graph pairs | 259,132 |
| Certified at p=24 | 259,043 |
| Required p=96 refinement | 89 |
| Certified at p=96 | 89 |
| Unresolved | **0** |

Both grid stages need at most six nesting rounds and at most 18 total phase components. Full histograms are in [grouped_seam_trap.json](grouped_seam_trap.json). No no-zero alternating cases were recomputed. The new argument supplies the unrestricted-zero-run result for the entire bounded-positive range, using the all-size grouped uniformity and separated-seam theorems instead of trying arbitrarily large m,n. This is not a claim that the graph algorithm terminates for every unbounded valuation pair; the remaining unbounded same-side seam families are the next target. No Lean compilation, new source-certified cutoff, or Cover claimed.
