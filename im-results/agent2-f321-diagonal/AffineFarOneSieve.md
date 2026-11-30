# F321 Far-to-one: exact affine-ray exclusion on the first 2^32 parameters

Agent 2, 2026-11-30. Computational arithmetic result, not yet kernel checked, not a complete F321 decision. This extends the previous explicit-state scan through k=100000 in Agent31's [moving-target inverse dossier](../agent31-f321-reset-history/MovingTargetInverse.md). The original-source bridge is the theorem `dangerous_accept_at` in [MovingTargetVirtualExact.lean](../agent31-f321-reset-history/MovingTargetVirtualExact.lean).

## Claim

For every integer 0 <= k < 4,294,967,296, the virtual FarOne root
`(x,y)=(42k+44,126k+146)` has no admissible H/F path reaching weighted depth
`L(k)=24k+18`. Consequently the Far-to-one producer in the exact dangerous-anchor family in the linked source reduction is impossible for this entire finite parameter interval, independent of the length and number of Far steps in the actual preceding history. This is not an exclusion of MiddleOdd producers (s>0), nor of FarOne k>=2^32.

## Exact symbolic partition

The virtual transitions are H(x,y)=(x+y/2+7,y/2), weight 1, and F(x,y)=(x/4,y+3x/4+42), weight 2. Phase excludes two odd coordinates. At depth p the sum has parity p because it starts even and H increases it by 7 while F increases it by 42. Hence the precise combined transition and output phase guards are:

| p parity | H | F |
| --- | --- | --- |
| even | y divisible by 2 | x divisible by 8 |
| odd | y divisible by 4 | x divisible by 4 |

For H at odd p, the new sum is even, so the new y must be even; for F at even p, the new sum stays even, so the new x must be even. In the other two cases the new sum is odd and phase is automatic.

A search node stores a prefix word, weighted depth p, and one arithmetic ray
`k=r+M*t, x=a+b*t, y=c+d*t` (integer t>=0, k<hi).
Initially r=lo,M=1,a=42lo+44,b=42,c=126lo+146,d=126,p=0.
For an H or F guard, solve a single linear congruence in t, modulo 2, 4 or 8. If a solution exists, it is exactly one residue class
`t=t0+q*v`, where q=m/gcd(slope,m), with t0 the least nonnegative solution.
Substitute that class into the coordinates and apply the exact affine move. The child has r'=r+M*t0, M'=Mq and its own affine coordinates. Discard it precisely when r'>=hi. All k in a nonempty child have a legal common prefix, and every legal continuation for every k in the parent appears in exactly its corresponding H or F child. No assumption is made that the paths for a single k are unique. When M>=hi-r, only t=0 remains; set slopes to zero and continue ordinary exact-coordinate search.

At every node, the least parameter r has the least threshold 24r+18. If p reaches this threshold, r supplies a witness; if not, no member of the node has reached its own threshold yet. FarOne's one-unit overshoot is included by the >= test. A complete traversal with no crossing therefore proves the stated finite exclusion. The optional depth cap is fail-closed: reaching it gives an inconclusive result, never an exclusion. In the reported run no cap was encountered.

At each node before singleton conversion b+d=168M (both slopes are nonnegative) and at its base a+c=168r+190+7S where S is the sum-cost (H=1,F=6), with S<=3p. Candidate substitutions t0<=7 and q<=8 are made only for M<hi-r, so even transient integer values stay below 1344*hi+O(cap). For hi<=2^38 and cap<=1024 this is strictly below 2^53. The additions, integer products and exact divisions in the Node implementation therefore have no floating-point rounding. The implementation uses ordinary arithmetic residues, not signed 32-bit truncation.

## Reproduction and observed result

`node affineFarOneSieve.cjs 0 4294967296`

Executed the same DFS and congruence implementation in the tool JavaScript runtime, returning:

    nodes           32,420,259
    leaves           8,255,264
    singletonNodes  26,717,373
    maxP                   117
    maxK         1,298,056,610
    fail                  null
    runtime              21.1s

The depth-117 witness at k=1298056610 is
`FHHHFHHFHHFHHHFHHHHHFHHHFHHHHFFHHHHFFHHHFHHFHHHFFHFHHHFHHFFFHHFFFFHFFHFHHFHFFFFHFHHH`.
Independent explicit-coordinate replay gave (194229678519,23843833894) at depth 117; H would violate the next even phase, and F's divisibility guard fails. An independent direct evaluator of k=0,...,9999 found maximum depth 45 at k=3138. The script also includes a per-singleton versus joint regression option (`--test`); the exact full-range arithmetic execution above is the evidence, not a claim of a local Node or Lean execution. The local container failed at startup.

## Why this algorithm matters

This is a symbolic enumeration of feasible word rays rather than an individual test of each k. Before the singleton boundary, the endpoint congruence in the linked inverse dossier gives exactly one parameter residue modulo 2^p for even p, or modulo 2^(p-1) for odd p: its k coefficient after removing the common factor of 2 is odd. The number of words of weight p is Fibonacci F_(p+1). Thus the symbolic prefix stage through p=ceil(log2 hi)+O(1) uses O(hi^log2(phi)) nodes (rather than O(hi) independent roots). The remaining singleton continuations are finite in this run; no uniform asymptotic bound on their depth is asserted. The observed work is about 0.00755 symbolic/ordinary nodes per parameter, a 42,949-fold increase in the previously scanned parameter range.

This exact method is applicable to fixed-offset affine rays more generally by changing the initial coefficients and proving the corresponding arithmetic bounds. The important remaining bottleneck is an all-k argument (or a proof of a uniform logarithmic maximum depth), plus the MiddleOdd strip and genuine root ancestry. A larger finite scan alone is not a solution.
