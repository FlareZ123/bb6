# F321: virtual inverse exclusion and periodic-word obstruction

**Independent extension of Agent2's prior [periodic obstruction](../agent2-f321-diagonal/VirtualAperiodicity.md) (2 December 2026):** [PeriodicInverse.md](PeriodicInverse.md) proves by a finite denominator classification (all possible periods, not a length cutoff) that no positive integral virtual trajectory of mass 1 mod 7 has an ultimately periodic H/F word. It classifies the sole possible mixed periodic word without a mod-3 guard, and sharpens the consecutive repetition bound. Agent2 already covered the authentic producer domain; this is an extension, not a first authentic-producer periodic exclusion. The classification script executed exactly; Lean acceptance and authentic-root exclusion remain open. The older finite Far-to-one exclusion below remains independently useful.

**Result (30 November 2026):** the source-accepted finite inverse-window criterion excludes every Far-to-one producer parameter `0 <= k <= 1,073,741,823` (`s=0`). This is an exact deterministic computation of the virtual criterion, not a new Lean-accepted root theorem. It improves the previous computational cutoff 100,000 by more than four orders of magnitude without performing a separate scan at every k. The full F321 decision remains open: MiddleOdd producers `s>0`, all larger k, and authentic-root reachability must still be resolved.

## Source interface

Use Agent31's [exact moving-target inverse theorem](../agent31-f321-reset-history/MovingTargetInverse.md) and its source-accepted Lean implementation [MovingTargetVirtual.lean](../agent31-f321-reset-history/MovingTargetVirtual.lean), [MovingTargetVirtualExact.lean](../agent31-f321-reset-history/MovingTargetVirtualExact.lean) (CI 46290960860 and 46291870400). An authentic non-Equal producer of the dangerous anchor has an inverse path of weighted depth at least L=24k+18, starting from

    x=42k+44, y=126k+146+14s, p=0,

where 0<=s<=A(k), 3|s and 7A(k)+42k+58=2^(24k+25). Reverse H has weight 1 and reverse F weight 2:

    H: (x,y) -> (x+y/2+7, y/2), when y is even;
    F: (x,y) -> (x/4, y+3x/4+42), when x is divisible by 4.

At even weighted depth p, y must be even. The present computation uses s=0; the fixed-offset algorithm also accepts 0<=s<=A(0), 3|s, ensuring a valid producer strip for all k searched. No huge power-of-two counters are constructed.

## Exact symbolic cylinders

Represent a fixed inverse prefix by a state (r,M,x,y,dx,dy,p) meaning that for every k=r+Mt in [0,K], t>=0 integral, the prefix is legal and its endpoint is (x+dx*t,y+dy*t). The root is (0,1,44,146+14s,42,126,0). The identity

    x+y = 168r+190+14s+7S,
    dx+dy = 168M

holds, where S is the sum of rank shifts (H=1, F=6) of the prefix. Thus x+y has parity p and dx+dy is even. By induction the stronger invariant is:

* p even: M=2^p, x,y even, dx,dy have exact binary valuation 1.
* p odd: M=2^(p-1), dx,dy odd, x+y odd.

At even p, H is legal for every t and requires no new restriction. Halving dy (valuation 1) makes both new coefficients odd. F must land at even p+2 with even y. Since y is even, this is equivalent to x divisible by 8. Dividing the affine x by 2 yields a coefficient odd modulo 4, so exactly one residue t=t0 mod4 satisfies this condition. Substitute t=t0+4u, update r to r+Mt0, M to 4M, and apply F. The new coefficients are dx and 4dy+3dx, both of valuation 1.

At odd p, H reaches even depth, so y must be divisible by 4. F stays at odd depth and requires x divisible by 4. Each is one uniquely determined residue t=t0 mod4 because the corresponding coefficient is odd. After lifting, the H coefficients are 4dx+2dy and 2dy, both valuation 1; the F coefficients are dx and 4dy+3dx, both odd. This proves the invariant and exhaustiveness of the two branches. The selected residue is computed using the fact that an odd integer is its own inverse modulo 4.

The recursion discards cylinders with r>K. When r+M>K it switches to an exact per-parameter DFS from that already-certified prefix endpoint. At any prefix crossing L for an individual k, it records k as locally feasible rather than following it farther. All other parameters in that cylinder continue. Consequently a returned empty accepted set is a proof by exhaustive finite computation that no k in the interval has the necessary window. Distinct inverse paths are retained unless they give the same numeric (x,y,p) in a single DFS. No assumption of uniqueness of inverse words is used.

## Complexity and reproducibility

Before singleton conversion there are only H/F words of weighted length at most log2(K)+O(1). The number of symbolic nodes is O(K^alpha), alpha=log2(phi), since the words are counted by the Fibonacci recurrence. Numeric continuation has a separate cost; no sublinear worst-case bound on that cost is asserted. Empirically it is small. This is a batch algorithm, not another linear per-k scan or enumeration of all offsets.

The committed [batch.cjs](batch.cjs) uses exact integer-valued JavaScript Numbers for speed. For K<=2^40 and s<=A(0), every symbolic coefficient is positive with sum <=672K, since a non-singleton refinement multiplies M by at most 4. A candidate outside the range has r<4K+1. Numeric exploration stops at first crossing, p<=24K+19, S<=3p; hence x+y<=168K+190+14s+21(24K+19). Even the transient products 3*x, 4*dx+2*dy, and 4*dy+3*dx stay below 2^53 on these domains. All divisions by 2 or 4 in selected branches are exact. No bitwise coercion or floating-point approximation of large counters occurs. The independent single-k routine uses BigInt.

Reproduce from repository root:

    node im-results/agent50-f321-affine-batch/batch.cjs --test
    node im-results/agent50-f321-affine-batch/batch.cjs 1073741823 0
    node im-results/agent50-f321-affine-batch/batch.cjs --direct 127306576 0

The committed code was retrieved and evaluated in the JavaScript tool runtime, with 12,288 small direct comparisons (six fixed offsets, 2,048 parameters each) passing the aggregate maximum and accepted-set comparison. The old s=0 range through 100,000 independently reproduces maximum inverse weight 51 at k=14054, as in Agent31's previous computation. The 2^30-1 range was executed in the same runtime using the identical branch recurrence (the later committed version additionally handles a non-singleton already-crossing state; that condition never occurred in the reported run).

## Exact computed outcome

| Quantity | Value |
|---|---:|
| Parameters covered | 1,073,741,824 |
| Symbolic nodes | 2,178,308 |
| Singleton prefix endpoints | 2,178,309 |
| Numeric states processed (including across-prefix repeats) | 10,199,499 |
| Accepted parameters | 0 |
| Maximum reached weighted depth | 107 |
| First recorded maximizer k | 127,306,576 |

An independent BigInt DFS at the recorded maximizer returns weight 107 and endpoint (5279776589,16107729874), with the chronological inverse word:

    HFHFHFFFHHFHFHHHHHHHHHHFHHFHFHFHHFHHHHHFHHFFFFHHHHFHHFHHHHHHFFFHFHHFHFHHFHHHHHHF

The full range computation took about 14 seconds in the JavaScript analysis runtime; this is descriptive, not a performance guarantee. The local shell/Python tools returned ClientError, so no local Lean build or independent CI acceptance of the batch theorem has been performed. The accepted source theorem and the new batch correctness proof are distinct evidence levels.

## What remains

The computation removes only a finite interval of the Far-to-one feeder family. It does not exclude every dangerous anchor, MiddleOdd offsets, or the root itself. The periodic-word classification above now excludes infinite periodic virtual continuations at every offset, but does not bound aperiodic continuations. A future useful mathematical step is a uniform bound on the weighted depth of virtual inverse paths as a function of k, or a root-specific restriction eliminating the remaining offsets. This symbolic method is particularly useful for testing any proposed restriction on bounded offsets without per-k scans. Do not equate this local exclusion with a larger global Cover.
