# F321: complete reset histories and arbitrary-length moving-target inverse obstruction

**Status:** source-counter history, feeder and inverse-window theorems checked in Lean 4.36.0-rc2; the asymptotic counting and algorithmic bounds are separate paper derivations. F321 is still unresolved; this does not close Raw132 or determine BB(6). The new statements are uniform in the family parameter and do not rely on a finite root scan.

## 1. Complete history representation and separation

Use the five guarded source moves High H, Far F, Equal, MiddleOdd and MiddleEven from [SourceCounter](../im-results/agent31-f321-bulk/SourceCounter.lean). A complete epoch begins at a small-second anchor (r,c), c=1 or 2, follows H/F moves whose outputs all have second coordinate at least 3, then ends with a boundary Equal, MiddleOdd/Even or Far-to-1/2. Far-to-small is a boundary, not an interior letter.

[CompleteHistory.lean](../im-results/agent31-f321-reset-history/CompleteHistory.lean) proves **source_history_iff**: every finite literal source trajectory ending at second coordinate 1 or 2 admits exactly this type of factorization, preserving its source step count, and every such guarded history realizes a literal source trajectory. (Existence and equivalence, not a separate uniqueness-of-code claim.)

For the affine chart of a fixed H/F word, let M be its nonnegative second-coordinate slope magnitude, E its rank offset, h the number of leading H letters. Its coordinates have the form X=r+E, V=B-Mr, where X=a+d+5,V=d+3. H maps (E,M) to (E+1,2M); F maps to (E+6,4M+3). Thus E<=c+5+h+2M, and the legal leading H block has (c+2)h<=r.

If distinct inputs r<s with the same c follow the same guarded epoch code, its boundary must be MiddleOdd or MiddleEven: Equal and both Far-to-small equalities intersect the chart at most once. Its output gap multiplies by G=4(M+1), while the larger output S satisfies 3(S+6)<=2G(s+6). Consequently, for any common guarded history of j epochs,

    3^j(s-r) < 2^j(s+6).

This implies that a common history of at least 2q boundaries uniquely determines a starting first counter among r+6<=2^q, without bounding the H/F word lengths. See **common_history_bound**, **history_unique** in [ResetHistorySeparation.lean](../im-results/agent31-f321-reset-history/ResetHistorySeparation.lean).

## 2. Exact adaptive history modulus

[ResetHistoryAffine.lean](../im-results/agent31-f321-reset-history/ResetHistoryAffine.lean) proves that every guarded history is an exact affine map R=Gr+B. Its slope has exact binary valuation

    v2(G) = sum over epochs of (beta + 2t),

where beta=1 for Equal and 2 for every other boundary, and t is the number of trailing F letters of the epoch's interior word. This follows from M+1 -> 2M+1 under H (odd), and M+1 -> 4(M+1) under F, followed by the boundary slope factor 2 or 4.

For the existing dangerous family R(k), defined by 7R+168k+190=2^(24k+27), the history offset must satisfy

    168k+7B+190 = 0 mod 2^q

for every q<=v2(G) and q<=24k+27. This is a history-dependent unbounded modulus; it does not assert that the root history avoids all dangerous parameters.

## 3. Uniform classification of feeders with at most one interior Far

Write m=24k+21 and P=2^m. The target R(k) is the small anchor supporting the previously established terminal suffix H^(24k+22) F. Use positive-time source-reached small input anchors (r,c), for which r is even and c=2 implies r=2 mod4. The previous root Phase6 exclusion rules out Equal into this dangerous family.

* No interior F: [PureHighFeeder.lean](../im-results/agent31-f321-reset-history/PureHighFeeder.lean), **pure_high_feeder_root**, proves the only possible boundary is MiddleOdd, c=2, h=m, k odd, and 7r+210k+240=51P. The accepted mod384 graph's c=2 projection gives a further conditional 22/64 phase restriction; the arithmetic table is kernel checked, while recompiling the entire existing large graph locally was killed (exit137).
* One F and no trailing H: [OneFarFeeder.lean](../im-results/agent31-f321-reset-history/OneFarFeeder.lean), **one_far_feeder_root**, proves k=2 mod4, boundary MiddleOdd and exactly one of these forms: c=1,h=m+1,14r+357k+414=120P; or c=2,h=m,14r+357k+414=78P.
* One F and b>0 trailing H: [OneFarTailFeeder.lean](../im-results/agent31-f321-reset-history/OneFarTailFeeder.lean), **one_far_tail_feeder**, proves that a MiddleOdd or FarOne boundary must be MiddleOdd, h=m, b=c mod2, b<=12k+13. With z=d_after_F+3>=4 and Q=64 (c=1) or 92 (c=2), the candidate is uniquely determined by

    7(3*2^b+1)z = Q P+126k+300+21b,
    3r+z+3(m+c+3) = 4(c+3)P,
    2^b z < 7P.

These are necessary equations; any reconstructed candidate must still satisfy the exact source guards and actual root reachability.

### Why the trailing bound is uniform

The final first coordinate A before the Middle/Far boundary satisfies 7A+42k+58=16P. With W=d_before_F+3=(c+3)2^h, V=D+3=2^b z, the exact sum identity is 4W+18+3b=3A+3V+z. The guards imply A+4<=V<=3A+4 and 2z<=V. First b<=m follows from z>=4 and V<7P; then 5P<2W and W<8P force h=m. FarOne would require W>5P, impossible. Parity forces b=c mod2. The remaining equations above follow by substitution.

If 2b>=m+6, write T=2^b, L=126k+300+21b. Then T^2>=64P and Tz<7P imply 7z<T. Also L<T (using b>=12k+14 and b<=m). Since P=T*2^(m-b), reduce the exact equation modulo T to get 7z=L. Cancellation gives 21z=Q*2^(m-b), impossible mod3. Thus 2b<m+6, as claimed.

This changes a search over arbitrarily long H/F feeder words into at most 12k+16 explicit integer candidates for all complete epochs with at most one interior F, regardless of the enormous size of R(k). The previous small-anchor exclusion for Equal and these new feeder results are complementary. A possible trajectory with multiple interior F letters remains outside this classification.

## 4. Sublinear inverse search via signed modular folding

The linear bound can be improved. [Folding.lean](../im-results/agent31-f321-reset-history/Folding.lean) proves **feeder_folded_bound**:

    2^b <= 92 + 96*3^floor(m/b)*(126k+300+21b).

Put T=2^b, L=126k+300+21b and m=jb+s (0<=s<b). The denominator D=3T+1 divides Q*2^m+L. Multiplication by 3^j and reduction using 3T=-1 mod D gives D dividing (-1)^j Q*2^s+3^j L. This signed remainder is nonzero because j>=1, Q is 64 or 92, and powers of two are nonzero modulo 3. Its absolute value is at least D. If s+6<=b, Q*2^s<=2T, so T<=3^j L. Otherwise delta=b-s<=5; multiply the original numerator by 2^delta and fold j+1 times. D divides (-1)^(j+1)Q+2^delta*3^(j+1)L, another nonzero remainder, yielding the displayed bound.

As b<=12k+13, L=O(k). Since 3^floor(m/b)<=2^(2 floor(m/b)), the inequality implies b<=2m/b+log2(92+96L). If b>=2 sqrt(m), then 2m/b<=b/2 and b<=2 log2(92+96L). Thus b=O(sqrt(k)+log(k)) and so is the number of candidate words in the at-most-one-interior-Far class. This asymptotic consequence is an elementary paper derivation of the exact Lean inequality.

[feeder_candidates.py](../im-results/agent31-f321-reset-history/feeder_candidates.py) implements this sublinear candidate-count bound, exact integer reconstruction, and full local source-guard checks including the interior Far's output second >=3. It is a candidate generator, not a root-reachability decider. Its completeness for the stated class uses the new Lean equations and bound plus the previous Equal exclusion; Python implementation itself is not formally verified. The number of candidate words is sublinear in k; this is not a claim about bit complexity of big-integer arithmetic.

## 5. Arbitrary-length moving-target predecessor obstruction

The previous sections restrict short feeders. A complementary inverse-window theorem now allows arbitrarily many interior High and Far moves. For the dangerous family write

    7A+42k+58=2^(24k+25), R=4A+6,
    D=3A+1-2s, 0<=s<=A.

A reached non-Equal producer must have s=0 mod 3. Far-to-one is s=0; MiddleOdd is s>0.

**Source-checked inverse theorem.** For any even L<=24k+18, an authentic reached producer has a phase-valid H/F inverse word crossing weighted length L (H weight 1, F weight 2). The entire finite inverse test can be performed on the small virtual coordinates

    x=42k+44, y=126k+146+14s.
    H: (x,y) -> (x+y/2+7,y/2), when y is even;
    F: (x,y) -> (x/4,y+3x/4+42), when x is divisible by 4.

At even weight reject odd y. The exact root implication is formalized in [MovingTargetVirtual.lean](../im-results/agent31-f321-reset-history/MovingTargetVirtual.lean) (CI [46290960860](https://github.com/FlareZ123/bb6/actions/runs/46290960860)). The local converse, reconstruction of guarded source suffixes, and monotonicity in crossing depth are formalized in [MovingTargetVirtualExact.lean](../im-results/agent31-f321-reset-history/MovingTargetVirtualExact.lean) (CI [46291870400](https://github.com/FlareZ123/bb6/actions/runs/46291870400)). These theorems do not identify a valid local predecessor with an authentic root ancestor.

**Paper counting and algorithmic consequences.** The detailed proof in [MovingTargetInverse.md](../im-results/agent31-f321-reset-history/MovingTargetInverse.md) gives the exact congruence for every crossing word:

    21u k+7z s = (7v-58u)/2 mod 2^L,

with u odd. There are O(phi^L) words, hence fixed-s producer parameters have count O(K^alpha), alpha=log_2(phi). The full second-coordinate roster at a fixed k has exponentially small relative size, using an additional valuation bound on z. A layer-based dynamic program runs in O(L(k+s+L+1)) state updates and O(k+s+L+1) stored states. It avoids constructing the enormous actual counters. The exact BigInt implementations are [moving_target_inverse.cjs](../im-results/agent31-f321-reset-history/moving_target_inverse.cjs) and [moving_target_virtual.cjs](../im-results/agent31-f321-reset-history/moving_target_virtual.cjs). A computational run excluded all Far-to-one parameters k=0..100000; this roster is not itself kernel certified.

**General rational producer rays.** [RationalTargetRays.md](../im-results/agent31-f321-reset-history/RationalTargetRays.md) proves that for every fixed reduced rational slope qD=rA+b, 1<=r/q<=3, and fixed integer offset b, the number of candidate parameters k<=K is O_{q,r}(K^alpha+log K), uniformly in b. The proof uses the even-run structure of the binary inverse-word code to bound v2(r+(q+r)Q), even for mixed-parity slopes. It also extends to bounded-denominator and bounded-offset unions. These are paper results rather than Lean-checked asymptotics. The unresolved issue is authentic root reachability of the remaining sparse producers with arbitrary offsets and slopes.

## Reproduction

The seven modules in im-results/agent31-f321-reset-history were compiled locally with the supplied Lean 4.36.0-rc2 toolchain. Compile in order: SourceCounter.lean, AnchorAffineChart.lean, ResetHistorySeparation.lean, ResetHistoryAffine.lean, PureHighFeeder.lean, OneFarFeeder.lean, OneFarTailFeeder.lean, CompleteHistory.lean, Folding.lean. Set LEAN_PATH to the directory containing the resulting .olean files. The two dependency source blobs are 588c737aea37e89360cdf4b82d53a812d715d15f and 5358e40e121a63b6ce30101557aa01e52d99e263. All new theorems have only standard axioms or no axioms; no theorem here is a full nonhalting proof.
