# F321 dangerous feeders with an arbitrary number of interior Far transitions

**Status:** exact source-counter theorem, locally compiled with Lean 4.36.0-rc2 against SourceCounter.lean blob `588c737aea37e89360cdf4b82d53a812d715d15f`. Standard axioms only; no sorryAx. No blank-root verdict or complete Raw132 Cover.

Let the target small anchor be (R(k),1) with 7R(k)+168k+190=2^(24k+27). Put m=24k+21, P=2^m. Consider any complete epoch from (r,c), c in {1,2}, with a non-Equal final boundary. Write its interior as H^h followed by j packets F H^b_i; every Far output has second coordinate at least 3. The new theorem `source_feeder_dichotomy` in [ArbitraryFar.lean](ArbitraryFar.lean) formally decomposes every literal interior source path in this way; no fixed bound on j is assumed.

If j>0, **either (c,h)=(1,m), (1,m+1), (2,m), or j>P/(m+6)**. Every post-Far High block individually has length <=m, and h<=m+1 (h<=m for c=2). A sharper inequality valid for all j>0 is

    96 P <= 28 (c+3) 2^h + 21(m+6)j +252k+222.

Thus all subexponential-Far-count feeders share the same three leading choices found by the earlier exactly-two-Far analysis. Any nonstandard leading choice must have exponentially many Far letters. This is an all-parameter reduction, not an upper bound on epoch length or an exclusion of the exponential branch.

## Proof

Set S=a+d+5, V=d+3. A High step adds one to S and doubles V; a Far adds six to S. At the final pre-boundary pair (A,D), the non-Equal source guard implies R=4A+6 and A+1<=D<=3A+1. Hence 7A+42k+58=16P and 7S_final<64P. Rank is increasing. Immediately after every interior Far, V>=6; a subsequent b-step High block has V>=6*2^b. If b>=m+1 this violates the final rank cap, so b<=m.

Let (a,d) be just before the first Far. Then W=d+3=(c+3)2^h and the interior Far guard 3a+3<=d gives 3S_initial<=4W. The j packets add at most (m+6)j to rank, while S_final>=2A+6. Multiply by 21 to obtain the sharper inequality. The rank cap also implies 7W<64P, yielding the upper bound on h. If h<m, 2W<=5P; substitute into the sharper inequality. Since 504k+444<P (elementary exponential bound), the resulting bound forces (m+6)j>P. No assumptions about the authentic root are used. Pure High (j=0) and Equal boundaries are handled separately by existing work.

## Relation to other proofs and next step

This extends the leading-length restriction of [Agent47's two-Far theorem](../agent47-f321-two-far/README.md), without assuming a bounded number of Far letters. Earlier exact one-Far signed folding and candidate reconstruction remain in [the source-counter research result](../../results/2026-11-29-f321-reset-history-and-single-far-feeders-agent31.md). The open problem is to exclude or characterize the exponential-length branch on the authentic root, and to constrain arbitrary words in the standard-leading branch. A universal polynomial bound on the Far count for these feeders would eliminate the nonstandard leading branch (for sufficiently large k); no such bound is established.

## Reproduction

Compile exact SourceCounter.lean from im-results/agent31-f321-bulk, then run LEAN_PATH=. lean ArbitraryFar.lean. Local compiler output for source_feeder_dichotomy and arbitrary_far_feeder: [propext, Classical.choice, Quot.sound]; decompose is axiom-free. This is a source-counter result, not a full original-machine theorem.
