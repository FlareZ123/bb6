# F321 dangerous feeders with an arbitrary number of interior Far transitions

**Status:** exact source-counter theorem, locally compiled with Lean 4.36.0-rc2 against SourceCounter.lean blob `588c737aea37e89360cdf4b82d53a812d715d15f`. Standard axioms only; no sorryAx. No blank-root verdict or complete Raw132 Cover.

Let the target small anchor be (R(k),1) with 7R(k)+168k+190=2^(24k+27). Put m=24k+21, P=2^m. Consider any complete epoch from (r,c), c in {1,2}, with a non-Equal final boundary. Write its interior as H^h followed by j packets F H^b_i; every Far output has second coordinate at least 3. The new theorem `source_feeder_dichotomy` in [ArbitraryFar.lean](ArbitraryFar.lean) formally decomposes every literal interior source path in this way; no fixed bound on j is assumed.

If j>0, **either (c,h)=(1,m), (1,m+1), (2,m), or j>P/(m+6)**. Every post-Far High block individually has length <=m, and h<=m+1 (h<=m for c=2). A sharper inequality valid for all j>0 is

    96 P <= 28 (c+3) 2^h + 21(m+6)j +252k+222.

Thus all subexponential-Far-count feeders share the same three leading choices found by the earlier exactly-two-Far analysis. Any nonstandard leading choice must have exponentially many Far letters. This is an all-parameter reduction, not an upper bound on epoch length or an exclusion of the exponential branch.

## Proof

Set S=a+d+5, V=d+3. A High step adds one to S and doubles V; a Far adds six to S. At the final pre-boundary pair (A,D), the non-Equal source guard implies R=4A+6 and A+1<=D<=3A+1. Hence 7A+42k+58=16P and 7S_final<64P. Rank is increasing. Immediately after every interior Far, V>=6; a subsequent b-step High block has V>=6*2^b. If b>=m+1 this violates the final rank cap, so b<=m.

Let (a,d) be just before the first Far. Then W=d+3=(c+3)2^h and the interior Far guard 3a+3<=d gives 3S_initial<=4W. The j packets add at most (m+6)j to rank, while S_final>=2A+6. Multiply by 21 to obtain the sharper inequality. The rank cap also implies 7W<64P, yielding the upper bound on h. If h<m, 2W<=5P; substitute into the sharper inequality. Since 504k+444<P (elementary exponential bound), the resulting bound forces (m+6)j>P. No assumptions about the authentic root are used. Pure High (j=0) and Equal boundaries are handled separately by existing work.

## Stronger obstruction: Far-to-one boundaries

The same module now proves `source_farOne_requires_many`: if the final non-Equal boundary is Far-to-one (D=3A+1), then **j>0 and 2(m+6)j>P**, at *every* leading High length, including the three standard choices. Thus every fixed or polynomial-Far-count feeder has a MiddleOdd boundary for sufficiently large k. Pure High Far-to-one is impossible at every k.

Proof: the final rank is exactly R=4A+6, so 7S_final=64P-168k-190. For j=0, the final shifted second coordinate V lies strictly between 5P and 8P, impossible for V=(c+3)2^h. If j>0 and h<=m, the first-Far rank satisfies 3S_initial<=4W<=20P, giving a rank gap exceeding P. Otherwise h=m+1,c=1,W=8P. Write U=a+2 before the first Far. If its next move is High, 7U>=W+7, so 7S_initial>=64P+7, contradicting the final rank cap. The next move must therefore be another interior Far or the final Far-to-one boundary. Either implies 15U<=W+8. Consequently 15S_initial<=128P+8. Subtracting from the exact final rank gives

    64P <= 105(m+6)j + 2520k+2906.

The exponential scale inequality yields 2(m+6)j>P. This is a uniform source-counter proof, not a finite search or a root exclusion. The complete Lean module with this extension is blob `9774b1b745c1b4627f29c80537663a90adf82dcb`; all exported axiom profiles are standard only.

## All-k compiler for any fixed standard-leading suffix

[fixed_word.py](fixed_word.py) implements an independent exact symbolic classification of all nonnegative k for any fixed interior H/F word w beginning with F, following h=m+delta with (c,delta)=(1,0),(1,1),(2,0). Its output is a finite exceptional set and explicit arithmetic progressions beyond a proved threshold, not a finite k scan. Optionally it enforces the known necessary positive-time small-anchor parity (default). The following argument is paper-level; the Python implementation is not kernel-verified.

Use X=a+d+5 and V=d+3, and write the composite word map as X'=X+S, V'=B V-Q X+K, where B=2^(#H+2#F), Q is the binary code H=0,F=11, and S=#H+6#F. The constants update by H: (B,Q,S,K)->(2B,2Q,S+1,2K), F: ->(4B,4Q+3,S+6,4K-3S+6). With W=(c+3)2^delta and V_0=W P, the unique possible initial X_0 immediately before w satisfies

    N X_0 = (16+7BW)P -42k -44 -7S+7K,   N=7(Q+1).

This follows from 7(A+2)=16P-42k-44 and A+2=X'-V'. The input anchor is r=X_0-c-h-5. The leading High block is legal iff r>=0 and X_0>=V_0+2: the last High guard implies all earlier ones because its gap decreases at each doubling. All other exact guards are affine inequalities: H requires X>=2V+1, interior F requires 4V>=3X. The final MiddleOdd guard is 2V>=X+2, 4V<=3X-3 and X even; Far-to-one is 4V=3X-2. Scale every formula by N and include integrality of X_0; root parity is an optional additional congruence. This is necessary and sufficient for a literal guarded prepared feeder (not actual root reachability).

Every scaled inequality has the form alpha*P+beta*k+gamma>=0. If alpha is nonzero, choose a threshold K0 with 2^(23K0+21)>|beta|+|gamma|; since 2^k>=k+1, the sign equals that of alpha for all k>=K0. Otherwise the sign is eventually the sign of beta or the constant gamma. Equalities are encoded as two inequalities. Take the maximum threshold. Congruences use moduli n dividing their lcm M. Once m>=v2(M), the exponential term is periodic modulo M with period ord_(M_odd)(2^24). For each residue modulo this order, solve the resulting linear congruences in k using gcd and generalized CRT; below the threshold test exactly. This proves eventual periodicity and computes the exact parameter set for any fixed word. The order and number of progressions can grow exponentially with word length; no arbitrary-word complexity bound is claimed.

Examples under the root parity filters: c=1,delta=1,w=FF gives k=2 mod16; c=1,delta=0,w=FHF gives k=22 mod28; c=2,delta=0,w=FHH gives k=25 mod26. All use MiddleOdd and have no finite exceptions. The script tests 49,056 (word,k) combinations against literal guarded replay and 378 all-parameter sets against direct conditions, with 964 progression representatives also checked at k and k+7 period. These are implementation smoke tests, not a proof of the arithmetic compiler or of root reachability. The new uniform Far-to-one theorem explains the absence of Far-to-one for short words without relying on those tests. Arbitrary suffixes, including ones growing with k, and actual root reachability remain unresolved.

## Relation to other proofs and next step

This extends the leading-length restriction of [Agent47's two-Far theorem](../agent47-f321-two-far/README.md), without assuming a bounded number of Far letters. Earlier exact one-Far signed folding and candidate reconstruction remain in [the source-counter research result](../../results/2026-11-29-f321-reset-history-and-single-far-feeders-agent31.md). The open problem is to exclude or characterize the exponential-length branch (including all Far-to-one boundaries) on the authentic root, and to constrain arbitrary growing words in the standard-leading branch. The exact fixed-word compiler is available for further composition with root-specific constraints. A universal polynomial bound on the Far count for these feeders would eliminate the nonstandard leading branch (for sufficiently large k); no such bound is established.

## Reproduction

Compile exact SourceCounter.lean from im-results/agent31-f321-bulk, then run LEAN_PATH=. lean ArbitraryFar.lean. Local compiler output for source_feeder_dichotomy and arbitrary_far_feeder: [propext, Classical.choice, Quot.sound]; decompose is axiom-free. This is a source-counter result, not a full original-machine theorem.

## Kernel-checked arithmetic certificate

[FixedWord.lean](FixedWord.lean), exact locally compiled Git blob `a9449522577de6912d31fd67b264645e1786f120`, now supplies a bidirectional source-counter interpretation of the symbolic classifier. It covers arbitrary words, arbitrary leading High lengths, and all k, not merely the three standard leading choices. The two profile snoc theorems establish the forward Python coefficient updates; `run_iff_guards_affine` proves guarded word execution equivalent to the affine endpoint equations; `leading_iff` proves the leading-block endpoint test sufficient; `scaledGuards_iff` and `scaledFinal_iff` establish exact multiplication by the positive denominator, including final parity. `compiledCheck_iff` proves the full specified-anchor certificate, and `candidateCheck_iff` eliminates the unknown start anchor by divisibility and nonnegativity. `compiledCheck_unique` establishes uniqueness for fixed word, h,c,k. `run_source` and `source_run` connect the word relation to the original exact interior counter relation.

Thus the arithmetic conditions checked by the Python classifier (without the optional root parity filter) are mathematically necessary and sufficient for a prepared non-Equal feeder, and the general source interpretation is now Lean-verified. The separate finite-exception/progression extraction algorithm, integer-factorization and order calculations remain paper-level plus implementation tests. No authentic root reachability is asserted.

Reproduce with `LEAN_PATH=. lean -o SourceCounter.olean SourceCounter.lean`, `LEAN_PATH=. lean -o ArbitraryFar.olean ArbitraryFar.lean`, and `LEAN_PATH=. lean FixedWord.lean` in a directory containing the three exact sources. All twelve printed axiom profiles are standard only (propext, Classical.choice, Quot.sound or subsets).
