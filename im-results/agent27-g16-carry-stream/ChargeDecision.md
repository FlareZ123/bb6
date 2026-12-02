# Charge certificates, exact source-clock identity, and weighted decision target

## Quantitative relation to the original positional gate

Let W_k=[25,18,75] ++ 64^k and A be the charge from AppendCharge.md / ChargeGrowth.md. The already accepted theorem in AppendRoot.lean (run 46805835858) proves that the grouped input above the first two source columns is exactly W_k throughout source row indices n=15+8k+s, 0<=s<8. The following strengthens that Boolean plateau to a numeric identity.

For a raw signal word e, let tailMass(e) be the sum of additions after its last carry. A grouped run of the same column with initial accumulated addition a and pending output b preserves both terminal scalars: if the grouped final state/pending are x,c, the raw terminal state is x+tailMass_a(input), and the raw output has tailMass_b(output)=c. This follows stepwise: additions increase the accumulated input until the next carry; an even transition absorbs the pending output, an odd transition adds its emitted addition to it. The grouped carry masses are c+4. Quiet signals change neither scalar. This is the strengthened groups_run_full lemma in the candidate ChargeSourceClock.lean.

Across d virgin columns, let X_i be the raw terminal digit and p_i the residual tail mass entering column i. Grouped final state/pending x_i,b_i satisfy X_i=x_i+p_i and p_(i+1)=b_i. Hence

    sum_{i<d} 2^i X_i + 2^d p_d = p_0 + sum_{i<d} 2^i(x_i+2b_i).

For a safe finite prefix choose enough padded virgin columns that the final output is quiet and the source state is fully represented. Then the last term p_d vanishes. The first two columns start with raw digits 9,10 and incoming constant carry4. If the first two grouped transfers give (x,b) and (y,c), and remaining grouped word w, the full original weighted gate V=6+sum 2^i digit_i satisfies

    V = 6+x+2(y+b)+4c+4A(w).

At n=15+8k, first two grouped terminal states are x=7,y=14 with b=c=0. Their eight-phase continuation gives the following exact table for s=0,...,7 (the last column includes the initial +6):

|s|x|b|y|c|C_s|
|--:|--:|--:|--:|--:|--:|
|0|7|0|14|0|41|
|1|9|6|14|0|55|
|2|10|13|14|0|70|
|3|8|0|20|17|122|
|4|7|0|16|30|165|
|5|9|6|16|30|179|
|6|10|13|16|30|194|
|7|8|0|21|48|248|

Therefore, while the actual source prefix is safe,

    V(15+8k+s)=4A(W_k)+C_s.

For s<7 the constants are nonzero modulo 4, and V>2, excluding any power of two. At s=7, V=4(62+A(W_k))=4F(k), precisely the append hazard test. This also identifies the exact primitive *macro row*, not primitive transition count: a least equality F(k)=2^m has first failed source row n=22+8k, with positional gate 2^(m+2). The exact row claim is already kernel-checked via the Boolean plateau; the numeric relation is paper-level plus the candidate Lean module. The 2,048 row scalar comparisons in charge-clock-check.cjs independently matched the earlier positional map on 256 adjacent root blocks (not a new orbit horizon).

## One equality or eventual exclusion suffices for weighted BB(6)

For the relaxed total F, the finite form of the all-time equivalence is

    prefixSafe(15+8K) <=> forall k<K, m, F(k) != 2^m.

Proof: forward by downward closure and the safe append equivalence; backward by induction from W_0. It follows that **any** equality F(k)=2^m, even one beyond a hypothetical earlier source failure, certifies that a real first failure exists at an index i<=22+8k. From monotonicity F(k)>=364+95k,

    i <= 22+8k < 364+95k <= 2^m.

Consequently, a proof of eventual avoidance for all exponents m>M implies the dichotomy: either the original source never halts, or its genuine first failure occurs before 2^M. A small equality is independently sufficient for the second alternative. Agent8's PrimitiveClock.md paper-level bound, if fully certified and transported to each literal, makes M=2^62 sufficient for weighted comparison below the accepted champion (see that document's score inequality). Thus the mathematical target for the 16 G16 literals is weaker than nonhalting: either a single equality of moderate exponent, or all-exponent avoidance above the champion-scale cutoff. This is not a new unconditional Cover. ChargeFiniteDecision.lean is a candidate formalization of the finite equivalence and dichotomy; it is not yet CI accepted. In particular a candidate equality above M is not enough to claim a weighted Cover.

## A compact independent exact gap certificate

ChargeRope.lean introduces SingleCharge and PairCharge, indexed certificates over the existing G16 rope kernel. In the pair certificate only the *shorter* word's grouped transfer is checked at each layer. If the extra centered value is a and the shorter transfer gives x,b, propagate a'=(a+x+2b)/2 on an even branch. The current charge of the longer word is then (x+a)/2. On the first odd branch the words coalesce; use a single tail certificate thereafter. The odd current charge is (2(x+2b)+x+3a+3)/2. Thus the two full charges use exactly one compressed word tower and scalar arithmetic, including if either word had a hypothetical first-six. Strict monotonicity makes a single adjacent bracket an all-k exponent exclusion.

The generator generate-charge-gap.cjs uses the existing checked rope grammar and writes separate word/eval modules plus a scalar PairCharge derivation. No native_decide or proof assumptions are emitted. Example:

    node generate-charge-gap.cjs /tmp/g16-gap 1076921348916 85 86

The exact bracket independently agrees with the prefix index:

    k = 1076921348916
    F(k)   = 37525632812039197085925376
    F(k+1) = 84253504397988966549588763

Both 2^85 and 2^86 lie strictly inside this one gap. The generator emitted 88 Lean files, 1,280,677 source characters, with 4,223 checked-transfer candidates and 43 layers. This gives paper-level exact global exponent exclusions under the proved monotonicity theorem, but is not yet a kernel-accepted instance; no new numerical orbit frontier is claimed. The small generated ChargeGapSmoke.lean checks two exponents 10,11 from k=2, with endpoints 848 and 2247 and five layers. It is included so the next CI closure can test the actual generator constructors, not merely generic lemmas. Larger output is reproducible and is deliberately not checked into git.

Source acceptance status: AppendHazard.lean accepted run 46804141698; AppendRoot.lean accepted run 46805835858. ChargeGrowth first run 46806829801 failed due to Lean namespace/recursion/arithmetic tactic errors; revised commit 17412d4268376a2d5e84bed0826411b169ea5c9c queued as run 46809332678. ChargeRope, PrefixChargeIndex, ChargeFiniteDecision, ChargeSourceClock, ChargeGapSmoke not yet accepted. All numerical and paper results remain separate from this source status.
