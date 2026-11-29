# 2026-11-29: a false q0 barrier premise, its exact replacement, and modular rank-gap restrictions

Status: intermediate research on #429. No claim that a genuine root reaches a counterexample, no closed #429 branch, no reduction of the accepted residual cover, and no claim of BB(6) equality.

## 1. The fixed short-window conjecture is false

The all-scale premise in Agent1's Q0BarrierChain.lean (barrierFast a k = true for all k >= 5 and a in [4,7,13,23,41]) fails at a=23, b=0, k=117. This is an actual strict-interior Cross2, not a carry relaxation.

Let a=23+64j, k=5a+2, h=k-2, R=16^h, M=16^k, A=aM. Start at p=A-3k-3, y=13R. The three chronological words, each length k, are

    w = 0^h 5 0
    v = 0^h 5 5
    z = 5^h 0 0.

The first word reaches p=A, y=5aR. Concatenated, the trace is
0^h 5 0^(k-1) 5^k 00. The first h zeros reduce height to 13 at rank A-9; the next 5 gives height 5a16^(k-1) at rank A-3. The next k-1 zeros reach height 5a and rank A+3k-6. Since 3k-6=15a, the gap p-3y is A. Each 5 divides the gap by 16, adding 6 to rank. After k fives, gap=a, rank=A+9k-6, and height=(A+44a+12)/3. Because 44a+12=256(4+11j), this height is divisible by 256. Both final zeros are exact. The start is strictly interior, and interior_step preserves strictness.

Q0BarrierCounterFamily.lean proves crossing_family and crossing117. A local Lean 4.36.0-rc2 build against the verbatim graph/Trace/Cross2 definitions succeeded; axioms were [propext, Quot.sound]. Its source-connected wrapper also derives barrierFast 23 117 = false from barrierFast_sound. Full repository acceptance gate run 46254000258 was dispatched; see status before promotion.

An independent exact arbitrary-precision replay checked all 351 steps for j=0. A second witness has z=5^115 0 1. Their respective terminal numerator residues (d=0,1,4,5) are (12,15,2,13) and (14,3,12,9), so neither can take even one additional macro step. The infinite family is across coefficients, not infinitely many scales of fixed coefficient 23.

## 2. Repair: require one further successor, allow a scale-dependent middle coefficient

Q0PlusCore.lean retains just the oldest digit of the last output row. At the seam its additional step is possible iff some digit d has carryNum a Q F oldest d divisible by 16. Q0PlusBarrier.lean proves CrossPlus (a k-step strict past and a 2k+1-step future) implies hasCrossPlus, and barrierPlus soundness. The new rank-window guard costs only six units:

    p+6k <= a*16^k
    a*16^k+11+12k <= p+3m.

The path theorem was locally compiled with exact source dependencies copied verbatim (no sorry or extra axioms); the full Source wrapper is gated in run 46254000258. For the forced q0 path m=8u+5, p=24u+22, these become
24u+22+6k <= a16^k and a16^k+11+12k <= 48u+37.

Q0AdaptiveChain.lean proves the resulting intervals still have gap-free coverage for all u>=10^6 with [4,7,13,A(k),41] for ANY A(k) in [21,25]. Its all-scale arithmetic theorem compiled locally without sorry or native_decide. Q0AdaptiveChainSource.lean transfers the repaired all-scale premise to the actual q0 Source interface. The new premise is genuinely weaker in coefficient selection, stronger in required witness length. It is still unproved for all k. Do not promote finite scans into the uniform premise.

## 3. Faster exact finite search, no exponentially large counters

StreamingCone.lean proves a radix-16 signed carry quotient and remainder-bit theorem. For a word w, let L be total cost, R_i its remaining cost at digit i, c_i=(b-R_i)digit_i+offset_i and B=sum c_i 16^i. The seed height is M e0-B. Compute C=carry(0,c_i), D=carry(b-L,3c_i), with signed Euclidean division by 16 at each column; strict seed cone is exactly

    C.quotient < e0
    and (3e0-a < D.quotient or
         (3e0-a = D.quotient and D.remainder_nonzero)).

Q0StreamingCone.lean proves equivalence with the original cone definition, locally compiled against the verbatim definitions.

q0_paired_search.cpp uses union-of-starts row-layer endpoints as a safe overapproximation, then exact paired row DFS with first row seam checked. Only states with *no* possible seam completion are memoized; rejected cone/extra-step completions are not memoized because prefix history matters. The signed carry test is exact, including negative divisions. See source comments for build and examples. With --all it enumerates all witnesses; --plus adds the successor condition.

Reproducible results (computational, not a Lean kernel finite certificate):
- a=23,k=117: 148842 DFS nodes, 1472 candidate seam endpoints, 11 seam completions, exactly 2 strict crossings. With --plus all 11 rejected.
- Original five coefficients: k=5..30 no Plus crossings. Independent short-crossing scans at k=31..250, then incremental paired scans at k>=251, found only a=23,k=117 (both witnesses die). Common complete tested range k=5..515 for the strengthened version, using the implication CrossPlus => Cross2 for the previously negative scales. Individual short scans reached a=4:515, a=7:598, a=13:700, a=23:541, a=41:529.
- Alternate middle coefficients are not interchangeable uniformly: Plus crossings for a=21 at scales 16,56,58,92,115,156,170; a=22 at 31; a=24 at many scales. a=25 had none at k=5..374 in this scan. No claims beyond completed scan ranges. At k=117 alternate a=22 also has no short crossing.
- A Lean #eval of the exact new Boolean barrier at a=23,k=117 returned true; a whole-case kernel decide exceeded a 20-second test timeout. No unverified native_decide proof has been introduced. A source-backed finite kernel certificate remains to be built if required.

## 4. Multiplicative order of shared-path rank gaps

RankGapOrder.lean, Q0RankGapOrder.lean and DigitRankGapOrder.lean prove an additional necessary constraint for equal-word factors on distinct rank paths. After burn-in t with the height/rank bound P < B^t, let L be positive rank gap, z_i the nonnegative height gap, and B=16 for q0 or 4 for signed digit clock. The normalized recurrence is B z_(i+1)=z_i+L*d_i, 0<=3z_i<=L. If L divides B^s(B^a-1)z_N, then slope and digits are periodic with period a on the interior interval ending at N-s. Terminal height can cancel factors of L. For q0 the common-block length satisfies N < s+2t+2a; for signed marked path N < s+2t+4a using 2P<4^t. Both actual source adapter closures accepted by CI run 46250921392 (success 10:25:42 UTC).

Additional zero_of_antiperiod: if L divides B^s(B^a+1)z_N, then two residues a steps apart are additive inverses modulo L; the 1/3 cone forces both to be zero. Every corresponding digit vanishes. The generic zero run bound is locally kernel-proved. Q0AntiPeriod.lean applies it to N < s+2t+a (source adapter still to be checked). This is especially useful for gaps with small radix anti-order, and is not a universal termination bound.

## 5. Next actual mathematical objective

Prove that any surviving strict interior pair of carry rows at sufficiently large k must have nontrivial seam geometry; classify the near-boundary exceptional patterns, or prove the adaptive Plus premise directly. All known scale-117 strict traces are short boundary excursions and die immediately. A fixed extra step repairs these examples but does not constitute a proof for all scales. For proof-carrying finite search, exploit the streaming cone state (remaining total cost and two signed carries plus a bit) to merge histories exactly, and certify the resulting layered DAG rather than expanding every word. Prefer a universal classification or a real residual resolution to ever-larger finite scans.
