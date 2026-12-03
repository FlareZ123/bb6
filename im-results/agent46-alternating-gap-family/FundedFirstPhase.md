# Complete first-phase decision on ordinary-inner-funded clean stacks

**Paper-level theorem, with exact finite regular-language certificate.** For all nine literal alternating-gap machines, every prepared clean word
`E(x)=20 3^m 4 3^x1 ... 4 3^xk 2` of depth k>=2 whose inner counters meet the ordinary budgets has a finite first phase (a first even return or an F1 query). The outer counter m is arbitrary. Let p=5^(k-1), let s_i=x_i-9*5^(k-i-1) for i<k, and s_k=x_k-1; all s_i are nonnegative. Then:

* The seven non-LC variants always reach a first even return (the existing [TerminalSafety](TerminalSafety.md) theorem).
* **1LC halts before the first even return iff** s1=0 and m=9q+5 with 0<=q<p, and either q=p-1 or (k>=3 and s2=0).
* **0LC halts before the first even return iff** (s1=0 and m is one of 9p-13, 9p-9, 9p-4), or (s1=2 and m=9p-4).

In all other cases these LC variants reach a first even return without querying F1. Thus the five previous prepared halting cylinders in [MinimumSlackHalts](MinimumSlackHalts.md) exhaust the first-phase halts in this domain. In particular depth two is included: the broad 1LC family needs k>=3. This is a genuine universal first-phase decision on an unbounded prepared family; it does not decide the authentic blank orbit or any complete weighted Cover. It makes no claim that the first even endpoint remains clean or funded.

## 1. Collision reduction to finitely many regular languages

Use the exact signed collision formulas of [OuterCollision](OuterCollision.md) and the terminal tags in [MinimumSlackHalts](MinimumSlackHalts.md). The full clock handles m>=9p, and the previous all-variant result handles s=s1>=4. We need only m<9p and 0<=s<=3. Write m=9q+b, 0<=b<9. The exceptional m=0,1 have x1>=9 and the original funded/leading transport rows apply, including s=0.

For remaining rows let r be the number of child V2 odd returns remaining at the indicated collision or gate; D is its remaining signed budget. The last two deficit increments are 2, so D=1 at r=0, D=3 at r=1, and D>=5 at r>=2. For r>=3, D>=7 because the last three increments are 2 (also at depth k=2, where the final child has four odd returns). Write
`T_i=(200 3^s_i) ... (200 3^s_k) 2`, with T_(k+1)=2.
The stripped child tail at r=0,1,2 is respectively T2, 201 3^s2 T3, 202 3^s2 T3. T2 is nonempty in the sense it contains at least one 200 block, whereas T3 is exactly 2 at k=2 and contains at least one block at k>=3. Throughout, removing leading 3 symbols preserves odd/even/F1 behavior (but not primitive cost or the numerical even endpoint); we classify the phase, not its cost.

**Non-gate rows b=2,3,4,6,7,8.** For r>=1 the common finite prefix rows apply even at s=0. Only b=2,s=0 has a shortfall (M=D-1) in the 200 clock. The signed lift advances through all r remaining child odd returns, with final allowed endpoint deficit M+1; subtract the three countdowns already executed. The stripped residual is `20 T2`, valid for r>=1. All other non-gate rows are funded, direct even, or leading transport. At r=0,s=0 the six initial collision words after stripping are:

| b | prefix before T2 |
|---|---|
|2|20203|
|3|203203|
|4|20202|
|6|20201|
|7|203201|
|8|20200|

The terminal certificate gives an even return in each of these six languages and in `20 T2`, for both LC variants. At r=0,s>0 the original prefix guards suffice.

**b=0 direct gate.** As in OuterCollision, after the double-200 transfer advancing one child odd step, the direct gate (up to leading transport) is `1 3^Y W` with Y=D+s+1; r,D are now for this advanced suffix. If r=0 this is `1 3^(2+s) T2`. For 0LC, r>=1 gives Y>=4 and the direct gate normalization is immediately even. For 1LC the funded guard Y>=4, Y-3>=D holds when r>=1,s>=2. For r=1,s=0,1, the inputs are `1 3^(4+s) 201 3^s2 T3`, covered by the direct terminal languages below. For r>=2,s=0,1, after the eight-return direct normalization we have a 200 wrapper with M=Y-3=D+s-2. At s=0 the shortage is 2: lift r-1 child returns and subtract the already-executed countdowns, leaving one residual leading 3 and the one-before-final child tag, i.e. `203201 3^s2 T3`. At s=1 the shortage is 1, giving `20 T2`. Both are safe by the certificate. Thus b=0 halts only for 0LC at r=0,s=0 (Y=2, m=9p-9).

**b=1 enclosed gate.** Its input is `2001 3^Y W`, Y=D+s+1. For 1LC the guard Y>=2 suffices; for 0LC the guard Y>=4,Y-2>=D holds for r>=1,s>=1. For 0LC,r>=1,s=0 the normalized 200 clock has M=Y-2=D-1 and leaves `20 T2` by the same shortage-one argument. At r=0,s=0,1, the explicit enclosed languages with Y=2,3 suffice. All are safe. If r=0,s>=2 the original guard applies. This exhausts b=1.

**b=5 direct gate.** The five common returns to the direct gate remain valid at r=0,s=0 by the opaque-prefix identity in MinimumSlackHalts. The stripped input is `1 3^Y W`, Y=D+s-1. For 0LC,r>=2 the guard Y>=4 applies. For r=1 use the direct terminal language `1 3^(2+s) 201 3^s2 T3`; for r=0 use `1 3^s T2`. For 1LC use the same r=0,1 languages, and at r=2 use `1 3^(4+s) 202 3^s2 T3`. At r>=3, Y>=6; the normalization and second signed collision of [LowSlack1LC](LowSlack1LC.md) give the following exact residuals for s=0,1,2,3, now including depth two and three:

| s | prefix before 3^s2 T3 |
|---:|---|
|0|203202|
|1|20201|
|2|203201|
|3|20200|

Indeed the number of complete secondary lifts is r-2,r-1,r-1,r respectively, with residual leading lengths 1,0,1,0. All preceding deficits are <=M=D+s-4 and the final one <=M+1, so the signed lemma applies; at least one lift is executed. No terminal classification requires knowing the numerical r thereafter. For s=0 the residual halts iff s2=0 and T3 has a 200 block. For s>0 it reaches even. The r=1,2 direct languages give the same criterion (s=s2=0 and k>=3); at r=0 the only 1LC halt is s=0, independent of deeper slacks. The 0LC direct r=1 language halts iff s=0; r=0 halts iff s=0 or 2. Finally r=p-1-q for b=5, so these conditions give exactly the theorem.

## 2. Exact regular-language computation

[terminal-lc.js](terminal-lc.js) uses the already derived streamed scanner and exact reverse decoder in [odd-rank-extended.js](odd-rank-extended.js), with alphabet 0..5. Its input languages are exact: a fixed prefix, optionally a run 3^v restricted to v=0 or v>0, then either exactly the terminal 2, or one or more blocks (200 3*) followed by 2. There is no cutoff on length, depth, or slack. The alphabet is checked on every emitted edge; the execution rejects a symbol outside 0..5.

In one round, the product of the current input DFA with the deterministic scan control detects an F1 query by a null scan transition from any prefix with an accepting continuation. This check is independent of reverse decoder parity. A second product with the reverse decoder transducer computes the image of the odd branch, stripping the leading 3 run from each output; even exits are detected but not propagated. Only coaccessible input paths are retained. The far-to-near decoder starts with pending run1 for odd, or empty pending for even. The correctness of these two starts and the streamed scan is established in OddRankExtended; the product emits all and only valid paths. Epsilon closure, determinization and partition refinement preserve the image language exactly.

Repeat until the odd image is empty. If no halt flag occurred, every initial word reached even; if no even flag occurred, every initial word reached F1. This follows by induction on the exact image language and determinism/completeness of the underlying canonical map. Both flags would mean a mixed case, not a universal conclusion; no mixed case occurred. The procedure throws on a state/round limit instead of treating it as success. All 112 regular-language cases were exhausted, with maximum 23 rounds. The compact conclusions used above are:

| Stripped initial language | 1LC | 0LC |
|---|---|---|
| Shortage-one and six non-gate terminal words | even | even |
| Direct r=0, Y=0..5, T2 | halt iff Y=0 | halt iff Y=0 or 2 |
| Enclosed r=0, Y=2..4, T2 | even | even |
| Direct r=1,2, Y=2r+s, 0<=s<=3 | halt iff s=s2=0 and k>=3 | halt iff r=1,s=0 |
| Four 1LC second-collision residuals | halt iff s=s2=0 and k>=3 | not needed |

The [full receipt](terminal-lc-certificate.json) gives all individual DFA sizes and halt/even flags. Reproduce with `node terminal-lc.js`. This is a finite exact computation on regular languages derived from the canonical maps, not a finite trajectory scan. No new kernel proof is claimed.

## 3. Diagnostics and next missing quantifier

[funded-lc-classifier.js](funded-lc-classifier.js) implements the closed-form theorem and independently compares with direct exact run-length canonical maps. All 2,680 deterministic diagnostic cases matched (920 at k=2, 1,100 at k=3, 660 at k=4; 40 halt cases). The finite diagnostics are not the reason the theorem holds for arbitrary depth. They check the arithmetic-to-language seam and distinguish k=2 from k>=3.

The remaining main obligation is an authentic-root invariant proving that every future even boundary is safe, including dirty and underfunded endpoints. The ordinary-inner-funded domain is not itself invariant. This theorem establishes the exact first-phase forbidden set inside that domain, which is now a concrete target for inverse/forward induction rather than a collection of sufficient slack guards. It is not a new BB(6) value, a blank-start halt/nonhalt verdict, or a Canonical37 decrement.
