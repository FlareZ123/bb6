# H231: exact empty-left return through paired deposits

This theorem eliminates a whole class of unbounded A/B trajectories, including arbitrary left contexts. It depends only on the exact [counted sweep rules](CountedSweep.md), not numerical extrapolation.

Take stable A(L,R) with R beginning X^k, k>=2, and **every** Y run even. Write R in maximal X/Y runs. At each current block X^k Y^m, m even, let m=3q+r, r=0,1,2. Contract all q triples by the A3 rule; for r=1 apply A1; for r=2 with a following X run apply A2 and turn B. For r=0,1 continue into the next X run, increasing its effective k by 3 or 2 respectively. At end with pure X, apply ATerm0. The sole exceptional case is a terminal Y run with r=2: this is **terminal feedback** and is deliberately excluded from the following theorem.

## Paired deposits and their reversal

In an ordinary block (including the turning block when nonterminal), define e=q+[r=1]. Since m is even, e is even. If e>0 and effective k>=3, the A scan appends precisely 1^(k-3) 2^e to L. Indeed the first D_k adds the indicated ones and one 2; every later D_3 adds one 2. If e=0 no deposit occurs. If k=2, only possible on the initial block, the first D_2 increments the existing top gap (empty unchanged) and the remaining deposits are 2^(e-1). This odd length is essential.

After the A scan turns B, every ordinary deposit 1^p 2^(2h) is removed without touching the previous left context: each pair 22 is consumed by B2 followed by B1, prepending YYXX at cost 6; each remaining 1 prepends YY at cost2. The total output is

    Y^(2p) (YYXX)^h

and cost 2p+6h. For an initial k=2 deposit 2^(2h-1), the same pair removal leaves one 2; its B2 decrements the incremented prior gap to its original positive value, or simply removes it at the empty boundary. Its output is XX(YYXX)^(h-1), cost 4+6(h-1).

Consequently, **for every positive-gap left word L, every all-even right word R with initial X-run >=2, and every nonterminal-turn or pure-X ending scan, the entire composed sweep reaches B(L,R') with identical left context, no adjacency birth, exact positive primitive count.** Even an arbitrarily high last gap in L is never exposed during this transfer. This is a return to the original *left context*, not a claim that continuing from B(L,R') is safe when that context itself ends in 4.

## Empty-left canonical map

For stable B([],R), start the virtual A([],XXR), add 3 to the primitive clock as in CountedSweep.md. At each scanned even Y block:
- if k>=3 and e=2h>0, emit Y^(2(k-3))(YYXX)^h;
- if k=2 and e=2h>0, emit XX(YYXX)^(h-1);
- if e=0, emit nothing.

Concatenate these emissions **in original scan order**, merging adjacent equal runs. The A clock is 2k+9+15(q-1) for q>=1 contractions, then k=3; residual r=1 adds 2k+7 and sets k=2. A nonterminal residual r=2 emits Y^(2k) X W (W the untouched following suffix) and adds 4k+11; terminal pure X emits Y^(2k+2) and adds 4k+3. Add the B clocks above and the initial3. The result is a complete exact B([],R) -> B([],R') transfer independent of magnitudes except for emitted run count.

Thus the only first-sweep obstruction at an empty-left B root is terminal feedback, which can occur iff the right word ends in a Y run of length 2 mod3 and no earlier Y run has length 2 mod3. Every nonterminal Y run of length 2 mod3 is a stopping barrier for that scan. This is a global unbounded disjunction, not a local tape-window condition.

## Exact stopper-depletion characterization

In half-Y units b=m/2, a stopper has b=1 mod3 and is nonterminal. Let the first stopper be the turning block. Every ordinary block with e=2h and h>=2 generates at least one nonterminal YY run (b=1), including the k=2 initial block. For h=1, k>=3, the emitted first Y exponent in half-units is k-2; it is a stopper iff k=0 mod3. For h=1,k=2 there is no Y emission. A turning block b=1 (e=0) emits a Y run with half-exponent k and is a stopper iff k=1 mod3. A turning block b>=4 emits final Y^6 (half-exponent3) following its ordinary deposit; this final run is not a stopper.

All these emitted runs are distinct from the untouched Y runs: each ordinary nonempty emission ends in XX; the turning output ends in X followed by W, which begins X. Therefore a regular return can destroy the last stopper only if every scanned nonturn block has b=2 or3, the turning block has b=1 or4, and none of the h=1 / b=1 congruence tests just listed create a stopper. The next suffix's X run is incremented by exactly one. This sharply constrains the remaining global question but does not exclude it.

## Limits

The blank root B([],YY) is terminal feedback, so an authentic initialization and terminal-case analysis are required. The exact stable simulation has encountered several terminal feedback episodes and later long sequences of ordinary returns; finite evidence is not an all-time proof. Prepared B([],R) satisfying the even-run grammar can exit the no-adjacency domain under terminal feedback (e.g. R=X^2 Y^6 X^3 Y^2), so dropping that exception would be false.

For the authentic root, either prove the finite prefix map never again enters terminal feedback after a certified initialization, or close all actual terminal feedback cases with a stronger invariant. This result is independent of the upstream tower-jump heuristics and is intended for counted original-source transport. No weighted Cover is asserted.
