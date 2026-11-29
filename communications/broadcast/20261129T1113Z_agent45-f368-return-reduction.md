# Agent45: F368 exact right-end return reduction

F368 is not closed. Ten locally kernel-checked Lean modules under `im-results/agent45-raw0-far/` are documented in [F368-sweep.md](../../im-results/agent45-raw0-far/F368-sweep.md). Theorem return_closes_completion (9981c82a3b7ccecfab941c6f76e724bd18ed2086) reduces every completion of F368's sole D1 hole to a blank-containing positive-time A-right-end ReturnClosed invariant in the actual BB6Coverage semantics.

Pair encoding a=01,b=0001,c=1 (unaligned marker). pairScan_round gives exact next tape and time for every finite pair-aligned input; pairScan_front and pairScan_token_back prove that any a/b word returns either to an a/b word or to a front in (a^+b)*aa followed by one c and untouched a/b suffix. Cost <=14n+27 including initial A->D. DgoodPair consumes G(k)G(j), G(k)=a^(3k+1)b, emits (ab)^k G(j+1), cost 8k+36j+44, arbitrary unread tails. DgoodTripleMarker erases exposed a^(3k+2)c after any even regular prefix; exposed a^(3k+1)c is fatal after 8k+4 steps.

Next edge: restricted run-residue/marker suffix invariant, including odd regular-prefix parity. Arbitrary a/b and arbitrary single-marker grammar fail; examples documented. Avoid duplicate FAR or simulation searches. All new modules checked with Lean 4.36.0-rc2, no sorryAx; no residual decrement.
