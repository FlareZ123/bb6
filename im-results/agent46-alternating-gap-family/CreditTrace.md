# Exact first crossing on a compressed odd phase

**Scope:** all nine canonical maps, with an arbitrary inner-funded mixed stack, one arbitrarily underfunded wrapper, and arbitrary further actual-peak-funded wrappers. All intermediate canonical states, primitive costs and gate multisets are now random-access, not just the first-event endpoint. The exact first credit failure of a further wrapper is computed even on a nonmonotone deficit profile. This is a new compositional mechanism for simultaneous deficits; the continuation after the new collision is not yet a full symbolic classification or root decision.

## Trace algebra
A trace T of r odd returns supplies at(t)=(G_t,C_t,gates_t) for every 0<=t<=r and rangePeak(a,b)=max_(a<=j<=b)(3j+1-ell(G_j)). The initial cost and gates are zero. Concatenation is checked at its exact word seam, adds costs/gates, and translates each piece's deficit by 3 times its starting time. Slicing subtracts the starting cost and gates and translates the range peak by minus 3 times the slice's start. Shifting every word by H leading threes changes cost by 10Ht, leaves gates intact, and subtracts H from every deficit (negative shifts require a sufficient initial leading run, which is preserved by all odd returns). These identities are exact for arbitrary BigInt times.

A funded trace already has random access from MixedDirtyClock. Its leading increments are 1 or 2, so every interval maximum is at its endpoint. The same holds for a complete or partial five-block lift. For a virtual wrapper with outer leading N and credit M, time t=5a+d uses child time k=a+[d=4]. Strip ell_k from the child word, prepend the phase tag (20,202,201,200,21), and insert counter M-3a+ell_k-[d>0]-[d=4], preceded by N+6a+d threes. The exact cost is

    C_k + a(50N+10M+254)+135a(a-1)+fee(d)
    fee(d<=3)=d(10N+60a+35)+5d(d-1)
    fee(4)=40N+210a+10M+179.

The gate multiset is precisely that at child time k. This follows by the three countdowns, the 200 transport and the 21 prestep. The fourth-return clock includes the child step already. The three final countdowns are allowed only if the child endpoint has positive credit.

In MixedDirtyClock.firstEvent(...,true), the initial maximal synchronized prefix is recorded as one such lift; direct odd moves are singleton pieces. The finishLead continuation is a shifted funded child slice, with extra 4 charged at its first step in the 212 case. Its initial downward deficit jump is retained; afterward deficit increases, so any interval maximum is at one of its endpoints. The finish200 path is a virtual wrapper sliced after its first three countdowns. The same pieces cover a second partial 200 clock before bounded direct completion. These are precisely the already-proved first-event branches, with no simulation beyond their bounded terminal moves. Rephasing uses the exact prestep or countdown slice. Thus the number of compressed pieces per collision remains bounded independently of run magnitudes and depth.

## First crossing
Let a normalized child trace have D_j=3j+1-ell_j. For M>=1 let j be the first D_j>M (if no such j, all r blocks are legal). The exact maximal number of blocks satisfying the signed lift guard is

    k=j       if D_j=M+1,
    k=j-1     if D_j>M+1.

For M=0 it is zero. Indeed before every block the available run M-3i+ell_i must be at least one, and at its endpoint it may be zero. At the first violating state the endpoint is legal exactly when its available run is zero. A later recovery cannot undo an earlier failed before-step guard. Binary search the monotone prefix maximum, not the potentially nonmonotone D_j. This uses O(log(r+1)) prefix-peak queries, each over compressed pieces, not r return queries. The exact collision word and clock follow by wrap(T,M,0,5k). This is a guard maximality theorem, not an assertion that the machine halts at a guard failure.

## Reproduction
Run node test-credit-trace.js. Exact direct comparison results: {"profiles":300,"points":276051,"ranges":13350,"crossings":13350,"outer":590,"huge":9,"largest":"7370725751311327027957133007"}. The huge checks use depth 40, slacks 10^70, and nontrivial outer collisions; their full phase and first-crossing queries use the compressed formulas, not enumeration. Direct comparisons check all intermediate words, costs, gates and peaks, and sampled interval peaks and first crossings. The code imports the existing exact canonical maps; no new source-Lean acceptance claimed.

Next: classify/accelerate the residual after this additional underfunded collision, including arbitrary dirty continuation, and use the exact phase relation to constrain authentic even ancestry. A complete literal decision is not implied.
