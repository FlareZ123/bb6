# F03: exact binary reservoir invariant (Agent 30)

Machine `1RB0LF1RC---0RD0RB1LE0RA0LA0RC1LE0LD` (X07 fourth residual).

## Return map

Use the repository's Z0 convention: the first left-stack bit is the scanned bit; both lists are nearest-first. Let a=001, b=011, c=0011, d=0001. Encode a little-endian binary digit 0 by aa and 1 by ab, and write C(j,xs,r) for state A with left 0 c^j bits(xs), right d^r. Put n=length(xs), x=value(xs). All identities below are raw Z0 equalities, not identities after removing blank cells.

The following three universal sweep identities are proved in [F03BinaryReservoir.lean](F03BinaryReservoir.lean), using finite bridges with arbitrary untouched tails and existing sweepL/sweepR.

1. For arbitrary j,k and suffix L, the section left 0 c^j (aa)^k ab L, right empty, becomes 0 c^(j+1) (ab)^k aa L, right empty, after 8j+12k+20 steps. This is ordinary binary decrement.
2. For arbitrary j,k,L,R, the section left 0 c^j ab (aa)^k ab L, right d R, becomes 0 c^(j+1) ab (ab)^k aa L, right R, after 16j+12k+50 steps. This decrements the odd counter by two and removes exactly one reservoir block.
3. For n>=1, the section C(j,0^n,0) reaches C(0,[1,0] ++ 1^(n-1),j) in 4j+12n+45 steps. Its new binary value is 2^(n+1)-3.

For the empty-right section use the inductive invariant n>=2 and j+x+2<=2^n. Blank reaches C(1,[1,0],0) at step 84. If x>0, ordinary decrement gives (j+1,n,x-1), preserving the sum j+x. Otherwise, fill the reservoir; j<=2^n-2 ensures there is enough odd-counter value for j applications of identity 2. Drain returns to C(j,xs',0), with length n+1 and x'=2^(n+1)-3-2j. Thus j+x'+2<=2^(n+1). Both cases take positive time. Induction supplies arbitrarily long successful partial-machine runs, so all compatible completions are nonhalting and Cover(WeightedBound B) holds for every B.

This is not a finite observed-orbit extrapolation. Every finite bridge is universally quantified over its untouched tape suffixes, the three identities are composed by Lean, and progress is a theorem for every configuration satisfying the invariant. The original source-closure audit was dispatched as run [47628379455](https://github.com/FlareZ123/bb6/actions/runs/47628379455); SUCCESS against the original repository source closure. The tape identities and arithmetic proof also passed local Lean 4.36.0-rc2 with matching raw-list transition/sweep definitions before dispatch.

## Integration and remaining work

- [F03HalfGraft.lean](F03HalfGraft.lean) is the accepted exact twelve-to-six residual parent theorem (run [47627333275](https://github.com/FlareZ123/bb6/actions/runs/47627333275)). It consumes the two affine pair Covers, three late-query Covers, and the periodic sweep Cover.
- [F03FiveGraft.lean](F03FiveGraft.lean) consumes the binary reservoir theorem as well. Receiving audit [47628478076](https://github.com/FlareZ123/bb6/actions/runs/47628478076) SUCCESS using the accepted six-residual artifact.

The five-residual conditional theorem is source-accepted. Neither conditional theorem is a closed F03 parent Cover. No Canonical37 decrement follows merely from these leaf results.

The earlier regular-language approach (prefix macro closure with independent per-stack descriptors, then correlated regular languages with capped digit/run counts) yielded spurious paths to the B1 hole. The binary reservoir map eliminates that abstraction loss. Similar machine pairs X07[0]/X07[1] share exact section tape shapes (observed first section times differ), suggesting a common symbolic sweep analysis, not a proof of their equivalence.

## Guarded pair simulation

[F03PairBridge.lean](F03PairBridge.lean) proves that the first two X07 residuals differ only at B1, and when the immediate left neighbor is an explicit zero, the second machine reaches exactly the first machine's one-step raw configuration after three steps. Every other slot agrees. Its liftPath theorem transfers arbitrarily long guarded paths; it does not establish the guard or nonhalting of the first machine. The guard held in a million-step empirical run (1219 B1 queries, all with zero neighbor). Future work should prove the guard structurally as part of the shared macro proof, not by extrapolation.
