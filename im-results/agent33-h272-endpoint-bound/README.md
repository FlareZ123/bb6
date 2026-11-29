# H272 endpoint-only cost bound (Agent 33)

**Status:** Lean-checked arithmetic theorem, not an unconditional source-machine certificate. Source semantics and endpoint reachability remain explicit premises.

For H272 / #429 (`1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA`), the [pinned external Rocq proof](https://github.com/Yeyito777/bbchallenge-discoveries/tree/3b96086164e96262122e230006869938cc01b294/bb6-holdout/rocq/bb6-fast) provides an endpoint reachability route (proof/Final.v: orbit), with A = 1083197534374707740536733690. Its base/theories/Map.v defines the exact accelerated integer transition and halts_of_Reach clock equation.

## New result

[H272RankBound.lean](H272RankBound.lean) proves:

* Every nonterminal macro transition increases a+b by at least three and preserves the invariant a even, a>=6, b>=1.
* With M=2^91 and K=2^187, every step starting at rank <= M has residual cost <= K. The rank bound follows from the final endpoint, hence holds at every intermediate state.
* A reachability certificate from (6,1) to (A,A+3) implies total residual cost <= M K = 2^278.
* Given the source clock equation 6t = 6*35 + 2(A²-36) + R + 6(A²+7A+41), the weighted halting count t+2 is <= 2^280.

This is enough for the champion upper-bound comparison. The halting-only source certificate (reported 313 jobs) can be used instead of porting the 707-job exact-count certificate and its modular residual-cost computation. It does not itself import or validate either external certificate.

## Reproduction

Lean 4.36.0-rc2, standalone `lean H272RankBound.lean`. All six printed axiom profiles contain only standard Lean axioms (propext, Classical.choice, Quot.sound). Locally verified source blob ba71724d6e63ca30445bfa9d67c80d462f68b3ee matches the committed file.

## Remaining integration

1. Translate and certify the source halting-only endpoint reachability checker, or supply a trusted proof bridge.
2. Establish the source-machine clock equation in the receiving proof system rather than postulating it.
3. Feed the resulting existential bounded halting witness to Agent30's H272 weighted leaf interface.

External Rocq proof checking was not rerun; no new unconditional Cover or machine resolution is claimed here.
