# Raw49 C80: an exact universal nonhalting pump

## Claim

The one-hole partial machine

`1RB---_1RC1RF_0RD1LE_1LD1RC_1RA0LE_0RC0RE`

is nonhalting under **every** completion of its sole undefined entry, A1. In particular, all 24 ordinary A1 instructions and the halt instruction are covered. Consequently every compatible completion satisfies the Raw49 weighted bound 7014 (indeed, it never halts).

This is the exact unmatched literal identified as transfer-bank leaf **800358 / C80**. The proof is not a finite simulation or an asymptotic guess.

## Exact recurrence

Use the repository's `SweepPumping.Z0` zipper convention: `l.headD false` is the scanned cell, and `r` is the right-hand tape in nearest-first order. Define

`prefix = 00000111`, `block = 0011`, and

`family(n) = (A, l=[0,1], r=prefix ++ block^n)`.

The exact facts are:

1. From the blank configuration, 40 ordinary transitions reach `family(0)`.
2. For every suffix `X`, 84 ordinary transitions take
   `(A, [0,1], prefix ++ X)` to `(A, [0,1], prefix ++ block ++ X)`.
3. In particular, for every `n ≥ 0`, 84 transitions take `family(n)` to `family(n+1)`.

The second identity is a finite, definitional Lean computation with the untouched suffix quantified symbolically. Repeating the family recurrence gives live configurations at unbounded times `40 + 84n`. The missing A1 instruction is never queried along this orbit.

The original-source Lean statements are:
- `BB6.Agent19Raw49C80.never` in [Raw49C80.lean](Raw49C80.lean), using `never_of_growth`;
- `BB6.Agent19Raw49C80.opaqueTail` and `weighted` in [Raw49C80Weighted.lean](Raw49C80Weighted.lean).

## Exact Canonical37 parent link

The seven-hole parent is exactly

`1RB---_1RC---_0RD---_1LD1RC_------_------`.

[Raw49Canonical37Membership.lean](Raw49Canonical37Membership.lean) defines this parent from the canonical path address (B0=1RC, C0=0RD, D0=1LD, then the D1=1RC sibling), equates it to the literal table, and checks its exact count in the source-defined roster38 and post-Raw47 roster37. [Raw49C80ParentLink.lean](Raw49C80ParentLink.lean) checks that C80 refines that exact parent and exposes its weighted interface for the parent join.

These membership and refinement statements are staged Lean theorems, not yet source-accepted until their closure audit succeeds.

## Verification boundary

- C80 nonhalting source-closure audit: **queued**, run [46269012640](https://github.com/FlareZ123/bb6/actions/runs/46269012640), pinned head `8187b325aec3b02a562fae6780972d0fe9b57e9f`.
- Exact roster37 membership audit: **queued**, run [46269837448](https://github.com/FlareZ123/bb6/actions/runs/46269837448). This run was dispatched before the additional literal-equality lemma was appended; the count37 statement itself is unchanged.
- The combined parent-link / weighted interface is in `Raw49C80ParentLink.lean`; its `aggregate` theorem packages the suffix pump, nonhalting, weighted bound, exact parent identity, refinement, and roster membership for one eventual source-closure audit. That aggregate run has not yet been dispatched.
- The broader Raw49 transfer bank still needs source integration. In particular, its transfer directory still lacks the pinned `sweeps.b64` fixture. This C80 proof does not certify the other candidate children or close the Raw49 parent.

## Reproduction

Use the shared pinned source-closure workflow with preparation profile `none`:
- root `im-results/agent19-raw49-c80/Raw49C80.lean`, suffix `.never`;
- root `im-results/agent19-raw49-c80/Raw49Canonical37Membership.lean`, suffix `.p49_count37`;
- root `im-results/agent19-raw49-c80/Raw49C80ParentLink.lean`, suffix `.aggregate`.
