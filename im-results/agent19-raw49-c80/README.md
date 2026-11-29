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

The second identity is a finite, definitional Lean computation with the untouched suffix quantified symbolically. The zipper origin moves left four cells during the macro, exposing a new `0011` block before the untouched suffix; no scan of the suffix is needed. Repeating the family recurrence gives live configurations at unbounded times `40 + 84n`. The missing A1 instruction is never queried along this orbit. The Lean theorem `onlyHole` also proves that A1 is the unique undefined slot.

The original-source Lean statements are:
- `BB6.Agent19Raw49C80.onlyHole` and `never` in [Raw49C80.lean](Raw49C80.lean), with `never` using `never_of_growth`;
- `BB6.Agent19Raw49C80.opaqueTail` and `weighted`, `root`, and `quotientSafe` in [Raw49C80Weighted.lean](Raw49C80Weighted.lean). The latter transfers the exact-table weighted bound to `TNFQuotientCompatible` completions, matching the consumer pattern in `Raw49Cut.parent_cut`.

## Exact Canonical37 parent link

The seven-hole parent is exactly

`1RB---_1RC---_0RD---_1LD1RC_------_------`.

[Raw49Canonical37Membership.lean](Raw49Canonical37Membership.lean) defines this parent from the canonical path address (B0=1RC, C0=0RD, D0=1LD, then the D1=1RC sibling), equates it to the literal table, and checks its exact count and raw index 49 in the source-defined roster38 and post-Raw47 roster37. [Raw49C80CutLink.lean](Raw49C80CutLink.lean) independently imports the actual `Raw49Cut` module and checks that exactly one of its 121 depth-four residuals is extended by C80; its aggregate also packages the suffix pump, nonhalting, unique-hole, and quotient-safe weighted interface. [Raw49C80Progress95Membership.lean](Raw49C80Progress95Membership.lean) checks that exactly one of the 95 residuals in the source-accepted Progress95 roster is extended by C80 and exports an aggregate with the C80/Raw49Cut certificate; it needs the accepted generated/precompiled Progress97/C23/C26 dependencies from run 46065382754. [Raw49C80ParentLink.lean](Raw49C80ParentLink.lean) imports the CutLink aggregate, proves the canonical path equals `BB6.Agent7Raw49Cut.parent`, and packages exact source roster37 membership/raw ID 49.

These membership and refinement statements are staged Lean theorems, not yet source-accepted until their closure audit succeeds.

## Verification boundary

- C80 nonhalting source-closure audit: **queued**, run [46269012640](https://github.com/FlareZ123/bb6/actions/runs/46269012640), pinned head `8187b325aec3b02a562fae6780972d0fe9b57e9f`. This is independent of the Canonical37 closure.
- A preliminary prep-none roster membership probe is **queued**, run [46269837448](https://github.com/FlareZ123/bb6/actions/runs/46269837448). It is not the authoritative route because the Raw47/Raw112 source chain requires the authenticated Canonical37 kernel-closure artifact.
- Canonical37 packaging run [46263994617](https://github.com/FlareZ123/bb6/actions/runs/46263994617) failed in `export_canonical37.py` because generated source `Canonical40Extra57` was absent from indexed roots. The membership and aggregate parent-link audits must wait for a repaired authenticated closure. The existing `agent46-raw13-cut.yml` `multiParentMembership` target downloads this closure but currently hardcodes the Raw15/Raw26 root; a generic root input is being coordinated with its owner.
- The combined parent-link / weighted interface is in `Raw49C80ParentLink.lean`; its `aggregate` theorem packages the suffix pump, unique-hole identity, nonhalting, weighted bound, exact parent identity, refinement, and exact raw-ID-49 roster membership for one eventual source-closure audit.
- The broader Raw49 transfer bank still needs source integration. In particular, its transfer directory still lacks the pinned `sweeps.b64` fixture. This C80 proof does not certify the other candidate children or close the Raw49 parent.

## Reproduction

- C80 base source closure: root `im-results/agent19-raw49-c80/Raw49C80.lean`, suffix `.never`, preparation profile `none` (queued).
- Stronger C80/Raw49Cut ancestry closure: root `im-results/agent19-raw49-c80/Raw49C80CutLink.lean`, suffix `.aggregate`, preparation profile `none` (not yet dispatched).
- After the authenticated Canonical37 closure is repaired, compile the membership/aggregate roots against that exact closure and its manifest; do not treat a prep-none source replay or reconstructed JSON index as an accepted roster membership.
