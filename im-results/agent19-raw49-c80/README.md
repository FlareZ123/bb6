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

The two exact facts are:

1. From the blank configuration, 40 ordinary transitions reach `family(0)`.
2. For every `n ≥ 0`, 84 ordinary transitions take `family(n)` to `family(n+1)`.

The second identity is a finite, definitional Lean computation with the repeated suffix left symbolic. Thus it is a universal recurrence, not a collection of checked repetition counts. Repeating it gives live configurations at unbounded times `40 + 84n`. The missing A1 instruction is never queried along this orbit.

The original-source Lean statement is `BB6.Agent19Raw49C80.never` in [Raw49C80.lean](Raw49C80.lean), proved directly with the repository's `never_of_growth` theorem.

## Verification boundary

- The literal table and the 40/84-step recurrence are explicit in the Lean source.
- Original-source Lean closure audit: **queued**, run [46269012640](https://github.com/FlareZ123/bb6/actions/runs/46269012640), pinned head `8187b325aec3b02a562fae6780972d0fe9b57e9f). Do not call this source-accepted until the run succeeds and the `.never` axiom profile is inspected.
- The reconstructed Canonical37 index lists Raw49 as retained, with exact parent table `1RB---_1RC---_0RD---_1LD1RC_------_------`. The index labels itself reconstructed and not kernel-certified; this local theorem does not by itself establish source-level global roster membership or remove a Canonical37 obligation.
- The broader Raw49 transfer bank still needs source integration. In particular, its transfer directory still lacks the pinned `sweeps.b64` fixture. This C80 proof does not certify the other candidate children or close the Raw49 parent.

## Reproduction

Run the shared pinned source-closure workflow with:

- root: `im-results/agent19-raw49-c80/Raw49C80.lean`
- theorem suffix: `.never`
- minimum theorems: `1`
- preparation profile: `none`

The source imports the tracked `SweepPumping.lean` dependency and prints the axiom profiles of the entry, growth, and nonhalting theorems.
