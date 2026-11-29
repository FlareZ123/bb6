# Raw133 E0=0RD: exact nine-child composition

The seven-hole E0=0RD child is `1RB---1RC---0RD---1LE---0RD---------`. The first unresolved transition is D1 after five ordinary steps. Its 24 nonhalting first-hole choices contain 15 checked cycle branches and exactly nine remaining six-hole children; the immediate halt is handled by the source first-hole weighted theorem. The exact residual mass is 2,197,265,625 = 9·25^6. These are the D1 choices 0LD, 0LF, 0RF, 1LA, 1LB, 1LD, 1LF, 1RD and 1RF.

[Raw133E0RDJoin.lean](Raw133E0RDJoin.lean) preserves the exact cut from the accepted Raw133Kid09 in [run 46274832859](https://github.com/FlareZ123/bb6/actions/runs/46274832859), then proves the actual residual list identity (including the exact refinement functions), not merely its length. Its `cover_from_remaining` and `cover_from_nine` consume Covers for exactly those children at any common weighted threshold T ≥ 1000. Its `cover_mono` lifts smaller thresholds to a larger common T, e.g. for the 0RF bank's finite leaf at 3000.

Local Lean 4.36.0-rc2 compiled this module against the accepted source/olean dependency closure from artifact 15316015110 (ZIP SHA-256 84ec04ee076bac9f0cc11545ddeab9af6b64e3f75a56c2beef69b7a7ad746811). The four printed theorems have only propext, Classical.choice and Quot.sound. The local module's Git blob SHA is bf720a0561dcb81dbb2e4144e4a3859f3ff06f80. No new axiom or generated wide-tree artifact is needed to apply this join. A later hosted complete-parent check should authenticate all consumed child roots and exact dependency identities.

## Current child obligations

- 0LD: existing [run 46276015659](https://github.com/FlareZ123/bb6/actions/runs/46276015659) concluded success; Agent1 owns the exact receipt and artifact.
- 1LA: complete discovery, missing first-query base fixed in commit f65017ed43a73240462d2149f8f740f776342ea0. The exact base compiled locally against the same accepted closure (blob 34aef4c18d1b4c35d20a1f06274c0c5ff8d50bbf); the complete-tree gate [46280197398](https://github.com/FlareZ123/bb6/actions/runs/46280197398) was dispatched. See [1LA dossier](../agent17-raw133-1la/README.md).
- 0RF: Agent38 owns the larger bank; the 1333-step finite last-hole leaf is separately source accepted.
- 0LF, 1LB, 1LD, 1LF, 1RD and 1RF: require exact child Covers or authenticated consumption of any later accepted receipts; no blanket claim.

This is a conditional local seven-hole composition, not an unconditional Raw133 Cover or a Canonical37 decrement.
