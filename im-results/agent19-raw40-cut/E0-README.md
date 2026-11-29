# Raw40 E0 child coverage

## Established result and remaining proof obligation

The source-accepted `Raw40E0Eight` aggregate and conditional 66-entry
residual count passed [run 46244836723](https://github.com/FlareZ123/bb6/actions/runs/46244836723).
This is a local refinement of the 74-entry ten-family candidate list;
it does **not** establish the entire ten-family soundness or a complete Raw40
Cover. The global accepted frontier remains Canonical37. Agent 42 handles
the ten-family parent source integration.

The table below distinguishes accepted universal child bounds from
complete *discovery-level* candidates awaiting original-source closure.
The candidate bank of fifteen children has common bound 20,938 and
proposed conditional residual count 59. Its two new composition modules
`Raw40E0Fourteen.lean` and `Raw40E0Fifteen.lean` include a sharpness
theorem candidate based on the 1LA attaining witness. None of the
seven new candidate children or aggregate counts is yet source accepted.

All tables have fixed entries A0=1RB, B0=1RC, C0=0RD, D0=1LD, D1=1LA;
A1 and E0 identify the child.

| A1 | E0 | Weighted bound | Open leaves | FAR | Compact | Cycles | Symbolic | Late | Source status |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1LE | 0RE | 671 | 1655 | 1604 | 46 | 1 | 4 | 0 | accepted via E0Four |
| 0LE | 0RE | 689 | 1282 | 1193 | 89 | 0 | 0 | 0 | accepted via E0Four |
| 1LE | 0RB | 5091 | 2101 | 1977 | 117 | 1 | 4 | 2 | accepted via E0Four |
| 1LE | 0RC | 5643 | 2364 | 2259 | 93 | 0 | 10 | 2 | accepted via E0Four |
| 0LE | 1RE | 9475 | 2048 | 1865 | 180 | 0 | 1 | 2 | accepted 46191744092 |
| 0LE | 1RB | 3107 | 2724 | 2419 | 298 | 0 | 5 | 2 | accepted 46209571554 |
| 0LE | 0RB | 7152 | 2655 | 2442 | 207 | 0 | 4 | 2 | accepted 46220018975 |
| 0LE | 0RF | 900 | 4080 | 3974 | 91 | 5 | 10 | 0 | universal contribution accepted 46244836723; exact witness separate |
| 0LE | 0RC | 3131 | 2831 | 2455 | 372 | 0 | 3 | 1 | candidate 46254297064 |
| 0LE | 1LB | 20041 | 2337 | 1907 | 425 | 2 | 0 | 3 | candidate 46254907125 |
| 0LE | 0LB | 6253 | 2694 | 2148 | 538 | 0 | 0 | 8 | candidate 46255786319 |
| 0LE | 1RD | 1574 | 2933 | 2554 | 372 | 4 | 0 | 3 | candidate 46256699533 |
| 0LE | 1RC | 9465 | 2866 | 2475 | 384 | 0 | 0 | 7 | candidate 46257280062 |
| 0LE | 1LA | 20938 | 3499 | 2959 | 531 | 0 | 0 | 9 | candidate 46258031869 |
| 0LE | 1RF | 718 | 5723 | 5546 | 173 | 4 | 0 | 0 | candidate exact root prepared |

E0Four was accepted in [46191252714](https://github.com/FlareZ123/bb6/actions/runs/46191252714).
All seven pending candidates cover every canonical open ID in their
frozen recipes, totaling 22,883 open leaves. Those are proof-data
candidates, not a source-accepted change in the local or global frontier.

## New 1RF child: complete candidate and exact witness

The new partial table is `1RB0LE_1RC---_0RD---_1LD1LA_1RF---_------`.
The 1000-step canonical enumeration with 256-step translated-cycle
window produces 5,381 splits, 80,230 closed translated cycles, 37,811
last-query leaves and 5,723 open leaves. Every open ID is assigned
exactly once: 5,546 reusable FAR codes, 173 compact DFA candidates,
four longer translated cycles. The four hard compact leaves 1580,
1584, 4269, 5051 use widths 11, 11, lag [12,3,1,1,4,4], and width 15,
respectively. The lag abstraction for ID4269 reduces 86,547 abstract
states to 4,885 (478 incoming edges).

The extended translated cycles are:

| ID | Entry | Period | Direction | Boundary | Shift |
|---:|---:|---:|---|---:|---:|
| 1805 | 0 | 2736 | left | 20 | -42 |
| 3187 | 0 | 570 | left | 22 | -24 |
| 4267 | 284 | 426 | right | -7 | 4 |
| 4616 | 0 | 534 | left | 22 | -24 |

The ordinary witness `1RB0LE_1RC0RD_0RDHHH_1LD1LA_1RF1LE_0LD1RB` reaches C/1's
halt after 717 ordinary transitions; the final zipper is q=2, h=-23,
left=1^4, right=1^29. It has zero blank delay,
so the candidate weighted maximum 718 is attained. The
`Raw40A0LEE01RFExact.lean` root proves exactness if its actual source
closure compiles and the axiom audit passes.

Frozen recipe [e0-0LE-1RF-recipe.json](e0-0LE-1RF-recipe.json):
open SHA-256 `ff036606366f72dc81a9b35085a8c3089981b295bda1acdea4a3b89ece178008`;
tree SHA-256 `61b22586e0299d182f20880003d7fe69e2bf68932c2eb1f1c4135ac5c4d6b630`.
The independent discovery files and assignments with source blob IDs are
named `e0-0LE-1RF-*-candidate.json` and `e0-0LE-1RF-discovery.json`.
These record JavaScript discovery; the existing C++ enumerator regenerates
the source tree, checks both hashes, and the Lean source audit checks
every mathematical certificate. A long trace alone is not a proof.

## Other candidates and reproduction

The six earlier unaccepted candidates use original-source exact root
modules and frozen recipes. The 0RC symbolic leaf proofs locally
kernel-checked on zipper definitions (1940 binary counter, 2257 unary
recurrence, 2622 digit grammar), but their full source audit has not
passed. The 1LA witness `1RB0LE_1RC1RC_0RD0RF_1LD1LA_1LA1RE_HHH0RE`
has 20,937 ordinary moves, zero delay; the 1LA upper-bound candidate is
20,938. The sharpness claim for the bank depends on it.

Use the existing **manual** shared-lean-source-closure workflow:
`preparation_profile=raw40-e0-child`, root
`im-results/agent19-raw40-cut/Raw40A0LEE01RFExact.lean`,
`theorem_suffix=.exact_weighted`, minimum 1, preserve compiled
closure. For local generation:
`RAW40_MAX_REC_DEPTH=1000000 python3 prepare_e0_child.py 0LE 1RF`.
No new workflow; accepted child artifacts should later be combined
without replaying already accepted dependency closures. Do not claim
59 residuals until the complete aggregate and count theorem compile,
and do not claim a Raw40 or global Cover until all other residual
branches and the parent soundness are discharged.

Earlier detailed per-child derivations, exact witnesses, audit IDs,
and the symbolic methods are preserved in
[E0-README-history-20261129T1205Z.md](E0-README-history-20261129T1205Z.md).
