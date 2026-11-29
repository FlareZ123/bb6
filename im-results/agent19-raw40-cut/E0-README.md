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
The sixteen-child bank has common bound 20,938 and proposed conditional
residual count 58 (`Raw40E0Sixteen.lean`,
`Raw40TenFamilyE0SixteenCount.lean`). Adding the discovery-closed 0LF
child gives the stronger seventeen-child candidate
(`Raw40E0SeventeenLF.lean`) at the same sharp bound, with proposed
conditional residual count 57; original-source audit 46286855327 is pending.
Five further individual exact child audits have passed since E0Eight.
The 1LA attaining witness proves sharpness of the candidate common bound.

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
| 0LE | 0RC | 3131 | 2831 | 2455 | 372 | 0 | 3 | 1 | accepted 46254297064 |
| 0LE | 1LB | 20041 | 2337 | 1907 | 425 | 2 | 0 | 3 | accepted 46254907125 |
| 0LE | 0LB | 6253 | 2694 | 2148 | 538 | 0 | 0 | 8 | accepted 46255786319 |
| 0LE | 1RD | 1574 | 2933 | 2554 | 372 | 4 | 0 | 3 | corrected 32-one witness; source re-audit 46285539740 pending |
| 0LE | 1RC | 9465 | 2866 | 2475 | 384 | 0 | 0 | 7 | accepted 46257280062 |
| 0LE | 1LA | 20938 | 3499 | 2959 | 531 | 0 | 0 | 9 | accepted 46258031869 |
| 0LE | 1RF | 718 | 5723 | 5546 | 173 | 4 | 0 | 0 | candidate exact root prepared |
| 0LE | 0LA | 5992 | 3503 | 2932 | 558 | 5 | 1 | 7 | source re-audit 46285493220 pending (46276325011 stopped before Lean at stale workflow validation) |
| 0LE | 0LF | 2214 | 3309 | 2991 | 315 | 0 | 0 | 3 | exact child + E0SeventeenLF 74→57 audit 46286855327 pending |

E0Four was accepted in [46191252714](https://github.com/FlareZ123/bb6/actions/runs/46191252714).
The sixteen-child bank has complete frozen open-ID partitions; individual
source acceptance is recorded in the table. The 0LF child is now the
seventeenth child in E0SeventeenLF. E0NineLF was an earlier attempt to
test 0LF against E0Eight alone and is superseded by the full-bank join.
No unaccepted aggregate count is treated as an established frontier
reduction.

## 0LE / 0LF: seventeenth-child exact cover candidate

The partial table is `1RB0LE_1RC---_0RD---_1LD1LA_0LF---_------`.
Its frozen recipe partitions all 3,309 open leaves exactly once:
2,991 reusable FAR codes, 315 compact DFA certificates, and three late
queries. The exact witness reaches the first halt query after 2,213 ordinary
moves with zero delay, so the candidate exact weighted maximum is 2,214.
The open and tree hashes are
`a05b4850b722ab809385a31e1b249d40fc27039847e51dfb87bc95b6ea086969`
and
`2f6045d43a2b1e5ca11107e9b2e159645d0d3129f3d4e64394c3e8df25ce1add`.
The exact child theorem is in `Raw40A0LEE00LFExact.lean`; recipe:
`e0-0LE-0LF-recipe.json`.

The 0LF child is now composed with the full E0Sixteen candidate bank
in `Raw40E0SeventeenLF.lean`; the count root
`Raw40TenFamilyE0SeventeenLFCount.lean` attempts to prove a conditional
74→57 residual reduction at the sharp common bound 20,938. The original
E0NineLF runs 46285955203, 46286136548, and 46286294360 failed at source
indexing because the accepted E0Eight artifact did not provide source text
for generated module `Raw40A0LEE00REAll`. The revised workflow now
materializes the eight E0Eight child sources as well as the nine new child
sources before compiling the aggregate. Run 46286855327 uses that revised
workflow and audits `source_accepted_v2`. The 57 count remains a candidate
until this source audit succeeds, and any resulting frontier reduction
remains conditional on the separate ten-family parent soundness theorem.

## 0LE / 0LA: arbitrary-carry proof and exact weighted candidate

The remaining open ID 1587, `1RB0LE_1RC0RF_0RD---_1LD1LA_0LA1RD_1LE1RB`,
is resolved by [Raw40E00LA1587.lean](Raw40E00LA1587.lean). At blank-left
A configurations the right word is (0011)^(n+1) followed by a GoodTail.
An arbitrary right sweep transfers each repeated block to 0111; the
base-four digits 0000, 1110, 0001, 1111 are incremented by a two-cell
carry. The inductive `carryDigits` theorem handles arbitrarily many
overflow digits, including the implicit-zero terminal digit. The return
sweep restores the block prefix, increasing its count on even-to-odd
transitions. Every GoodTail has a positive-cost successor and the blank
entry occurs after eight moves. Hence every compatible completion is
nonhalting. Local Lean 4.36.0-rc2 preflight using hash-identical
SparseZipper and SweepPumping sources with a minimal equivalent raw
semantics core reported only propext and Quot.sound for carryDigits,
stepGood and never. The first original-source attempt, 46276325011, stopped in workflow root validation before Lean compilation. The corrected workflow now includes this root; the fresh original-source audit is run 46285493220.

The 3,503 canonical open IDs are partitioned exactly once in
[e0-0LE-0LA-recipe.json](e0-0LE-0LA-recipe.json). The largest late witness
is ID 1985: `1RB0LE_1RC1LF_0RD0RC_1LD1LA_0LA0LB_HHH0LA`,
5,990 ordinary moves, final halt query and one blank delay. Its weighted
score is 5,992. The exact witness trace passed local Lean; the candidate
upper bound awaits original-source closure.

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

The earlier candidates use original-source exact roots and frozen
recipes. The 0RC symbolic proofs (1940 binary counter, 2257 unary
recurrence, 2622 digit grammar) now passed source audit 46254297064. The 1LA witness `1RB0LE_1RC1RC_0RD0RF_1LD1LA_1LA1RE_HHH0RE`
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
58 residuals until the complete aggregate and count theorem compile,
and do not claim a Raw40 or global Cover until all other residual
branches and the parent soundness are discharged.

Earlier detailed per-child derivations, exact witnesses, audit IDs,
and the symbolic methods are preserved in
[E0-README-history-20261129T1205Z.md](E0-README-history-20261129T1205Z.md).
