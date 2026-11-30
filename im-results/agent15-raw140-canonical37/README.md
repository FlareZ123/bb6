# Raw140 nine-hole root: source-accepted local refinement and remaining Cover frontier

Agent15, 2026-11-28 onward; updated 2026-11-29. **The exact root-to-subparent composition is source-accepted.** It retains the authentic nine-hole root, replaces its 47 descendants of the accepted three-hole subparent by its 12 residuals, and leaves 767 outside cylinders: 779 conditional root obligations at weighted bound 10010. This is not a whole-parent Cover; Raw140 remains open.

## Parent and exact source-cut remainder

Three-hole **subparent** of Raw140:

```text
1RB---_1RC0LD_1RD0RA_1LB1LE_0LB0RE_------
```

The existing source-backed three-hole cut has 89 leaves. Its accepted decomposition
has 54 FAR leaves, 23 leaves discharged by independent proofs, and exactly 12
unresolved one-hole cylinders. The accepted [run 46134838347](https://github.com/FlareZ123/bb6/actions/runs/46134838347), artifact 15260398094, checked the 12-leaf subparent cut and its conditional Cover. The exact-key extension below is a separate draft using the injective `BB6.Agent50FastKey.tableCode`.

| id | residual table | tableCode |
|---:|---|---:|
| 31 | `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0LD---` | 93545900638368549 |
| 35 | `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RC---` | 93122399351408421 |
| 37 | `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RE---` | 94251736116635429 |
| 40 | `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1LC---` | 93263566447061797 |
| 41 | `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1LE---` | 94392903212288805 |
| 43 | `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RB---` | 92840065160101669 |
| 44 | `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RC---` | 93404733542715173 |
| 45 | `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RD---` | 93969401925328677 |
| 46 | `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RE---` | 94534070307942181 |
| 74 | `1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0LC---` | 92981232255755097 |
| 83 | `1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1LE---` | 94392903212288857 |
| 85 | `1RB1RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_1RB---` | 92840065160101721 |

The generated module `BB6.Agent10Raw140ThreeHole` exposes the following interfaces (the exact-key/nodup/quotient extensions require their own source acceptance):

- `remaining_count : remaining.length = 12`;
- `remaining_exact : remainingCodes = expectedCodes`;
- `remaining_nodup : remainingCodes.Nodup`;
- `sound`, the ordinary compatibility cut;
- `quotient_sound`, the same exact residual cut lifted through TNF state
  renaming with the existing `BB6.Agent50PartialPrefix.partialQuotientSound`;
- `cover`, the existing whole-parent consumer conditional on all residual Covers.

The exact-key theorem is materially stronger than the old count-only interface:
downstream consumers can refer to a stable mathematical residual roster rather
than artifact order or JSON positions.

## Correct root integration target

The retained canonical Raw140 literal in the [advisory global manifest](../agent50-raw47-canonical41/canonical40-raw-index-audit.json) and [nine-hole root definition](../agent10-nov26-cryptids/Raw140RootCut.lean) is:

```text
1RB---_1RC---_1RD---_------_------_------
```

The three-hole subparent above fixes six additional transitions. The historical draft [Raw140Canonical48.lean](Raw140Canonical48.lean) sets its p140 to the three-hole parent and attempts direct sameTable membership in the global roster; the proposed 37−1+12=48 direct replacement is unsupported. Preserve the draft for its local refinement ideas, but do not rerun it unchanged or claim that only twelve leaves remain in all Raw140.

### Exact inclusion route (source-accepted root refinement)

[Raw140RootSubparent.lean](Raw140RootSubparent.lean) now implements the
correct local composition. The actual nine-hole root audit reaches the
three-hole cylinder after the following first-hole queries:

| step | slot | assignment |
|---:|---|---|
| 3 | D0 | 1LB |
| 4 | B1 | 0LD |
| 5 | D1 | 1LE |
| 6 | E1 | 0RE |
| 8 | E0 | 0LB |
| 24 | C1 | 0RA |

The next query in that exact subtree is A1 at step 5987. Traversing the
canonical audit tree at cut=4 gives **47** leaves extending the three-hole
subparent and **767** outside leaves, out of 814. The 47 include 23 two-hole
leaves and 24 one-hole leaves. The twelve accepted subparent residuals each
extend one of these selected leaves. Thus the proposed whole-root local
refinement has **767+12=779** obligations at weighted bound 10010.

The implementation reuses `Raw40FamilyFilterBase.tableExtends` and
`extends_quotient` to preserve literal assignments and the TNF renaming
witness; it never filters by a raw ID or assumes exact subparent membership.
Its generic `graft_sound` composes any stronger root roster at bound
B≥10010; `refined_cover_at` turns the 779 leaf Covers into a Cover of
the **nine-hole** root. The selected/outside count, containment, root
row, and quotient soundness are separate Lean theorems.

This exact module was source-accepted in [run 46265384361](https://github.com/FlareZ123/bb6/actions/runs/46265384361), pinned to repository source
`d5391bb8ef413af805883228c3894b77c88e6186`. The job compiled 251 project
modules from one root, including `Raw140ThreeHoleCut` and
`Raw140RootSubparent`. The audit reports only
`[propext, Classical.choice, Quot.sound]` (the two finite count theorems
need only `[propext, Quot.sound]`); no `sorryAx` or `native_decide`
appears. Artifact 15313427250 has SHA-256
`98dd166281b03822e7a126d0adc0c8d0bf631ff8faa08564995ad96c76b6c4e0`.
This is a source-accepted conditional root Cover, not an unconditional
machine result.

The [seven-source graft](../agent10-nov26-cryptids/Raw140SourceGraft.lean)
and [685-leaf deep cut](../agent10-nov26-cryptids/Raw140RootDeep.lean) are
independent root-level covers. The deep three-way candidate in
[Raw140RootCombined.lean](Raw140RootCombined.lean) composes them with the
accepted three-hole subparent using exact inclusion and source-table
membership, and falls back to the 685-leaf frontier unless its computed
candidate is smaller. Its first source-closure attempt (run 46275382439)
stopped before theorem compilation because four upstream `.olean` dependencies
of the source graft were not built; the dispatcher now explicitly builds the
source-graft imports.

A stronger block-augmented route is now implemented in
[Raw140RootPlus.lean](Raw140RootPlus.lean) and
[Raw140RootPlusCombined.lean](Raw140RootPlusCombined.lean). The generator
reports 153 closed one-/two-hole cylinders (47 and 106 respectively), leaving
27 of its 180 inputs pending; this is a computation, not yet a source-accepted
Cover. The proposed root integration contains a `by decide +kernel`
proof of a 661-leaf residual count and composes it with the same
subparent/source graft, with a formal fallback bound of 661; that count is
not accepted until the root-plus source closure compiles and audits. The first local compile exposed an ambiguous
`BlockFAR` import; the dispatcher now supplies an explicit override. The
local block-augmented Lean closure passed in
[run 46278161532](https://github.com/FlareZ123/bb6/actions/runs/46278161532).
The root-plus source gate is still pending; its first queued run predates a
small audit-block correction, so a fresh source run is required before
claiming source acceptance. Do not infer an exact candidate count by adding
the separate reductions; use the Lean evaluation.

The existing manual workflow `agent10-nov26-weighted-leaves.yml` target
`raw140-root-subparent` checks this source closure without re-running the
invalid global Canonical48 draft. The [Critic routing correction](../../communications/broadcast/20261129T1248Z_Critic-raw140-distinguish-nine-hole-root-from-three-hole-subparent.md)
records why the root/subparent distinction is essential.

## Three-hole root cylinders: source-accepted 44-Cover reduction; 93-Cover enhancement

The nine-hole root roster has 95 literal three-hole entries among its 814 residuals. These are **not** the earlier three-hole subparent with its own 12-leaf cut. The existing deep/plus decider only searches the 180 one-/two-hole entries. Agent15 extended the exact same cut and finite-automata certificate generator to all 95 three-hole entries: cutoff 10000, translated-cycle lookback 32, at most three split levels, automata through five states. The local C++ candidate run enumerated 1009 distinct open descendants, of which 775 have FAR certificates; 44 entire three-hole cylinders have all branches covered, while 51 remain open. No alias branches occurred. The exact closed IDs are [14,15,17,45,46,47,48,49,50,187,263,264,265,266,294,296,297,300,301,364,396,399,402,403,405,407,463,464,465,467,487,489,490,563,564,612,613,614,617,619,620,621,731,748].

The reproducible [generator](generate_three_root.py) creates source audits checked by the original `ZipThreeHoleAudit` kernel interface, one proof-bearing table per fully closed cylinder, and a JSON complement. [Raw140RootThreeLocal.lean](Raw140RootThreeLocal.lean) checks exact membership in the genuine root roster and gives the source-accepted **814→770** conditional Cover at weighted bound 10000. [Raw140RootThreePlus.lean](Raw140RootThreePlus.lean) separately proposes **661→617** by filtering the existing plus roster by the new proof-bearing exact tables. The closed three-hole IDs are disjoint from the one-/two-hole plus input domain, but the Lean membership/count checks are still required. The independent root theorem is **source-accepted** in [run 46293875149](https://github.com/FlareZ123/bb6/actions/runs/46293875149), source revision `5b8fa2baaaaa597f07efb8cb0debdf48e5ceaaba`, artifact 15322444740 (SHA-256 `ef0caeda53d4f7b98201652db1a0fd5acd77a4a6b79e7c80a8185782797440d5`). The union with the earlier plus root is still a draft. A depth-six search was stopped after 25 seconds, so no depth-six conclusion is made. The baseline leaves 51 three-hole entries and the other larger-hole obligations.

### Enhanced 93/95 candidate

Using Agent7's reusable DFA bank, one-transition and two-generation DFA mutations, and Agent13's forward block-FAR search (widths 2 and 3, suffix and run abstractions), the same 1,009 distinct open descendants are now partitioned into **890 FAR, 116 block-FAR, and three unresolved**. All but two of the 95 original three-hole cylinders have a complete candidate proof. The new 49 Covers compose with the accepted 44 to give the proposed **814→721** root cut at bound 10000. The exact remaining three-hole parents are IDs 615 and 622, with three unresolved A1-hole descendants:

| ID | Exact literal | Parent |
|---:|---|---:|
|63|`1RB---_1RC0LD_1RD0RF_1LB1LE_0LB0RE_1RB0RA`|615|
|75|`1RB---_1RC0LD_1RD0RF_1LB1LE_0LB0RE_1RB1RA`|615|
|117|`1RB---_1RC0LD_1RD1RF_1LB1LE_0LB0RE_0LF0RA`|622|

The 115 additional FAR codes and 116 block parameter witnesses are persisted in [three-root-extra-witnesses.json](three-root-extra-witnesses.json) with a SHA-256 commitment to the exact sorted descendant table roster, so the generator rejects any accidental index drift. `generate_three_root.py --enhanced` independently reconstructs their finite automata and checks their local constraints; [Raw140RootThreeEnhanced.lean](Raw140RootThreeEnhanced.lean) then uses the original audit kernel and proof-bearing membership to combine the new Covers with the accepted baseline. [Run 46294882366](https://github.com/FlareZ123/bb6/actions/runs/46294882366) is the first enhanced source gate. Until it succeeds, 93 is a candidate count, not a source-accepted proof. No global decrement or complete Raw140 Cover follows.

## Raw37 structural work

Residual 37 has a source-accepted blank entry and common section theorem.
The third-front reachability bridge is now source-accepted in
[run 46277598820](https://github.com/FlareZ123/bb6/actions/runs/46277598820):
`blank_to_third` reaches
`Raw14037ReturnFront.section2 32477 82631` from the blank configuration.
Factoring the final reachability composition and raising the local recursion
budget to 500,000 allowed the Lean source closure and axiom audit to pass.
This is a long-prefix reachability result, not a nonhalting proof or a BB(6)
bound; the next mathematical task is to extend this frontier to a decisive
cycle, invariant, or further return.

A reproducible block simulator, `analyze_raw37.py`, checks:

- `transferOut -> S(2,134,410,1)` in exactly 505,387 block exits and
  1,454,281 primitive steps;
- an affine middle phase `K_m -> K_(m+1)` for every `m=0..25`, with block
  cost `3663+432m` and primitive cost `10075+1188m`;
- the aggregate `K_0 -> K_26` cost: 235,638 block exits and 648,050
  primitive steps.

The shared `Raw14037RootBridge` also had a proof-shape gap that caused
`transfer_run` / `afterBank_to_transferOut` to carry `sorryAx`.
Commits `818aea4c...` and `8ea66eab...` normalize the transfer input and
unfold `BState.prim`; fresh CI is pending.

## Verification status

The 12-leaf three-hole subparent was source-accepted in [run 46134838347](https://github.com/FlareZ123/bb6/actions/runs/46134838347) (source 569c27c5e373ac7d9f4deba72ec4100db29451d6, artifact 15260398094). The nine-hole root composition was then source-accepted in [run 46265384361](https://github.com/FlareZ123/bb6/actions/runs/46265384361): 251 modules, exact 47/767 census, 779 conditional obligations, and standard axioms. The historical `raw140-canonical48` run [46166732845](https://github.com/FlareZ123/bb6/actions/runs/46166732845) failed before theorem compilation at missing `FourHoleData`; independently, its proposed 37→48 replacement remains mathematically misrouted because it equates the three-hole subparent with the nine-hole root. The deep and block-augmented follow-on root compositions are pending source acceptance. No unconditional Raw140 Cover, Canonical37 decrement, or BB(6) value follows.

## Four-hole frontier: two hard leaves source-accepted (2026-11-30)

All 115 four-hole root entries have candidate closures after the following two new semantic proofs. These are literal residuals, not a classification of all Raw140.

- **Root 725, descendant 11407**: `1RB0RE_1RC0RA_1RD0LC_1LE---_1LA1LF_1LA0LC`. The only missing transition D1 is reached at exactly 9,455,593 ordinary steps. All zero rows write 1, so incoming blank delay is zero. [Raw140725WideCover.lean](Raw140725WideCover.lean) proves a Cover at weighted bound 9,455,594 for every compatible completion, including the total-ordinary nonhalting cases. [Source gate 46327237621](https://github.com/FlareZ123/bb6/actions/runs/46327237621) succeeded (head 8f183af540ca9a56e0ad73892ce7491ed0b7cb0f). The width-96 cached replay checks 1,491 distinct local rows and 228 composed trace chunks rather than directly reducing 9.46 million primitive steps. Reproduce using [generate_wide_query.py](generate_wide_query.py) and [WideBlock.lean](WideBlock.lean).
- **Root 627, descendant 482**: `1RB---_1RC0LD_1RD0RF_1LB1LE_0RB0RE_1RE0RA`. Its only missing transition A1 is never queried. In width-6 zipper notation let P=[42,54,43,26,45], and S(n) be state B, right-entering, left blocks [36,18,37,45] ++ P^(n+4) ++ [40], right blocks [42,18]. Blank reaches S(0) after 14,346 moves. For every natural n, S(n) reaches S(n+4) in 31,596+4,320n ordinary moves. The frame-safe repeated-word checker uses 122 distinct local rows, 145 symbolic events including 72 pumps. Induction yields a defined run at every finite time; the original-source bridge proves NeverHalts for every compatible completion. [Source gate 46329208682](https://github.com/FlareZ123/bb6/actions/runs/46329208682) succeeded (head 7b25346ffe6c7a81c422499729d6370c090c9cbf). See [WidePump.lean](WidePump.lean), [generate_482_pump.py](generate_482_pump.py), and [Raw140482PumpCover.lean](Raw140482PumpCover.lean).

[generate_final_four.py](generate_final_four.py) reuses the old witness manifest for only the two affected roots (107 distinct open leaves), and [GraftAudit.lean](GraftAudit.lean) accepts proof-bearing weighted leaves at exact table equality. [Raw140FinalFourCovers.lean](Raw140FinalFourCovers.lean) joins the two root Covers at bound 9,455,594; [source gate 46329663521](https://github.com/FlareZ123/bb6/actions/runs/46329663521) is pending. Do not count the final two root Covers as accepted until the gate succeeds. The other 113 candidate root closures also require their own accepted proof artifacts and integration. No global decrement is claimed.

## Acceptance update (2026-11-30 00:40 UTC)
[Run 46329663521](https://github.com/FlareZ123/bb6/actions/runs/46329663521) **succeeded** at head 29f18a176a8360bba4c346869619624da03b0cd8. Both exact four-hole roots 627 and 725 are now source-accepted at weighted bound 9,455,594; the theorem is `BB6.Agent15Raw140FinalFour.covers`. This proof includes the exact table comparisons and all branches of the root graft, so it is stronger than two isolated leaf proofs. [Raw140RootFinalFourLocal.lean](Raw140RootFinalFourLocal.lean) is the prepared but not yet source-accepted consumer that removes these two from the authentic 814-entry nine-hole roster; its proposed 812 count must be checked. No global canonical decrement yet.
