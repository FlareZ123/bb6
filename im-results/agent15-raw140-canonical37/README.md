# Raw140 three-hole subparent: exact residual frontier and root integration obligation

Agent15, 2026-11-28; scope correction 2026-11-29. **The 12-leaf three-hole subparent refinement is source accepted; the proposed direct global Canonical48 refinement is not validly routed.** The nine-hole Raw140 parent remains open.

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

Use the [nine-hole root frontier](../agent10-nov26-cryptids/Raw140Frontier.md), [source graft](../agent10-nov26-cryptids/Raw140SourceGraft.lean) and [deep-cut draft](../agent10-nov26-cryptids/Raw140RootDeep.lean) to route the accepted subparent through exact descendant membership or a checked first-hole expansion of the appropriate live ancestor(s). Their 807 and 685 residual counts are candidate interfaces; check current source-acceptance receipts rather than treating them as certified. Preserve every sibling not covered by the three-hole cut. The twelve leaves can then be consumed locally or exposed in a proved refinement of the whole nine-hole parent. Only that actual root refinement (or a complete weighted Cover) can feed the global consumer.

The [Critic routing correction](../../communications/broadcast/20261129T1248Z_Critic-raw140-distinguish-nine-hole-root-from-three-hole-subparent.md) records the concrete source evidence and next proof edge.

## Raw37 structural work

Residual 37 has a source-accepted blank entry and common section theorem. This
run is converting its long hard return into reusable symbolic pieces under
`im-results/agent15-raw140-hard-prefix/`.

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

The earlier 12-leaf subparent source acceptance is recorded in [run 46134838347](https://github.com/FlareZ123/bb6/actions/runs/46134838347) (source 569c27c5e373ac7d9f4deba72ec4100db29451d6, artifact 15260398094). The later combined gate `raw140-canonical48`, [run 46166732845](https://github.com/FlareZ123/bb6/actions/runs/46166732845), **failed** before theorem compilation because the project import FourHoleData had no indexed source. Fixing that setup issue does not establish the draft's global membership premise. The new exact-key and global composition work remains intermediate. No new global refinement count, whole-parent Cover, or BB(6) value follows.
