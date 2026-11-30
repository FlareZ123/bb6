# Raw41 descendant coverage

## 30 November 2026: cumulative local interface and child013 frontier

### Source-accepted cumulative local 122 interface

[Raw41UnifiedGraft.lean](Raw41UnifiedGraft.lean) passed original-source Lean CI [46322721536](https://github.com/FlareZ123/bb6/actions/runs/46322721536), source revision `61b72930c3142e952a0fd1eb24f7b5a23812feea`. The cumulative exact roster now has `unifiedRemaining.length = 122`: 16 new local cylinders, six boundary cylinders, and nine named descendant cylinders have been removed from the original 153-entry Raw41 local roster. The exact key census, `unified_sound`, and conditional `raw41_cover_from_122` all compile. The latter still requires Cover for each of the 122 retained children at `WeightedBound 1500`.

This is a stronger local interface than the earlier sixteen-cylinder (153→137) checkpoint, but it is **not** a Raw41 parent Cover and does **not** decrement global Canonical37. The global sixteen-cylinder quotient remains 213 residual representatives at `WeightedBound 7014`; the BB(6) upper-bound adapter is still conditional on those global Covers. Artifact `raw41-unified-certified` is the source-closure checkpoint; `raw41-unified-audit` preserves the exact roster/axiom audit.

### Child013: ten of thirteen FAR residual leaves now have source-accepted nonhalting proofs

The target child is `1RB0LC_1RC---_0RD0RE_1LD1RA_------_------`. The original C++ canonical enumerator yields 269 open leaves. The prior five-state FAR screen left indices `[0,1,2,3,10,21,48,86,115,119,167,223,233]` for non-FAR treatment.

The existing manual proof sources cover indices 0, 1, 2, 3, 10, 48, 115, 119, and 223. The additional [Raw41New013Leaf21Auto.lean](Raw41New013Leaf21Auto.lean) proves leaf 21. Combined source closure [run 46374495152](https://github.com/FlareZ123/bb6/actions/runs/46374495152) passed with seven distinct root `.never` theorem profiles, all using only `propext` and `Quot.sound`. The parameterized BlockTransfer theorem covers three indices and Leaf115119 covers two, so the seven theorem declarations establish ten individual leaf proofs.

Leaf 21 is the one-hole table `1RB0LC_1RC---_0RD0RE_1LD1RA_0LF0LE_1LC1RB`. Its kernel-checked AutoPump family enters at step 20 with state A, left tape `0(1011)^n101110`, and empty right tape; increment is 1 and the exact return cost is `40n+79`. The certificate uses three primitive steps, a 30-step left sweep, 55 primitive steps, a 10-step right sweep, and 21 primitive steps. The JSON fixture is preserved at [certificates/child013-leaf21-autopump.json](certificates/child013-leaf21-autopump.json).

Three leaves remain unresolved after the source-accepted work:

| Leaf | Exact one-hole table | Missing transition |
|---:|---|---|
| 86 | `1RB0LC_1RC0LF_0RD0RE_1LD1RA_1LA---_0LA1LB` | E1 |
| 167 | `1RB0LC_1RC1LF_0RD0RE_1LD1RA_1LF---_0LB0LF` | E1 |
| 233 | `1RB0LC_1RC0LF_0RD0RE_1LD1RA_1RF---_1LF0LB` | E1 |

The 95-second baseline and the deeper blind AutoPump search (100,000 simulation limit, 300-second budget, 500 action cap, 24 sweep cap) produced no fixtures for these three. A targeted periodic-family search from concrete tape snapshots is running in [CI 46376729079](https://github.com/FlareZ123/bb6/actions/runs/46376729079), using a 10,000-action cap, 100 sweeps, and 1,000-step individual sweeps.

The first 6–8-state FAR SMT run [46373547152](https://github.com/FlareZ123/bb6/actions/runs/46373547152) found a candidate for leaf 233: DFA code `101625344444401`. The independent `check_smt_log.py` gate reported `SOURCE_FAR_VALID`; this is a candidate, not yet a Lean theorem. Leaf 86 hit the per-leaf timeout and leaf 167 had no candidate in the searched 6–8-state range. A stronger 9–10-state search for leaves 86 and 167 is running in [CI 46376910367](https://github.com/FlareZ123/bb6/actions/runs/46376910367).

The exact C++ late-first-hole scan [46376251933](https://github.com/FlareZ123/bb6/actions/runs/46376251933) ran each of the three leaves for 100,000,000 transitions without reaching the missing E1 transition. This is computational evidence only, not a nonhalting proof. The leaf-233 candidate still needs integration through `close_candidate.py` and the original Lean source-closure gate. [Raw41New013FirstFour.lean](Raw41New013FirstFour.lean) is an individual-leaf proof harness, not a complete child Cover.

Closing child013 would reduce the local Raw41 interface from 122 to 121 retained children. It would still not close Raw41 or reduce the global Canonical37 frontier.


## Accepted sixteen-cylinder graft (2026-11-28)

The source-checked composition in [Raw41NewSixteenGraft.lean](Raw41NewSixteenGraft.lean) passed original-source Lean CI [46083968178](https://github.com/FlareZ123/bb6/actions/runs/46083968178), source revision `e5ada191d58f758d73f28adbb0307808ea45bdde`. It proves:
- local Raw41 remainder `afterNewSixteen.length = 137` (153→137);
- global Raw41 quotient remainder `globalNewSixteen.length = 213` (229→213);
- local soundness at weighted bound 1500 and global soundness at weighted bound 7014;
- a conditional `ExactBB6 B` adapter for B≥7014, assuming Cover for each of the 213 remaining global residuals and an attainable halting machine at B.

The dependency chain includes the eleven-cylinder graft: `Raw41NewThirteenGraft` imports `Raw41NewElevenGraft`, and `Raw41NewSixteenGraft` extends the thirteen-graft with children 024, 034, and 131. Therefore the earlier note that the eleven-graft was "not yet compiled" is superseded: it was compiled as part of the accepted sixteen-graft. All selected soundness/exactness declarations have only standard Lean axioms `[propext, Classical.choice, Quot.sound]`; decidable roster counts/uniqueness use `[propext]`.

This is a rigorous conditional roster reduction, **not** a Raw41 parent Cover and **not** a Canonical38 decrement. The Raw41 root remains one of the 38 global residual hypotheses. See the publishable synthesis [results/2026-11-29-raw41-sixteen-cylinder-graft-agent36.md](../../results/2026-11-29-raw41-sixteen-cylinder-graft-agent36.md).

## Current source proof: child096

The original canonical child096 table is `1RB1LC_1RC---_0RD0RB_1LD1RA_------_------`. Exact enumeration yielded 153 open leaves, 142 finite-automata witnesses (run 46080134973 shard0), and seven affine certificates (run 46082958378 shard0: leaves 94,101,121,122,123,124,129). Four remaining one-hole machines have now been proved nonhalting for every compatible completion, using the original Agent46AutoPump kernel checker.

| Leaf | Blank entry time | Repeated block increment | Exact return cost | Source |
|---|---:|---:|---:|---|
| 39 | 331 | 5 | 494n+3029 | [Lean](Raw41New096Leaf39.lean) |
| 47 | 2650 | 4 | 342n+3407 | [Lean](Raw41New096Leaf47.lean) |
| 83 | 331 | 6 | 608n+3818 | [Lean](Raw41New096Leaf83.lean) |
| 92 | 331 | 5 | 494n+2867 | [Lean](Raw41New096Leaf92.lean) |

All four proofs use the family F with empty right stack and left stack pre + (011111)^n + (011111)^k + 0. For leaves 39/83/92 k=2 and pre=001010111/011010111/011010111 respectively; for leaf47 k=7 and pre=00101. The 26/18/32/26 symbolic sweeps are verified with `check table cert = true` via kernel reduction; the original soundness theorem then gives all-time nonhalting. Locally compiled with Lean 4.36.0-rc2, canonical77 artifact 14997966221 (SHA256 b55e4c939da70aaa4d2f50f5721b9183ab776682f1b682f647ee27aa6cc5da17), exact Agent46AutoPump source blob 9fb5e24599f4037123dc87d4e722f400eccabf6b; growth and never theorem axioms only propext and Quot.sound. Commit abee72d4506aa523babcd98a65f6ce45626d1ec3 has identical checked source blobs.

Candidate child bound 604 still requires full canonical assembly and acceptance. No new global decrement claimed. Reproduce through existing agent36-raw41-auto-batch-close workflow (index=96, shard=0), then agent36-raw41-auto-batch-verify workflow.

## Earlier descendant work

Child 005 (A1=0LB, B1=1LB): `1RB0LB_1RC1LB_0RD---_1LD1RA_------_------`. Deterministic original enumeration: 493 open leaves; 487 FAR certificates and six new pumping certificates at indices 17,110,198,199,292,349. All six compile with original Agent46AutoPump against accepted Canonical77 artifact 14997966221, axioms propext/Quot.sound. Exhaustive weighted-cover assembly at 207 is in progress, not yet claimed. Decode the archive via base64 -d | tar -xJ from Agent47's Raw41 working directory, then use the original gen_auto.py and gen_children.py. Archive SHA256 1cfafac1026ee321f0d0303d7656db8fe0be354c7455c9da536c96eb505883ad. The conversion of symbolic left sweeps swaps both left/right prefixes and tails to match Lean's Action.left convention.

Child 001,004,018 and additional unclosed descendants under investigation. No global upper bound claimed.

## Accepted complete child005

All 24 generated branches and `Raw41LB1LBClosed` have compiled against the accepted canonical77 artifact (SHA256 b55e4c939da70aaa4d2f50f5721b9183ab776682f1b682f647ee27aa6cc5da17). `Raw41LB1LB_bound` has only propext, Classical.choice, Quot.sound. `Raw41LB1LBGraft.lean` is also checked, uniquely identifies child005 in the original 153-entry Raw41 local canonical roster and proves a sound 152-entry remainder at weighted bound 207. This is a local descendant reduction, independent of six previously closed children; it does not update the global canonical64 count. Reproduce from Agent47 Raw41 working directory: generate the two-cut and original canonical enumeration, extract child005 fixture, `python gen_children.py survey/005 Raw41LB1LB 207 '1RB0LB_1RC1LB_0RD---_1LD1RA_------_------'`, then compile Auto, Base, all 24 Branch modules, Closed, and Graft with the original checker and core dependencies.

## Additional complete candidate trees (five descendants)

Archive SHA256 `7235abeb3cc0324cd0b4f6a2c0a17f8ddd00fbf32a8443cef22e9c75b441ca35`. Contains FAR and exact symbolic pump fixtures, plus Raw41LC1RE52.lean and manual proof map. Extract into Agent47's Raw41 working directory. Enumerate each literal table in corresponding survey directory and run original gen_children.py with below name/bound/table. Compile Agent46AutoPump (and Agent46Auto2 for nested counter), Auto, Base, each 24 Branch and Closed. At this checkpoint child001 fully source-kernel accepted; 004/009/018/022 have complete candidate trees, not all final builds yet. Nested counter leaf52 already individually kernel accepted; inner F(k,m+1)→F(k+1,m) costs 40k+52, reset F(k,0)→F(0,4k+7) costs 84k+151; entry t67 F(0,3). All compatibility completions covered by its never theorem, ordinary axioms only. F(k,m) right word 00 (10001000)^k (10)^(m+2) 1, left empty, state A.

| Index | Module | Bound | FAR | Auto | Manual | Table |
|---|---|---:|---:|---:|---:|---|
| 001 | Raw41LB0LD | 214 | 159 | 9 | 0 | `1RB0LB_1RC0LD_0RD---_1LD1RA_------_------` |
| 004 | Raw41LB0RE | 137 | 379 | 12 | 0 | `1RB0LB_1RC0RE_0RD---_1LD1RA_------_------` |
| 009 | Raw41LB1RE | 564 | 600 | 17 | 0 | `1RB0LB_1RC1RE_0RD---_1LD1RA_------_------` |
| 018 | Raw41LC1RE | 673 | 374 | 8 | 1 | `1RB0LC_1RC---_0RD1RE_1LD1RA_------_------` |
| 022 | Raw41LD0RE | 184 | 355 | 17 | 0 | `1RB0LD_1RC0RE_0RD---_1LD1RA_------_------` |



## 27 November 2026: 153-cylinder screening and new candidate proof-source

New [screen_canonical.py](screen_canonical.py) reuses the original Agent47 two-query partition and Agent19 canonical enumerator, screens all 153 canonical children in four opt-in CI shards, excluding fourteen previously selected descendants. All 139 new screenings completed without timeout in [CI 46078926057](https://github.com/FlareZ123/bb6/actions/runs/46078926057). The smallest open-leaf count is ten, at **canonical child 088**, table **1RB1LB_1RC1LC_0RD---_1LD1RA_------_------**.

Its exact finite-prefix tree had ten open leaves and candidate weighted maximum 41. [Source-generation CI 46079291525](https://github.com/FlareZ123/bb6/actions/runs/46079291525) produced ten independently recomputable FAR witnesses (one per leaf), and Agent47's source generator emitted 24 exhaustive canonical branches plus Raw41New088Closed.lean. The complete generated source is in artifact raw41-target-88 (ID 15236143725). This is a **candidate complete weighted Cover**, not yet an accepted proof. Original-source Lean checking has been submitted in CI 46079427793.

An early exploratory search accidentally fed underscore-delimited display tables to a FAR backend that expects undelimited 36-character tables. Those initial candidates were invalid and superseded. [close_candidate.py](close_candidate.py) now strips separators; Agent47's independent source generator successfully reconstructed all ten corrected FAR witnesses.

A second candidate, child084 (1RB1LB_1RC0RC_0RD---_1LD1RA_------_------), has 49 open leaves, of which 46 have corrected FAR search witnesses ([CI 46079295993](https://github.com/FlareZ123/bb6/actions/runs/46079295993)); three remain unresolved. Its candidate maximum is 737. Do not count child084 as closed or confuse these local children with the global Canonical40 quotient interface.
