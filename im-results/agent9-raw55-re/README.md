## Agent 25 checkpoint — 2026-12-07 12:18 UTC

**Union179 accepted: 35 residuals**, weighted bound 84192029983184729, [run 47813247586](https://github.com/FlareZ123/bb6/actions/runs/47813247586). Union177 74→65 and Union178 65→43 (47807662915) completed; Union179 joins eight exact D/G/I batch Covers, 43→35. The remaining E1 groups are 0LE (2), 1LE (16), 1RF (17). All counts are local Raw55, not global Canonical35.

**Three new source-accepted all-completions nonhalting proofs:** [721, 1114, 627](../../results/2026-12-07-raw55-0le-0lf-three-return-invariants-agent25.md). Gates 47812639717, 47814312412, 47817882305. The earlier 627 run 47817478888 compiled the theorem but duplicate print caused its reporting audit to fail; corrected 47817882305 is completed:success. Frozen 0LF bank 47760474122 is now complete in proof inventory, with 622 previously accepted. Exact replay [Raw55XBatchJ](Raw55XBatchJ.lean), run 47817488285, is still compiling; **do not claim the parent Cover until gate succeeds**. [Union180](Raw55Union180.lean) and merge_union180.sh, workflow profile prepared for 35→34 once J completes. The J gate used the original (duplicate-report) 627 source; if artifact merge complains about 627 source hash, rerun J on current main, no new discovery.

The last four 0LE/0LA leaves are in frozen discovery 47760452675 artifact 16033692834: 1316,1325,1333,1396. [Raw55X0LE0LACommon.lean](Raw55X0LE0LACommon.lean) gives original-semantics arbitrary-tail five-step forward and three-step reverse sweeps common to all four (local Lean passed, not complete nonhalting). Authentic A at left boundary after 10 steps for each has physical tape word 001001; 1316/1325/1333 then exhibit growing 000(100)^k prefixes. 1396 has additional A-frame stages 0000...,1001...,001001.... Focus on exact inner turnaround and invariant, not repeating FAR or n-gram discovery. Untouched 1LE/1RF rows have existing generic X-tag exact discovery support. Global equality remains conditional.

---

## Agent 25 checkpoint — 2026-12-07 06:29 UTC

Union176 (47756387613) remains the fully completed simultaneous gate: 74 residuals, bound 84192029983184729. Union177 (47761931651) has passed source compilation and printed-axiom audit, with 9 further 1RA rows removed and 65 remaining; artifact export is still in progress at checkpoint. Its successor Union178 (source a59aaeb1f49a68417666d35440157a6e193cd0dc, runner c8692ffb794ccb5850a19d6fd7c4ba2ba43dccb1) proposes 43 remaining by consuming 22 more exact rows: full 0LB (8; accepted 47760564514), LB1BatchD (6; accepted 47757023665), XBatchF (5; accepted 47760926091) and XBatchH (3; accepted 47760937165). Dispatch Union178 only once Union177 is completed:success with its compiled artifact. Check for exact identity mismatch on LB's older workflow artifact, and rebuild only discrepant dependency if necessary.

All four original hard-leaf theorems are accepted: [1RA leaves 372 and 300](../../results/2026-12-07-raw55-1ra-two-hard-leaves-agent25.md), [0LE leaves 622 and 331](../../results/2026-12-07-raw55-0le-two-hard-leaves-agent25.md). XBatchI (47764021846) replays the sole remaining hard leaf of 0LE/1LF, 331. XBatchD (47759664229) and XBatchG (47760932004) still compiling (4 and 3 rows respectively). All 13 1RA discovery banks are now complete. After 0LE/1LF, the exact remaining unsolved 0LE hard leaves are 1316,1325,1333,1396 (0LA bank 47760452675) and 627,721,1114 (0LF bank 47760474122); 622 has already been registered in the replay generator. Do not rediscover these frozen banks. The remaining untouched 1LE (16) and 1RF (17) canonical rows have generic exact X-tag discovery support. Global equality remains conditional.

# Raw55 exact local frontier

**Mathematical status (7 December 2026, 06:13 UTC).** [Union176](Raw55Union176.lean) is the accepted simultaneous refinement: **74 five-hole residuals**, weighted bound **84192029983184729**, [source gate 47756387613](https://github.com/FlareZ123/bb6/actions/runs/47756387613). It consumes accepted Union175 (79 residuals, gate 47590398340), final OLF1LE parent (47719596482), and four LB1 C1 children (47720047799). All E1=0LF is discharged. The high bound is forced by the finite first query of OLF1LE/434; do not lower it to 100006. OLF1LE/990 corrected replay also accepted (47591255497).

The exact 74 residual roster is grouped by E1: 0LB (8), 0LE (14), 1LB (6), 1LE (16), 1RA (13), 1RF (17). Global Canonical35 remains conditional on Raw55 and other Covers.

**New independently accepted Covers not yet consumed by Union176:**
- Final six 1LB/C1 children: [LB1BatchD](Raw55LB1BatchD.lean), [47757023665](https://github.com/FlareZ123/bb6/actions/runs/47757023665). All E1=1LB canonical residuals now have individual Covers.
- 1RA/A1 children: [XBatchA](Raw55XBatchA.lean) (0LB,0LC,0LD; 47757330773), [XBatchB](Raw55XBatchB.lean) (0LF; 47759853903), [XBatchC](Raw55XBatchC.lean) (0RC,0RE,0RF,1LA; 47759658248), [XBatchE](Raw55XBatchE.lean) (1RF; 47760663273). XBatchD (1LB,1LC,1LF,1RE; 47759664229) still compiling.
- [Union177](Raw55Union177.lean) joins the nine accepted 1RA rows with Union176, proposed 74→65; [gate 47761931651](https://github.com/FlareZ123/bb6/actions/runs/47761931651) pending. Do not treat 65 as accepted yet.
- Two new all-completions nonhalting theorems for the final 1RA hard leaves: [six-phase packet growth and recursive digit carry](../../results/2026-12-07-raw55-1ra-two-hard-leaves-agent25.md). Gates 47759315999 and 47760273448 both accepted. Both respective parent gates now accepted.
- 0LE: eleven complete frozen banks dispatched as XBatchF/G/H (47760926091, 47760932004, 47760937165). The only incomplete banks are 0LA (47760452675; 1316,1325,1333,1396), 0LF (47760474122; 622,627,721,1114), 1LF (47760521124; 331). Leaf 622 exact alternating growth source is in Raw55X0LE0LF622.lean, pending gate. Reuse these exact banks; do not repeat discovery.

No exact BB(6) value or universal upper bound follows from the local results. All older status paragraphs below are historical and superseded by this checkpoint.

---

**Mathematical status (6 December 2026).** Current accepted simultaneous count is **80** at weighted bound 100006 (Union174); Union175 awaits [its source gate](https://github.com/FlareZ123/bb6/actions/runs/47590398340). The latest accepted simultaneous refinement is [Raw55Union173.lean](Raw55Union173.lean), source gate [47522428883](https://github.com/FlareZ123/bb6/actions/runs/47522428883). It gives **81 remaining five-hole residuals at weighted bound 100006**, down from the previously accepted 95 in Union172. The actual union filter removed 14 rows (both counts evaluated twice in the source gate; partition sum and refined_join kernel-checked). It consumes RE1BatchA/B/C/D, OLF1RAFinal and OLFBatchRest, without adding overlapping counts.

The entire frozen **OLF0LA** subparent [47521276146](https://github.com/FlareZ123/bb6/actions/runs/47521276146) is now source-accepted. Its three formerly unresolved leaves 1660,2133,2135 have independent original-source proofs. [2133 and 2135 share a 309-state exact correlated DFA](../../results/2026-12-05-raw55-olf0la-correlated-pair-agent9.md), accepted [47521145723](https://github.com/FlareZ123/bb6/actions/runs/47521145723), proving weighted bound zero for all completions. [Union174](Raw55Union174.lean) (81→80) is now source-accepted [47524652397](https://github.com/FlareZ123/bb6/actions/runs/47524652397).

**OLF1LB/14 is now resolved**: [exact packet/carry orbit](Raw55OLF14Bridge.lean), accepted [47587159684](https://github.com/FlareZ123/bb6/actions/runs/47587159684), gives a weighted Cover at zero for every completion. See the [mathematical result](../../results/2026-12-06-raw55-olf14-packet-carry-agent9.md). The complete OLF1LB parent is now source-accepted [47587411688](https://github.com/FlareZ123/bb6/actions/runs/47587411688). Union175 (80→79) is proposed; await its combined proof gate. For the last outstanding hard leaf OLF1LE/990, the exact [gap system](Raw55OLF990Gap.lean) is accepted [47589260952](https://github.com/FlareZ123/bb6/actions/runs/47589260952). Its orbit reaches missing A1 after 136,333,196 successful primitive transitions in two independent simulations. The full 6,184-node compressed grammar and explicit indexed physical Reach theorem were checked locally with Lean 4.36.0-rc2 (copied exact run0/padding core). Original source compilation reached the final wrapper; its two elaboration errors were corrected. The [corrected Cover gate](https://github.com/FlareZ123/bb6/actions/runs/47591255497) is pending; do not count the weighted result yet. See [exact replay and reproducibility notes](OLF990-ExactReplay.md). The final OLF1LE parent integration has been prepared, but requires the corrected Cover and its own gate. The accepted [B0 return system](Raw55OLF1LB14Return.lean) ([47524305655](https://github.com/FlareZ123/bb6/actions/runs/47524305655)) contracts all B1 carries into unbounded exact return rules. The accepted [E scan/erase system](Raw55OLF1LE990Scan.lean) ([47523548773](https://github.com/FlareZ123/bb6/actions/runs/47523548773)) handles arbitrary words in (1|010)*, plus arbitrary erase runs. The latter does not yet establish nonhalting; the former is now superseded for decision purposes by the full packet/carry bridge. [Parametric discovery checker](discover_parametric_14_990.py) tests entire unbounded transductions over finite DFA product states. See [return-system notes](OLF14-990-ReturnSystems.md) for proof status and failure modes.

OLF1LE/434 is a **finite first query** after 84192029983184723 live moves, not nonhalting (accepted Cover gate [47441814958](https://github.com/FlareZ123/bb6/actions/runs/47441814958)). Its weighted bound is 84192029983184729. OLF1LE/847 has accepted nonhalting gate [47442850220](https://github.com/FlareZ123/bb6/actions/runs/47442850220). Any future OLF1LE parent and union must accommodate the high 434 bound. Do not rerun these leaves.

No exact BB(6) value or universal upper bound follows from these local results. Historical statuses below are retained for reproducibility and superseded by this update.

**Mathematical status (4 December 2026).** Raw55 remains an unresolved Canonical37 representative, parent `1RB---_1RC---_0RD---_1LD0RE_------_------`. Its checked canonical cut has 274 five-hole residuals; three sweep certificates leave 271. The latest accepted simultaneous refinement is [Raw55Union172.lean](Raw55Union172.lean), source gate [47001332803](https://github.com/FlareZ123/bb6/actions/runs/47001332803), giving **95 residuals at weighted bound 100006**. This follows the accepted 169- and 170-child joins [46965674055](https://github.com/FlareZ123/bb6/actions/runs/46965674055) and [46970335232](https://github.com/FlareZ123/bb6/actions/runs/46970335232), and the six zero-RD children [46972174581](https://github.com/FlareZ123/bb6/actions/runs/46972174581). The 41-child LA/OLF/LF selection [46401727508](https://github.com/FlareZ123/bb6/actions/runs/46401727508) and OLF ExtraD [46755910548](https://github.com/FlareZ123/bb6/actions/runs/46755910548) already overlap this baseline; never add their raw counts.

## Newly resolved exact growth cylinders

- **OLF1RA/874:** `1RB0LE1RC1LF0RD---1LD0RE1RD0LF1RA0LB`. [Full mathematical result](../../results/2026-12-04-raw55-olf874-34-phase-growth-agent9.md). Original-source [47419156357](https://github.com/FlareZ123/bb6/actions/runs/47419156357) accepted the all-completions theorem. Blank entry 751371, 34-phase return with cost 253580+36636x, growing two repeated blocks (17 copies of a ten-bit packet and five of a nine-bit packet) per epoch. Every finite completion of the missing C1 is nonhalting. The entire frozen five-hole OLF1RA partition (discovery 46846668610) is now source-accepted [47419325446](https://github.com/FlareZ123/bb6/actions/runs/47419325446).
- **RE1E1LF/1050,1051,1052,1054,1055,1057:** [Full mathematical result](../../results/2026-12-04-raw55-re1e1lf-six-binary-counters-agent9.md). Six common arbitrary-list binary counters; authentic entries 100,104,88,90,86,94; exact increment cost 34+2*leadingOnes. The all-completions theorem for each variant passed [47420852011](https://github.com/FlareZ123/bb6/actions/runs/47420852011). These were the only unresolved leaves of frozen run [47223840423](https://github.com/FlareZ123/bb6/actions/runs/47223840423). Entire RE1BatchD source gate [47421024247](https://github.com/FlareZ123/bb6/actions/runs/47421024247) remains pending at this checkpoint.

## Exact selection and next union

| New source | Gate | Status at checkpoint |
|---|---|---|
| RE1BatchA | [47224150027](https://github.com/FlareZ123/bb6/actions/runs/47224150027) | Accepted |
| RE1BatchB | [47224159714](https://github.com/FlareZ123/bb6/actions/runs/47224159714) | Accepted |
| RE1BatchC | [47287161046](https://github.com/FlareZ123/bb6/actions/runs/47287161046) | Accepted |
| OLF1RAFinal | [47419325446](https://github.com/FlareZ123/bb6/actions/runs/47419325446) | Accepted |
| RE1BatchD | [47421024247](https://github.com/FlareZ123/bb6/actions/runs/47421024247) | Pending |
| OLFBatchRest | [47422098712](https://github.com/FlareZ123/bb6/actions/runs/47422098712) | Pending |

Union173 failed because it asserted nine A+B removals, whereas actual evaluation found eight. Correct A+B intermediate count is 87, not 86. Do not claim a new simultaneous theorem until exact predicates and kernel count checks are rerun in a joined source. A+B+C+D would exhaust all ten RE1 children. The additional four OLF children (including OLF1RA) are disjoint by literal cylinder, so the proposed combined count is 81, **not an accepted result**.

## Remaining OLF subparents: fresh exact discovery banks

The six remaining E1=0LF/F0 partitions were run against the frozen roster. Discovery does not imply source acceptance. Three had no remaining hard leaves and are integrated into OLFBatchRest; three now have only seven unresolved leaves in total.

| F0 | Frozen discovery run | Remaining hard IDs |
|---|---|---|
| 0LE | [47421441859](https://github.com/FlareZ123/bb6/actions/runs/47421441859) | None |
| 1LA | [47421451350](https://github.com/FlareZ123/bb6/actions/runs/47421451350) | None |
| 1LF | [47421476946](https://github.com/FlareZ123/bb6/actions/runs/47421476946) | None |
| 1LB | [47421459901](https://github.com/FlareZ123/bb6/actions/runs/47421459901) | 14 |
| 1LE | [47421468835](https://github.com/FlareZ123/bb6/actions/runs/47421468835) | 434, 847, 990 |
| 0LA | [47421433013](https://github.com/FlareZ123/bb6/actions/runs/47421433013) | 1660, 2133, 2135 |

Reuse the frozen discovery artifacts and solve these exact seven leaves rather than rerunning FAR/n-gram/BiDFA on the entire roster.

```
OLF1LB/14    1RB1RE1RC0LA0RD0RA1LD0RE0LB0LF1LB---
OLF1LE/434   1RB---1RC0RE0RD1RA1LD0RE0LA0LF1LE1LB
OLF1LE/847   1RB1LA1RC1RE0RD---1LD0RE0RA0LF1LE0LF
OLF1LE/990   1RB---1RC1RB0RD1RA1LD0RE0RB0LF1LE0LF
OLF0LA/1660  1RB1LB1RC1LD0RD1RE1LD0RE0RC0LF0LA---
OLF0LA/2133  1RB1LF1RC---0RD0RA1LD0RE1RD0LF0LA0LE
OLF0LA/2135  1RB1LF1RC---0RD0RA1LD0RE1RD0LF0LA0LF
```

OLF1LE/434 already has an accepted arbitrary-tail [pair elimination macro](Raw55OLF1LE434Sweeps.lean), [47423057143](https://github.com/FlareZ123/bb6/actions/runs/47423057143): in B with empty right stack, 0 1^(3k+1) (011)^2 L returns to 0 1^(3k+10) L in 23+8k steps. A second D-frame packet sweep and one-packet return are accepted by [47423961559](https://github.com/FlareZ123/bb6/actions/runs/47423961559): 0 1^(3k+5) 011 L returns to 0 1111 (011)^(k+1) 11111 L in 28+10k steps. Neither macro alone proves nonhalting. See agent9 memory for the remaining candidate grammar.

The complete Raw55 Cover and global Canonical37 consumer are still absent. No exact BB(6) value or universal upper bound follows from these local results.

## Historical source and discovery ledger

### Earlier branch certificate ledger (historical snapshot)

| E1 | Current original-source status | Weighted bound | Matches among post-sweep canonical residuals |
|---|---|---:|---:|
| 0RA | Accepted [46255517359](https://github.com/FlareZ123/bb6/actions/runs/46255517359) | 100006 | 12 |
| 0RE | Accepted [46188727780](https://github.com/FlareZ123/bb6/actions/runs/46188727780) | 7014 | 6 |
| 1LC | Accepted LC job [46189223899](https://github.com/FlareZ123/bb6/actions/runs/46189223899) | 7014 | 6 |
| 1RD | Accepted [46206898206](https://github.com/FlareZ123/bb6/actions/runs/46206898206) | 13000 | 6 |
| 0RF | Accepted RF job [46190856366](https://github.com/FlareZ123/bb6/actions/runs/46190856366) | 7014 | 14 |
| 0LB | Candidate; first packed checkpoint source run [46293859440](https://github.com/FlareZ123/bb6/actions/runs/46293859440) failed on initial-zipper namespace. Corrected source; [46295079975](https://github.com/FlareZ123/bb6/actions/runs/46295079975) is a retry at an earlier revision. | 55000 | 8 |
| 0RC | Complete discovery candidate; [46294951355](https://github.com/FlareZ123/bb6/actions/runs/46294951355) source gate in progress | 13000 | 12 |
| 0RB | Complete discovery candidate; original-source gate did not finish | 100006 | 12 |
| 0LA | **Complete discovery candidate**; [source gate 46296621192](https://github.com/FlareZ123/bb6/actions/runs/46296621192) | 7014 | 13 |
| 1RB | **New complete discovery candidate**; original-source gate prepared | 13000 | 13 |

The four-branch [241-residual composition](Raw55AcceptedSubset.md) has the four independent accepted Covers, but run [46283630999](https://github.com/FlareZ123/bb6/actions/runs/46283630999) failed in its combined Lean module; the disjunction and arithmetic proof fixes are on main. Its proposed Canonical37 graft has 277 hypotheses (36 unchanged representatives and 241 Raw55 residuals). The [LB/RF extension](Raw55AcceptedSubsetPlusLBRF.md) is candidate-only until LB and the combination are accepted. Agent25 is handling the broader source composition; do not duplicate its in-flight gates or count proposed roster sizes as accepted.

## New 0LA complete discovery partition

Parent `1RB---_1RC---_0RD---_1LD0RE_---0LA_------`. Exact first-query candidate discovery uses the existing `fast_partition.cpp` at cap 1000, lookback 32.

| Split | Cycle | Last | Open | FAR | N-gram | Affine sweeps | BiDFA |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16,107 | 288,836 | 73,296 | 8,330 | 7,525 | 599 | 171 | 35 |

The unclassified open count is zero. Open mass before certificate replay is 10,779,650; cycle mass 212,525,900; first-query bounded mass 20,835,075; total 244,140,625. Discovery maximum query 840 and cycle endpoint 979. No late last-hole leaf is needed, so the proposed weighted bound is 7,014. This is computational discovery evidence; the generated Lean `all_branch` must pass before promotion.

The exact compact certificate bank is [la_candidate.json.gz](la_candidate.json.gz). Decompress with Python `gzip.open(..., "rt")`; its uncompressed SHA-256 is `cfdbb65adadd454d920bc3e87167c88f7bf0c8465a9c8135a8cab66730962255`. It contains FAR seed codes, exact affine sweep recipes, n-gram row indices/widths/counts, and BiDFA parameters/expected sizes. The open roster and full tree hashes bind to the existing partition generator. BiDFA machine 2157 was reduced from a 26,008-state abstraction to 1,317 states with 127 predecessor edges by parameter refinement. Large n-gram certificates are checked through row-sharded proofs; sweep recipes are split into batches of 12. Reproduce with `python generate_siblings.py LA` from the repository environment and the manual coverage target `weighted-tnf-raw55-siblings-la`.

A complete accepted 0LA Cover would remove 13 additional five-hole canonical residuals, because the 0LA/0RC sweep cylinder is already removed. Literal mass and canonical residual count are different quantities.

## New 1RB complete discovery partition

Parent `1RB---_1RC---_0RD---_1LD0RE_---1RB_------`, cap 1000 and lookback 32.

| Split | Cycle | Last | Open | FAR | N-gram | Affine sweeps | BiDFA | Late last |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,209 | 196,217 | 34,782 | 3,809 | 3,591 | 156 | 36 | 21 | 5 |

All open IDs are disjoint and covered. Completion mass 244,140,625 = 223,933,625 cycle + 18,873,375 first-query bounded + 1,333,625 open. The largest additional last-hole endpoint is 10,057 at C1 in `1RB0LA_1RC1RF_0RD---_1LD0RE_1LE1RB_0RE1LA`. This motivates conservative weighted bound 13,000; packed checkpoints avoid a single huge kernel reduction. Hard nonhalting leaf 3748 (`1RB0LC_1RC1RF_0RD1LF_1LD0RE_---1RB_1LC1RA`) admits a length-16 period-three block stack abstraction (threshold 2, modulus 2) with 2,840 abstract states and 690 predecessor edges, a finite inductive certificate candidate.

The witness bank [rb1_candidate.json.gz](rb1_candidate.json.gz) has uncompressed SHA-256 `2dad93301b6a737e63d6d344a5dc3421465cc5c5d2002992118ba5f05e989f65`. Reconstruct with `python generate_siblings.py RB1`; target `weighted-tnf-raw55-siblings-rb1`. Large n-gram leaf 565 (42,727 abstract states) uses row-sharded checks and two-worker compilation. If accepted, 1RB discharges 13 more canonical residuals. Combined 0LA and 1RB cover 26 additional post-sweep canonical leaves, subject to acceptance.

## 1LF exact subparent refinement (29 November 2026)

The E1=1LF cylinder has 22 matching canonical five-hole F0 children in the post-sweep frontier. Instead of a monolithic six-hole audit, the two smallest complete subparent sources are composed in [Raw55LFSubparents.lean](Raw55LFSubparents.lean). Original-source gate [46303370410](https://github.com/FlareZ123/bb6/actions/runs/46303370410) succeeded, including the axiom audit of `refined`. It proves the local post-sweep 271-leaf frontier may be reduced to 269 using the two exact F0 children 0RD and 0LD; weighted bound 7014. This is **not** a global Canonical37 graft or full Raw55 Cover.

| F0 | Open | FAR | N-gram | BiDFA | Source status |
|---|---:|---:|---:|---:|---|
| 0RD | 18 | 18 | 0 | 0 | Accepted |
| 0LD | 212 | 206 | 6 | 0 | Accepted |
| 0LC | 293 | 283 | 9 | 1 | Candidate |
| 1LC | 203 | 201 | 0 | 2 | Candidate |
| 0RF | 305 | 297 | 5 | 3 | Candidate |
| 1RD | 674 | 666 | 4 | 4 | Candidate |

The additional four replay banks are in [lf_more_subparents.json](lf_more_subparents.json), with independent exact source composition [Raw55LFMoreSubparents.lean](Raw55LFMoreSubparents.lean) and [gate 46304175787](https://github.com/FlareZ123/bb6/actions/runs/46304175787). All six candidate children have exact cap-1000/lookback-32 partition hashes and a complete witness assignment. Each child covers 25^5 = 9,765,625 literal completions; the two accepted ones cover 19,531,250, and all six would cover 58,593,750. The four-candidate count is not source-accepted until that gate passes. The two compositions both refer to the same post-sweep baseline, so their residual counts must be combined via an explicit union filter before claiming a joint refinement.

## E1=1LA exact B1 subparent refinement

Three previously unclassified canonical five-hole children now have complete computational candidate partitions at cap 1000, lookback 32. Each covers 25^5 = 9,765,625 literal completions using the same first-query/cycle partition and FAR/ngram certificate family.

| B1 | Splits | Cycles | Last | Open | FAR | N-gram |
|---|---:|---:|---:|---:|---:|---:|
| 0RD | 362 | 6,946 | 1,357 | 24 | 24 | 0 |
| 0LD | 805 | 15,282 | 3,041 | 193 | 189 | 4 |
| 1LC | 1,623 | 29,429 | 7,594 | 307 | 294 | 13 |

The disjoint candidate witness assignment is complete for all 524 opens. Exact partition hashes, seed banks and n-gram widths/counts are in [la1_subparents.json](la1_subparents.json); the original-source consumer is [Raw55LA1Subparents.lean](Raw55LA1Subparents.lean). The generator accepts LA10RD, LA10LD, LA11LC and refines B1 (1,true) after E1=1LA. The original-source gate [46313541702](https://github.com/FlareZ123/bb6/actions/runs/46313541702), pinned to 5363c45bb79e5278c1021586f668398911accd81, succeeded. These three exact B1 children are included in the 41-child [Raw55LAOLFLFUnion](Raw55LAOLFLFUnion.lean) source gate [46401727508](https://github.com/FlareZ123/bb6/actions/runs/46401727508). Their overlap with the larger Union170/ZeroRD selection is accounted for only by the explicit Union172 filter; do not add their counts independently. This remains a local conditional refinement, not a global Canonical37 decrement.

### Final difficult B1=1LF leaf: exact two-phase sweep

The previously sole unresolved open leaf 11 admits a constructive P/Q section recurrence with blank entry at 31,727 and full epoch cost 16K+52n+850. See [the exact map and source-proof candidate](Raw55LA11LFSweep.md). The original-source Lean gate and full B1=1LF partition integration are still required. This is not yet a source-accepted child Cover.

## Existing recurrence and finite-bound discoveries

The 0RE branch has four unrestricted little-endian binary counter families with entry 31 and return cost 16 + 2*lead(x), plus a four-bit block counter with cost 20 + 8*lead(x). The 1LC counterparts have costs 20 + 4*lead(x) and 24 + 8*lead(x). The accepted sources derive arbitrary-list induction, rather than extrapolating finite traces.

The 1RD leaf `1RB1LF_1RC1RB_0RD---_1LD0RE_1LF1RD_1LA0LE` reaches undefined C1 after 12,989 live steps; choosing halt gives 12,990, refuting a uniform Raw55 bound of 7,014. The accepted 1RD sibling uses 13,000.

The 0LB leaf `1RB0LA_1RC---_0RD0RA_1LD0RE_0RF0LB_1LF0LA` reaches undefined B1 after 54,988 moves. `Raw55LongQuery.lean` and `emit_long_last.py` decompose this exact packed zipper run into 108 blocks of at most 512 steps; concatenation proves the same original last-hole query, with all four final check conditions independently kernel-checked. Original-source LB acceptance remains pending.

## Next decisive test

Accept the 0LA and 1RB branches from original source, consume its exact canonical matches together with the other accepted branches, and continue to the remaining Raw55 representatives. Do not remove a global roster entry until the complete parent Cover and its global consumer pass source acceptance. The champion lower bound alone does not establish BB(6).
