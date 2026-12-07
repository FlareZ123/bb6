# Raw134 E0=0RF / F0=1LF — first new frontier and late-prefix reuse

**Status:** exploratory exact scanner and finite automata candidates, plus 51 new original-source Lean proof candidates. No full LF Cover or global decrement. Work is disjoint from the accepted LD leaf bank.

Parent table `1RB---1RC---0RD---1RE---0RF---1LF---`, six holes, cut 6, first query F1 at step 7. A local reproduction of the existing side-scan/first-hole recursion (15,000-step limit, full depth) produced 40,607 splits, 205,024 last-hole closures, 696,184 translated-cycle closures and 32,754 open tables. Basic `generate_late_state_far.py` descriptors (20k abstract-state cap) found 22,604 FAR and 9,809 late-state candidates, leaving 341 (329 one-hole, 12 two-hole). Deep exact side scan to one million on just these yielded 24 first-hole arrivals (19 one-hole, 5 two-hole) and 317 horizon cases, no additional cycles.

## Reuse of the existing LD trace

14 of the 19 one-hole queries have the *identical* 13,200-section word trace as LD; F0 is changed from 1LD to 1LF but the six local detours still satisfy the same Kit with clock parameters checked for each table. Five two-hole queries have the same terminal too. The two-hole queries all encounter C1 with E1 unassigned; it is **not** sound to apply the last-hole lemma to them. Among their 120 nonhalt C1 refinements, exact continuation to 1M produced 37 E1 first-query arrivals, 1 translated cycle, and 82 horizon cases.

`Raw134LfLatePrefix.lean` lifts the accepted LD chain to the LF table and transports any successful run0 prefix through ordinary-transition extension. `Raw134LfLateCovers.lean` consumes it for 14 single-hole queries and 37 exact later E1 queries (1–14 primitive steps after the shared terminal). No re-simulation of the long blank prefix is used in the proof. All candidate targets are listed in `raw134_lf_late_targets.json`. These 51 have candidate WeightedBound 1000000; the five two-hole parents still need their remaining children. Three other one-hole late queries at 287230/330654 reach E1; two at 171510/78840 reach C1 but differ in their local detours. Do not mark the 341 residuals solved from the initial finite scan.

## Other disjoint siblings

The same local scanner/basic bank on 1LA: 29,366 splits, 171,930 last-hole, 479,157 cycles, 24,332 opens. 24,081 basic FAR and 251 hard. One later query at 60,683; 250 horizon at 1M. On 1LB: 25,988 splits, 126,966 last-hole, 451,235 cycles, 19,524 opens. 10,022 basic FAR, 9,374 late-state, 128 hard; 3 later queries (17,506, 18,858, 157,801), 125 horizon at 1M. These are exploratory candidates, not Lean accepted.

Reproduction: use existing discover.cpp/side_scan.hpp and `generate_late_state_far.py` (basic mode, bound 1000000) with the literal F0 substitutions at limit 15000, cut/depth 6, no targets, depth-boundary scanning enabled. Run the same scanner on the 341/251/128 residuals at limit 1000000; recursively expand only observed first queries. No global decrement.

## Extended discovery checkpoint

Extended block-RLE resolved 262 of 317 horizon cases, and 46 further forward block-FAR recipes left nine horizon cases. Among 82 horizon descendants of the five late C1 parents, 76 now have reflected width-six, runs-five, cap-two, modulus-one candidates. These are appended to the LF bank (indices 46–121). Six remain; none of the five late two-hole parents is entirely discharged yet. All candidates need source acceptance.

Nine original horizon residuals:

```
1RB1LA1RC0LB0RD0LB1RE1LB0RF---1LF1RA
1RB1LA1RC0LB0RD1RD1RE1LB0RF---1LF1RA
1RB1LA1RC0LB0RD0LA1RE0LD0RF---1LF1RA
1RB1LA1RC0LB0RD0LC1RE0LD0RF---1LF1RA
1RB1LA1RC0LB0RD---1RE1RD0RF1RD1LF1RA
1RB1LA1RC0LB0RD---1RE1RD0RF1LD1LF1RA
1RB1LD1RC0LB0RD0LB1RE1LB0RF---1LF1RA
1RB1LD1RC0LB0RD1RD1RE1LB0RF---1LF1RA
1RB---1RC0LC0RD0LD1RE0LB0RF1RA1LF1RD
```

Six late descendants:

```
1RB1LA1RC0LB0RD0LB1RE1LA0RF---1LF1RA
1RB1LA1RC0LB0RD0LB1RE1RA0RF---1LF1RA
1RB1LA1RC0LB0RD0LB1RE1LE0RF---1LF1RA
1RB1LD1RC0LB0RD0LB1RE1LA0RF---1LF1RA
1RB1LA1RC0LB0RD0LB1RE1RA0RF---1LF1LC
1RB1LA1RC0LB0RD0LF1RE1RA0RF---1LF1LC
```

Wider forward search and 200k–800k seeded search found no further candidates among these 15. Do not equate timeouts with nonhalting.

## Ten-million-step focused scan: only one horizon table

All fifteen residuals listed above were scanned further with the same exact side scanner. Fourteen reach their sole unassigned slot, so these are finite-score candidates, not conjectured nonhalting machines. Exact counts and queried slots are stored in `raw134_deep_late.json` (maximum 8,280,702 primitive steps). The new `generate_raw134_deep_late.py` emits packed binary integer checkpoints, verifies each 2,048-step interval by kernel decide, explicitly joins the intervals, and uses the existing Agent13 PackedZipper correspondence plus the weighted last-hole certificate. Conservative bound 10,000,000 includes incoming blank delays. Original-source acceptance is pending. The only remaining horizon table is `1RB---1RC0LC0RD0LD1RE0LB0RF1RA1LF1RD` (unassigned **A1**). An independent simple array-tape run through 1,000,000,000 steps found no A1 query; at that point the visited interval was [-21859,17029]. This is only a finite observation, not a proof of nonhalting. A-return observations suggest long alternating 10-block sweeps; investigate exact symbolic macro transitions, not more raw horizon tests.

## Source acceptance and next exact composition

The shared-prefix bank of **51** leaves passed original-source closure [47782877704](https://github.com/FlareZ123/bb6/actions/runs/47782877704), including the 37 later E1 children. The nine primitive late leaves across LA/LB/LF passed [47782194431](https://github.com/FlareZ123/bb6/actions/runs/47782194431). Do not regenerate these merely to reverify. `raw134_lf_late_parent_manifest.json` now enumerates all five two-hole parents and every one of their 24 ordinary C1 assignments, with exact table identity, matching safe theorem or witness, and bound. Totals: 37 accepted, 76 block candidates, 6 deep packed candidates, 1 translated cycle (entry 184196, period 2, right boundary 26). All five parent discovery partitions are now complete; composition remains pending. The C1 halt case uses the accepted Parent*.query and reached_raw_padded plus exact incoming delay ≤5, not a last-hole theorem (E1 is still missing). The bound 10,000,000 covers all 25 branches. Avoid a 157k-step primitive first-query check in receiving cuts: use the parent adapters rather than raw split nodes. The only remaining LF discovery horizon is A1 in the table stated above. No global decrement.
