# Raw40 E1 continuation — 2026-11-29 Agent 42

**Discovery level; original-source acceptance pending.** Both previously blocked cylinders now have complete discovery rosters, using asymmetric compact stack summaries independently replayed by the repository's JS checker. This is disjoint from Agent 19's A1=0LE/1LE E0 campaign. The accepted global frontier remains Canonical37. All leaf classifications are exact literal table/ID rosters in the linked JSON, with finite FAR/compact/splice witness data and late traces. The shared C++ enumeration independently regenerates the roster during source preparation, and existing Lean checkers must establish every leaf before promotion.

## A1=0RE: all 19 canonical unresolved E1 cylinders enumerated

| E1 | Open leaves | Candidate weighted maximum / known witness | Unclassified |
|---|---:|---:|---:|
| [0LA](e1-0RE-0LA-discovery.json) | 1120 | 124 | 0 |
| [0LB](e1-0RE-0LB-discovery.json) | 636 | 167 | 0 |
| [0LE](e1-0RE-0LE-discovery.json) | 1259 | 162 | 0 |
| [0LF](e1-0RE-0LF-discovery.json) | 2355 | 16790 | 0 |
| [0RB](e1-0RE-0RB-discovery.json) | 594 | 179 | 0 |
| [0RC](e1-0RE-0RC-discovery.json) | 500 | 135 | 0 |
| [0RD](e1-0RE-0RD-discovery.json) | 394 | 120 | 0 |
| [0RE](e1-0RE-0RE-discovery.json) | 294 | 80 | 0 |
| [0RF](e1-0RE-0RF-discovery.json) | 967 | 316 | 0 |
| [1LA](e1-0RE-1LA-discovery.json) | 627 | 65 | 0 |
| [1LB](e1-0RE-1LB-discovery.json) | 1571 | 504 | 0 |
| [1LC](e1-0RE-1LC-discovery.json) | 748 | 116 | 0 |
| [1LE](e1-0RE-1LE-discovery.json) | 1630 | 9373 | 0 |
| [1LF](e1-0RE-1LF-discovery.json) | 2508 | 748 | 0 |
| [1RB](e1-0RE-1RB-discovery.json) | 361 | 112 | 0 |
| [1RC](e1-0RE-1RC-discovery.json) | 787 | 304 | 0 |
| [1RD](e1-0RE-1RD-discovery.json) | 236 | 111 | 0 |
| [1RE](e1-0RE-1RE-discovery.json) | 515 | 146 | 0 |
| [1RF](e1-0RE-1RF-discovery.json) | 1602 | 370 | 0 |

836,707 canonical enumeration nodes and 18,704 open leaves; 19 complete discovery-level cylinders, including 0LF with its four newly classified leaves. The other 18 have a common candidate weighted bound 9,373, below the already-used 9,475 ten-family/E0 frontier bound. `Raw40E1EighteenCount.lean` proposes the exact 189→171 structural count; `Raw40E1Eighteen.lean` binds all eighteen complete source proofs and proves generic pruning plus the local refinement. Conditional on the earlier 66-cylinder frontier's acceptance and exact disjointness, this would reduce it to 48, but neither global nor 66→48 is claimed accepted here.

The 0LF bound at the 1,000-step enumeration was only 884. A later query at 16,789 moves gives a 16,790-step halting witness with delay zero:
`1RB0RE_1RC0RA_0RD1RC_1LD1LA_1LE0LF_1LAHHH`.
The 1LE late query at 9,372 moves gives weighted 9,373:
`1RB0RE_1RC1LB_0RD0RF_1LD1LA_0LB1LE_HHH0RD`.
The original discovery cutoff is not an upper bound on either cylinder.

0LF formerly remaining literal tables (now all have independently replayed compact certificates):
- 916 `1RB0RE_1RC0RA_0RD0RE_1LD1LA_1LE0LF_1LA---`
- 922 `1RB0RE_1RC0RA_0RD1RD_1LD1LA_1LE0LF_1LA---`
- 1237 `1RB0RE_1RC0RA_0RD0RE_1LD1LA_1LE0LF_1LC---`
- 1238 `1RB0RE_1RC0RA_0RD1RD_1LD1LA_1LE0LF_1LC---`

All four share A/B rightward erasing/writing, D/E leftward sweeps and F0=1LA or 1LC; F1 is the unassigned query. Earlier 500,000 six-state FAR and 2,912 symmetric lag/run parameter tests per machine failed. A new asymmetric parameter search found finite closed two-stack abstractions for all four (table below). The nearby C1=1RC variant really halts, so the proof must use the exact literal tables.

## A1=1RE sibling

| E1 | Open leaves | Candidate weighted maximum / known witness | Unclassified |
|---|---:|---:|---:|
| [0LA](e1-1RE-0LA-discovery.json) | 2097 | 381 | 0 |
| [0LB](e1-1RE-0LB-discovery.json) | 1471 | 774 | 0 |
| [0LC](e1-1RE-0LC-discovery.json) | 1285 | 217 | 0 |
| [0LD](e1-1RE-0LD-discovery.json) | 1122 | 2203 | 0
| [0LE](e1-1RE-0LE-discovery.json) | 1561 | 996 (initial query maximum only) | 32 |

The first four siblings have 192,580 enumeration nodes and 5,975 open leaves; all four now have complete candidate rosters. The next sibling 0LE has 46,825 nodes and 1,561 opens, of which 1,293 FAR and 236 compact candidates close 1,529, leaving 32. 0LD formerly remaining ID 867:
`1RB1RE_1RC1LF_0RD0RC_1LD1LA_---0LD_0LA1LF`.
Five late queries in 0LD are recorded; ID 867 now has an independently replayed asymmetric lag certificate. Continue the remaining A1=1RE cylinders from the local cut. Do not re-enumerate these five unless regenerating proof data.

## New asymmetric abstract fixed points

Parameters for `n` are widths; for `l` they are `[lag, runs, c0, c1, m0, m1]`. The left and right stack summaries are deliberately different. All five closed under the independent `discover_compact.js::solve` with a 30,000-state cap, and the exact literal ID rosters have no duplicates or missing leaves. This is reproducible proof-data discovery; `prepare_e1_child.py` must regenerate the compact automata and Lean `FastBiDFA` must check them.

| Child / ID | Kind | Left | Right | Reachable states | Incoming edges |
|---|---|---|---|---:|---:|
| 0RE/0LF 916 | n | 4 | 9 | 3629 | 295 |
| 0RE/0LF 922 | l | 2,1,3,3,3,8 | 9,1,1,3,6,5 | 25411 | 1443 |
| 0RE/0LF 1237 | l | 0,3,3,3,8,3 | 9,1,1,3,1,1 | 22073 | 655 |
| 0RE/0LF 1238 | l | 3,1,1,1,3,5 | 6,2,2,2,2,3 | 29608 | 875 |
| 1RE/0LD 867 | l | 0,2,1,1,3,6 | 3,4,3,2,6,2 | 16151 | 1173 |

The candidate weighted maxima 16,790 and 2,203 are supported by exact late-query witnesses and complete discovery rosters; they are not yet source-accepted. These two additional cylinders are disjoint from the eighteen-child roster, but a kernel-consumed local cut is still required.

## Reproducibility and source verification

- `enumerate_shared.js` reuses the common first-hole trace prefix while maintaining DFS leaf order, translated-cycle window and exact maximum scoring; load alongside `discover_compact.js` (bind `f` with parse/show). The independent C++ enumerator is the preparation authority.
- `Raw40AnyStateCrossing.lean` generalizes the existing involution A↔C to A↔any state, preserving original blank-root entry under reflection and state relabeling. Seven 0LF, two other 0RE and eleven 1RE splice witnesses have finite premises replayed by Agent19's independent checker; the corresponding Lean modules are candidates pending compilation.
- `prepare_e1_child.py FAMILY CHILD` regenerates FAR, compact and modular checker inputs; requires zero unclassified leaves. `prepare_e1_eighteen.py` prepares all 18 complete 0RE children plus exact witness roots, with chunked primitive replay of long halting witnesses.
- Original-source aggregate `Raw40E1Eighteen.lean`: [run 46266314349](https://github.com/FlareZ123/bb6/actions/runs/46266314349), queued.
- Lightweight structural count `Raw40E1EighteenCount.lean`: [run 46266309544](https://github.com/FlareZ123/bb6/actions/runs/46266309544), queued.
- The old single 0LA run 46262241865 was cancelled because it pinned an incorrect zipper witness representation; corrected by commit 287648352fc43e42aa49f9eca1060e0a98d5fde2. The aggregate regenerates exact zipper endpoints.
- Aggregate preparation and the generic arbitrary-state crossing source have not been compiled locally: the local shell/Python runtime returned ClientError. The GitHub CI queue is substantial. No source acceptance, no frontier decrement, no publication claim until successful checking.
- For a smaller focused source job, use `raw40-e1-child` profile with a tracked exact root; first generate exact witness source with `prepare_e1_eighteen.emit_exact`. Do not enqueue redundant work if an appropriate accepted artifact is already available.

**Totals across both branches:** 1,076,112 enumeration nodes, 26,240 open leaves, 23 complete candidate cylinders, 32 outstanding literal leaves in the newly enumerated 0LE sibling. These are intermediate research artifacts, not a complete Raw40 Cover or BB(6) proof.
