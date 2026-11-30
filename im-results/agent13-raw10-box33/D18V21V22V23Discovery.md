# D18V21 / V22 / V23 first-hole discovery and proof closure (2026-11-30)

Each child fixes D0=18 and E0=v in Raw10 box33. Each has 25^6=244140625 completions. Discovery uses the existing first-hole traversal, n-gram closure, extended trace (2048-step cap), and RLE abstraction. Local discovery replicas are untrusted; the independent source replay is authoritative. No coverage credit until the entire weighted cylinder proof checks.

| E0 | ngram failures / open | Extended trace open / halt / side / cycle / hole | RLE certified candidates / open | residual exact machines |
|---|---:|---:|---:|---:|
| 21 | 1051 / 19150 | 918 / 130 / 3 / 0 / 0 | 909 / 918 | 9 |
| 22 | 1816 / 25659 | 1505 / 341 / 50 / 16 / 4 | 1482 / 1505 | 23 |
| 23 | 1243 / 27841 | 1158 / 175 / 24 / 6 / 5 | 1143 / 1158 | 15 |

## V21
All nine hard tables have exact source-level Lean proofs (standard axioms propext and Quot.sound).
- Box33D18V21Counter.lean: m0,6,7,8; base-four packet [0,lo,hi], parametric carry and reset.
- Box33D18V21Unary.lean: m3,4,5; unary growth, m3 P(5k+3) -> P(5k+5) -> P(5k+8), m4/5 P(5k+2) -> P(5k+7).
- Box33D18V21Blocks.lean: m1,2; root A with left blank and right word 001110 (11110)^(n+2) 1110 (11110)^(n+1) 11 (full right includes scanned bit). 18 composed sweep identities, repeat word 00110 on left. Entry 272/294, root n -> n+1.
- Full replay 46335446676, dispatched 01:32 UTC. All nine exact tables wired in replay_direct.py.

## V23
The final direct-replay census now contains **15 exact residual tables**: four hand-written source proofs and eleven auto-generated proof modules. The eleven formerly listed as candidates (m0,2,3,4,5,7,9,10,11,12,13) were all found by `auto_run_summary`; the final manifest has `unresolved=[]` and `auto_missing=[]`. The complete table/module mapping and search counts are preserved in [D18V23ResidualTables.json](D18V23ResidualTables.json).
- Box33D18V23Counter.lean (m6,8,14): D/F root with low flag and radix-four packets [0,lo,hi] or [lo,hi,hi], positive carry/reset macros.
- Box33D18V23Last.lean (m1): fixed left marker 011 and flag plus packets [lo,lo,hi], entry 11. Exponentially lengthening sweeps are counter overflow.
- AutoRun modules Box33D18V23AutoRun0 through Box33D18V23AutoRun10 cover the other eleven exact tables; their individual trace counts are in the JSON census.
The first full replay 46336547563 was cancelled before the source/kernel closure completed. A fresh full replay at weighted bound 1,000,000 is running as workflow 46373783635 (dispatched 07:26 UTC). Treat D18V23 as **not source-accepted** until that run's Lean kernel and standard-axiom audit succeed.

## V22
Residual machine list in deterministic RLE failure order, encoding 0=halt and 1+4*q+2*w+r for other transitions (q A=0...F=5).
```
0 8 15 11 7 1 13 18 6 22 0 8 24
1 8 1 11 20 1 13 18 6 22 0 6 24
2 8 9 11 20 1 13 18 11 22 0 4 24
3 8 0 11 18 1 13 18 7 22 24 15 20
4 8 1 11 0 1 13 18 5 22 2 4 20
5 8 0 11 20 1 13 18 13 22 4 5 18
6 8 0 11 20 1 13 18 9 22 4 5 18
7 8 0 11 24 1 13 18 19 22 9 4 17
8 8 1 11 13 1 13 18 24 22 0 3 16
9 8 1 11 3 1 13 18 24 22 0 3 16
10 8 9 11 0 1 13 18 16 22 24 7 14
11 8 9 11 7 1 13 18 24 22 0 3 14
12 8 22 11 4 1 13 18 15 22 11 0 6
13 8 22 11 4 1 13 18 15 22 9 0 6
14 8 16 11 0 1 13 18 24 22 17 19 4
15 8 0 11 16 1 13 18 24 22 7 9 4
16 8 0 11 24 1 13 18 19 22 12 15 4
17 8 0 11 24 1 13 18 19 22 12 11 4
18 8 0 11 24 1 13 18 17 22 17 19 4
19 8 0 11 24 1 13 18 17 22 9 19 4
20 8 0 11 24 1 13 18 13 22 9 15 4
21 8 0 11 24 1 13 18 13 22 3 15 4
22 8 6 11 14 1 13 18 5 22 0 4 3
```
- m0 observed halt after 25926 nonhalting transitions (halt read next), wired as late witness; must check by replay.
- m1,3,4,7,10,12,22 finite-summary candidates state counts 80,75,166,37,80,161,61. Extended profile enabled.
- m14,16,17,18,19 proved by Box33D18V22Counter.lean, locally checked exact file blob 8975dfab2a8f2b674fef94489439233f057294bb, axioms propext and Quot.sound, commit 81880814. Root E scan 0 with blank left and right flag plus digit list, [lo,lo,hi] for m14, [0,lo,hi] otherwise; m16/17 flag stays true, others toggle. Three-transition carry loop, reset either D->E->C->D (m16/17), E erasure (m14/18), D->E->C->D left erasure in groups of 3 (m19). Integrated commit 27b3fd4e.
- Nine of the ten previously hard leaves are now source-checked and consumed by exact table equality in replay_direct.py (8cdb451b, 62e9a2fd):
  - m5,6: Box33D18V22LeftRadix.lean, 56571023; source closure 46343834147. Three-bit radix-four packets [0,lo,hi], shared root flag and alternating eraser for m6.
  - m20,21: Box33D18V22ResetRadix.lean, 2e87ee9e; source closure 46344334688. Three-bit radix-four packets, offset root and marker, flag restoration.
  - m8,9,11: Box33D18V22QuadRadix.lean, 07762df7; source closure 46344579693. Four-bit radix-four packets [lo,lo,lo,hi], unary or alternating 01 marker.
  - m15: Box33D18V22SextRadix.lean, 8bbfd6ca; source closure 46345738203. Radix-six digits 0000,0100,0001,0101,0011,0111; maximum carries four bits, stop erases marker in three-step D/F/C cycles. The first attempt 46345514169 exposed lookahead on the zero head of the next packet; the accepted source explicitly requires that zero.
  - m13: Box33D18V22M13Transducer.lean (612fa7b9) and Box33D18V22M13.lean (1a7e0d4f); source closure 46346097961. The root suffix transducer has rules 00s→01s, 110s→011s, 01s→11 I(s), 111s→010 I(s). A learned 11-state DFA has an exact 64-state product certificate proving closure and definedness after three zero padding bits. Lean proves the nested carry semantics for arbitrary left marker and tail, and unbounded positive root return. The product proof, not the empirical training set, is authoritative.
- m2: Box33D18V22M2Language.lean (d7f4e6e1, 17cc9727) and Box33D18V22M2.lean (ff5bb6be, d70648ad); source closure **46347983063 succeeded**. Stationary A0 root at absolute position 0, blank left, full right 0010 plus suffix. Entry is exactly 20 raw moves. From 2,000,000 sample moves (37,040 completed returns), extracted 17 nonempty crossing histories (maximum ten crossings per boundary). The resulting finite edge relation is proved, not assumed, by exact stream excursion-chain composition: each edge lifts the child's right-excursion sequence to its parent, preserving arbitrary exterior tape; fixed two-cell left side and four-cell right prefix compose the root return. A nine-state DFA and 76-state finite-product certificate prove existence of an accepted return for every accepted suffix after eight zero padding bits. The empty suffix is accepted. Lean proves infinite positive root returns and exact source-table nonhalting. No bound on future empirical crossing counts is assumed. Discovery script discover_crossing_return.js (54f41fae) preserves the approach, with emitted candidates explicitly untrusted. 
- **All ten previously hard V22 leaves now source-checked**, m2 integrated by exact table equality da87567c; full direct route enabled 204a8980. Full replay dispatched 03:37:49Z. Seven finite-summary candidates and m0 halt witness still require complete source replay. No V22 Cover, parent coverage credit or global frontier decrement asserted yet.
- V12 and V21 earlier full proof generation and Lean compilation succeeded (runs 46332746674 and 46335446676), including sourceBound standard-axiom output, but the workflow then failed on the manifest input path emit_run_summary.py (the actual invoked emitter is emit_run_summary.js). Corrected shell provenance path at 543626e1. Generated and diagnostic artifacts can be staged or recovered rather than re-running heuristic discovery. Do not count an accepted artifact until its manifest and axiom audit are recovered.
