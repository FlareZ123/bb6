# Raw46 / C1=1LB canonical child

**Status: 14 of 20 canonical B/1 ordinary choices have unconditional locally kernel-checked Covers at weighted bound 2,135.** Exact parent: `1RB---_1RC---_0RD1LB_1LD0LC_------_------`, cut 4, six unknown slots. Its authentic first unresolved query is B/1 at time 9. The canonical 1,000-step, 256-lookback candidate tree has 4,549 splits, 84,500 cycle leaves, 18,789 last-hole leaves and 1,319 open leaves. The 1,319 open candidates have existing 1,294 FAR, 23 growth, one nested and one late witnesses. Candidate classification alone does not prove a complete Cover.

The new proof-only join `BB6.Agent12Raw46CoverJoin.coverSplit` combines independent child Covers using the checked first-hole query (including the immediate-halt bound) and exact canonical fresh-state transport. The selected 14 covers, including the two large B1=0LA/1LA subtrees, have 476 internal splits, 8,444 cycle, 2,452 last and 58 FAR leaves. Lean 4.36.0-rc2 compiled all 50 generated groups and the base/export modules against accepted Raw58 core artifact 15090715339. The 14 exported `BB6.Agent12Raw46ProofOnly.cover_<move>` profiles are [propext, Classical.choice, Quot.sound]. The additional `cover_of_six` theorem in [Raw46ProofOnlyCut.lean](Raw46ProofOnlyCut.lean) was checked locally and reduces the exact parent to six remaining B/1 Covers: 0LE, 0RA, 0RE, 1LE, 1RA, 1RE. It also checks the original literal parent table and FirstHolePath. No source CI acceptance or global decrement is claimed.

The candidate weighted bound is now **2,135**, rather than the initial cutoff-derived 398. The late table `1RB0LE_1RC1RE_0RD1LB_1LD0LC_0RB0LF_---1LA` reaches its sole missing row F/0 after exactly 2,134 ordinary moves. [Raw46Late.lean](Raw46Late.lean) proves both the exact last-hole audit check at 2,135 and halting attainment when this hole is filled with halt. Both theorems passed local Lean 4.36.0-rc2 against accepted Raw58 core artifact 15090715339; axioms: propext, Classical.choice, Quot.sound.

The nested table `1RB1LF_1RC0RE_0RD1LB_1LD0LC_---1RF_1LA0RB` is proved nonhalting for every compatible completion by [Raw46NestedA.lean](Raw46NestedA.lean). With left list including the scanned cell, let A(j)=A([],1^(3j+5)) and B(n,j)=B(001 (001)^n 011 (001)^j 01,[]). The exact steps are A(j)→B(0,j), cost 13+3j; B(n,j+1)→B(n+2,j), cost 31+8n; B(2j,0)→A(2j+2), cost 23+10j. Blank reaches A(0) after 14 moves, and positive-cost iteration proves all-time nonhalting. The epoch cost is 8j²+36j+36 by summing the recursive cost. Local Lean checked epoch and never with [propext, Quot.sound]. The 23 other growth proofs passed local Lean with the same axiom profile.

## Reproduction and acceptance

[spec.json](spec.json) pins the canonical ordered open list, compact FAR bank/index (base62 digits), exact pump seeds and the two exceptional leaves. [generate.py](generate.py) reuses Agent2's enumerator, Agent31's FAR mask generator and Agent10's symbolic sweep and canonical audit generators. Run it with an output directory; compile the base and dependency-ordered groups in an environment containing the accepted core, then the final `Raw46OneLBData.lean`. The generator deliberately uses the already established pump seeds instead of rerunning discovery. The locally checked pump proofs were generated with equivalent phase-by-phase induction; the complete grouped audit uses the exact same parent, counts, masks and leaf predicates.

[proof_only.py](proof_only.py) is the resumable proof-only generator; [canonical_enumerate.cpp](canonical_enumerate.cpp) reuses the existing classifier and prunes only noncanonical labels (ordered open SHA-256 matches spec). Generate into a clean directory using `python proof_only.py OUT 150` for the accepted subset, set LEAN_PATH to OUT and the accepted core, and run `python compile_proof_only.py OUT 2 100` repeatedly until all modules compile; inspect the export and cut axiom profiles. This repository adapter is the generalized form of the locally checked generator; optional hard-witness generation for remaining branches remains to be checked as part of their complete Cover. The local build's accepted source checker blob is `7f31340ba1808db079f2a5633ee61684b34cc68f`; open-list and index SHA-256 are pinned in spec.json. The full source-checked Cover is not yet claimed. This is one child distinct from Agent10's C1=0RB work, and cannot by itself remove Raw46 from Canonical38.

## Full canonical source-closure attempt (29 Nov 2026)

The earlier proof-only join generated unconditional local Covers for 14 of the 20 ordinary B/1 children and a conditional `cover_of_six` for the six remaining children. The full generator `generate.py` is a stronger route: it reconstructs the entire cut-4 canonical tree and attempts one unconditional Cover for the complete C1=1LB child, rather than leaving six B/1 premises.

The pinned census in `spec.json` is:
- 4,549 split nodes;
- 84,500 cycle leaves;
- 18,789 last leaves;
- 1,319 open leaves;
- 23 pump-table seeds;
- open-list SHA-256 `2959d31c2d1c340530bdb17673b4a2994adf68b931ee7ae4a9a82721bd976b35`.

The existing shared manual workflow now has profile `raw46-onelb-full`. Run **46241012064** completed its full generator step successfully, including the generator's census and open-digest assertions. Its exact root target is `BB6.Agent12Raw46OneLB.cover : Cover (WeightedBound 2135) parent`, with an explicit `parent_table` theorem for this literal table:

```
1RB---_1RC---_0RD1LB_1LD0LC_------_------
```

**Status: Lean source-closure compilation and the selected-root axiom/manifest audit are pending.** The successful generator step is computational evidence, not yet an accepted Lean Cover. Do not promote this child to `results/` or use it to decrement Canonical38 until all source-closure and standard-axiom checks pass.

The follow-on root assembly is prepared in `../agent12-raw46/Raw46RootAfter1LB.lean`. If run 46241012064 passes, shared workflow profile `raw46-root-after1lb` can reuse its compiled source-closure artifact to source-check `BB6.Agent12Raw46.cover_of_nine`, which discharges C1=1LB and leaves nine C1 child Covers at root bound 7014. This remains a conditional root interface, not a complete Raw46 Cover.
