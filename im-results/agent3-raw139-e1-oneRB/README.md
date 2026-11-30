# Exact Raw139 E1=1RB parent: conditional split and candidate closure

Parent [7,24,11,24,14,24,24,16,24,7,24,24], seven holes. The C1 query is at primitive time 6. The original-source `Raw139E1OneRBC1Split.lean` was compiled locally with Lean 4.36.0-rc2 against shared source artifact 15175093456. Seven exact ordinary choices (1,3,7,11,12,14,16) are proven nonhalting at every weighted bound; the halt alternative is bounded by 12. The remaining 17 ordinary child Covers suffice for the parent Cover. The three audited theorems use only standard axioms.

## Resolved hard leaf: code 22

The exact E-boundary return grammar reduces the sole unresolved hard leaf to avoidance of two parity-dependent regular cylinders. [C1Code22Boundary.md](C1Code22Boundary.md) gives the nine-case macro, invariant and evidence boundary; [C1Code22Boundary.lean](C1Code22Boundary.lean) was source accepted in run 46366343661; [C1Code22Physical.lean](C1Code22Physical.lean) supplies the exact physical Cover equivalence, accepted in run 46367685370. [C1Code22Rational.lean](C1Code22Rational.lean) and [C1Code22Regular.lean](C1Code22Regular.lean) reduce all-time avoidance to finite DFA closure conditions; the original-source conditional Cover theorem passed run 46369933869. The alternative [moving-root double-pump certificate](C1Code22MovingPump.md) now establishes the unconditional Cover by 48 finite prefix paths and 18 parametric phases, with two pumped blocks. The full original-source Lean theorem `BB6.Agent3C1Code22MovingRoot.pump_cover` and ordinary-axiom audit passed [run 46403626124](https://github.com/FlareZ123/bb6/actions/runs/46403626124), artifact 15371592345. The whole C1=22 cylinder replay has been dispatched; no cylinder-wide Cover is claimed yet.

## Candidate banks

Original C++ replay.cpp (blob 6246cc5516f3e90e5f04e0e00c5bb2b71416f36b) at cutoff 140 and FAR2, independently reclassifying exact ordered open tables with block FAR / physical trace witnesses. For a later multi-hole first query, the new graft procedure replaces just the relevant OPEN node by a 24-way split. It preserves all ordinary children, uses the original halt-sibling rule, and feeds the entire grafted tree to the existing kernel checker. No standalone candidate is accepted as a proof.

| C1 code | Split nodes at cutoff 140 | OPEN leaves | Candidate bound |
|---:|---:|---:|---:|
|0|25337|1309|source accepted, 11145 (46400029716)|
|2|34293|4363|11977|
|4|19609|449|source accepted, 799|
|5|29170|6745|source accepted (46334237470)|
|6|18484|937|source accepted (46370513656), bound 367|
|8|11988|815|source accepted, 392|
|9|23467|3067|source accepted (46334233511)|
|10|20683|12417|942640|
|13|16745|1277|source accepted, 2290|
|15|13275|2547|source accepted, 4423 (46400054524)|
|17|10559|1136|source accepted, 12086|
|18|19996|1111|source accepted, 2876|
|19|11838|1794|source accepted, 1023|
|20|34606|2328|803|
|21|27191|3306|1199|
|22|39754|5335|hard leaf source accepted; whole cylinder replay pending|
|23|22014|3168|1370|

Eleven of the seventeen residual child cylinders now have source-accepted Covers; all seventeen are mathematically candidate-complete. code 10 includes a candidate first halt query at 942634 ordinary transitions, independently observed by exact finite simulation, requiring a verified long trace. The original six hard leaves (all one-hole tables) are listed below. All six of the original hard leaves are now source-accepted Lean Covers. Three code-5 leaves with F0 as their only hole use the [two-cell excursion counter](ExcursionCounterNonhalting.md); the remaining code-5 leaf and code-9 leaf use new proofs below. Code 22 was the final mathematical obstruction, now source accepted:
- code 5: [7,12,11,14,14,5,0,16,20,7,24,13], [7,12,11,14,14,5,0,16,20,7,24,7], [7,20,11,2,14,5,24,16,1,7,12,0], [7,12,11,14,14,5,0,16,22,7,24,15]
- code 9: [7,6,11,17,14,9,20,16,24,7,22,2]
- code 22: [7,17,11,21,14,22,24,16,3,7,18,8]

None of these literals matched the expanded current community roster under the 24 A/B-fixing permutations. This is routing evidence only, not a decision. Prioritize available external certificates or generalizable proofs. Five exact child Covers (codes 4, 5, 6, 8, 9) are accepted. The code-6 artifact is 15355388483, SHA256 eac2c704689761268d48db8983671c95e53d8eb24d79076465144e98adca285e. The new `Raw139E1OneRBC1Join.lean` and `consume-five-banks.py` compose those five exact Covers at the common bound 1048576, leaving twelve hypotheses [0,2,10,13,15,17,18,19,20,21,22,23]. This join is source accepted in run 46398666262. Four additional child Covers 13, 17, 18, 19 are source accepted in runs 46395620539, 46395637018, 46395629490, 46395613771 respectively. Additional source-accepted Covers are code 0 (run 46400029716) and code 15 (run 46400054524); all eleven exact pins are in `accepted-e1rb-pins.json`. The six outstanding full-cylinder runs are code2 46400037671, code10 46400046565, code20 46400061980, code21 46400069920, code23 46400077482, code22 46404288613. After these succeed, append exact ZIP digest pins and dispatch `E1RBFull` in `agent3-onelb-compose.yml`; the generalized composer generates a single all-17 theorem and full closure. The proposed normalized 44→43 receiving theorem in `Raw139E1OneRB43.lean` retains both RD and RB Covers explicitly. Its first check lacked generated dependency ZeroRCExact; the corrected `consume-normalized43.py` uses the same pinned normalized producer closure as the previously accepted 44-row interface. The corrected original-source conditional receiving theorem passed run [46405522295](https://github.com/FlareZ123/bb6/actions/runs/46405522295); the full RB Cover is still an explicit hypothesis, not a certified roster decrement. All identified hard leaves have been formally decided; the remaining work is kernel composition and certification of whole cylinders. No complete E1=1RB Cover or global Canonical decrement is claimed.

## New C1=0RC hard-leaf decision

The sole code-9 leaf `[7,6,11,17,14,9,20,16,24,7,22,2]` now has an all-time mathematical nonhalting proof via a quadratic-time two-run sweep; see [C1Code9Sweep.md](C1Code9Sweep.md). Its authentic root reaches the growing family S(n) at the 18-step prefix and each return has exact cost 3n²+15n+14. The proof avoids E0 for every n and therefore all completions. [C1Code9Sweep.lean](C1Code9Sweep.lean) establishes `BB6.Agent3C1Code9Sweep.cover`, accepted in run 46332814807 and again in run 46334229577. The complete code9 replay-tree graft passed run 46334233511, artifact 15341606332, SHA256 b7119ef420d34e90ee8530275fb88bd59fb5b7d568e4b93ee809417c9bb2f77a.

## New remaining code-5 decision

The exact leaf `[7,20,11,2,14,5,24,16,1,7,12,0]` now has an all-time mathematical proof by nested binary-counter increments, unwind and overflow; see [C1Code5NestedCounter.md](C1Code5NestedCounter.md). In particular the authentic E-on-marker counter visits every positive integer and never queries D0. [C1Code5Nested.lean](C1Code5Nested.lean) establishes `BB6.Agent3C1Code5Nested.cover`. Both new theorems and the three excursion-counter theorems passed original-source Lean 4.36.0-rc2 and standard-axiom audits in [run 46334229577](https://github.com/FlareZ123/bb6/actions/runs/46334229577) (checkout `efb690abc6640094c07392ad5cc5ab2fae83280e`; artifact 15339601394, SHA256 e14b3233322c66e68317c745dd6888c36baf2b9b2c26ec5ae60e502993e85218). The new proofs use authentic blank-root induction, not finite extrapolation. Graft implementation commit `2d180683cb6fec40295e973d8ea21869cd8a7328`; code9 checker run 46334233511, code5 checker run 46334237470. Both runs passed. Code5 artifact 15344423838, SHA256 cf8f86085859763b6a3d18443131c2ee53006360736f01131d1494cd5414e50b. Code9 artifact as above. No complete E1 parent or global roster decrement follows yet.
