# Exact Raw139 E1=1RB parent: conditional split and candidate closure

Parent [7,24,11,24,14,24,24,16,24,7,24,24], seven holes. The C1 query is at primitive time 6. The original-source `Raw139E1OneRBC1Split.lean` was compiled locally with Lean 4.36.0-rc2 against shared source artifact 15175093456. Seven exact ordinary choices (1,3,7,11,12,14,16) are proven nonhalting at every weighted bound; the halt alternative is bounded by 12. The remaining 17 ordinary child Covers suffice for the parent Cover. The three audited theorems use only standard axioms.

## Candidate banks

Original C++ replay.cpp (blob 6246cc5516f3e90e5f04e0e00c5bb2b71416f36b) at cutoff 140 and FAR2, independently reclassifying exact ordered open tables with block FAR / physical trace witnesses. For a later multi-hole first query, the new graft procedure replaces just the relevant OPEN node by a 24-way split. It preserves all ordinary children, uses the original halt-sibling rule, and feeds the entire grafted tree to the existing kernel checker. No standalone candidate is accepted as a proof.

| C1 code | Split nodes at cutoff 140 | OPEN leaves | Candidate bound |
|---:|---:|---:|---:|
|0|25337|1309|11145|
|2|34293|4363|11977|
|4|19609|449|799|
|5|29170|6745|4 unresolved leaves|
|6|18484|937|367|
|8|11988|815|392|
|9|23467|3067|1 unresolved leaf|
|10|20683|12417|942640|
|13|16745|1277|2290|
|15|13275|2547|4423|
|17|10559|1136|12086|
|18|19996|1111|2876|
|19|11838|1794|1023|
|20|34606|2328|803|
|21|27191|3306|1199|
|22|39754|5335|1 unresolved leaf|
|23|22014|3168|1370|

Fourteen candidate-complete children, not source-accepted; code 10 includes a candidate first halt query at 942634 ordinary transitions, independently observed by exact finite simulation, requiring a verified long trace. The original six hard leaves (all one-hole tables) are listed below. Three code-5 leaves with F0 as their only hole now have an all-time mathematical nonhalting proof; see [two-cell excursion counter](ExcursionCounterNonhalting.md). Their paper decisions are **not yet source-accepted Lean Covers**. The other three remain mathematically unresolved:
- code 5: [7,12,11,14,14,5,0,16,20,7,24,13], [7,12,11,14,14,5,0,16,20,7,24,7], [7,20,11,2,14,5,24,16,1,7,12,0], [7,12,11,14,14,5,0,16,22,7,24,15]
- code 9: [7,6,11,17,14,9,20,16,24,7,22,2]
- code 22: [7,17,11,21,14,22,24,16,3,7,18,8]

None of these literals matched the expanded current community roster under the 24 A/B-fixing permutations. This is routing evidence only, not a decision. Prioritize available external certificates or generalizable proofs. The existing manual agent3-onelb-compose workflow can now check the two smaller complete candidate banks E1RBC104 and E1RBC108. The others remain uncompiled. The three paper-proved cylinders are not yet consumed by the source checker; the complete C1=5 child remains open. No complete E1=1RB Cover or global Canonical decrement is claimed.

## New C1=0RC hard-leaf decision

The sole code-9 leaf `[7,6,11,17,14,9,20,16,24,7,22,2]` now has an all-time mathematical nonhalting proof via a quadratic-time two-run sweep; see [C1Code9Sweep.md](C1Code9Sweep.md). Its authentic root reaches the growing family S(n) at the 18-step prefix and each return has exact cost 3n²+15n+14. The proof avoids E0 for every n and therefore all completions. This is not yet a Lean Cover or a complete C1-code-9 replay-tree graft.

## New remaining code-5 decision

The exact leaf `[7,20,11,2,14,5,24,16,1,7,12,0]` now has an all-time mathematical proof by nested binary-counter increments, unwind and overflow; see [C1Code5NestedCounter.md](C1Code5NestedCounter.md). In particular the authentic E-on-marker counter visits every positive integer and never queries D0. This is a mathematical decision, not yet an original-source Lean Cover. Together with the source-accepted three excursion leaves and the new code-9 mathematical decision, only the code-22 leaf remains mathematically unresolved among the original six hard leaves. All replay-tree grafts and the whole parent are still pending.
