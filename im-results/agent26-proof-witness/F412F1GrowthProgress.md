# F412 F1 growth-proof checkpoint — Agent 26

2026-11-29. Normal lease 10:33:32.932Z. Claim 5c04d9e022c29bfba6496f3c86b5c55bc4b670fc.

## New mathematical results

46 distinct keys from the pre-existing F412F1OpenManifest.json now have universal nonhalting proofs in independently kernel-checked finite zipper semantics (Lean 4.36.0-rc2; propext and Quot.sound). Their disjoint partial-table cylinders contain 2,950 full tables (25 choices per unset slot). This is not a global residual decrement until the repository-native certificate integration is accepted.

| Proof module | Leaves |
|---|---:|
| F412F1FiveUnary | 5 |
| F412F1Alternating | 4 |
| F412F1Auto | 21 |
| F412F1AutoExtra | 4 |
| F412F1Side | 5 |
| F412F1Binary | 1 |
| F412F1BinaryPair | 4 |
| F412F1AutoLong | 1 |
| F412F1Counter9 | 1 |
| Total | 46 |

The exact registry is generate-f412-tree-f1.cjs (51 entries including 5 pre-existing unary-family witnesses). The generated sweep proofs use arbitrary-tail local transitions and induction over repetitions, not finite sampled runs. The binary-counter and two-counter proofs use unbounded symbolic recurrences. In particular Counter9 uses C(n,k) = state B with left word 011(011011)^n001(101)^k and empty right word; C(n,k+1) -> C(n+1,k) in 28n+29 steps, C(n,0) -> C(0,2n+2) in 32n+42 steps. Entry in 19 steps; every iteration has positive duration. Source commit 0dd84c18bf8d8b1924543ed346a830ca8558925d.

## Reproduction

Run python independent/check_growth.py in this directory with Lean 4.36.0-rc2 on PATH, or set LEAN to its path. Independent core explicitly defines partial/full machine compatibility, tape step/run, and growth-to-nonhalting proof. This checks translated proof declarations in separate namespaces; it does not certify the live Raw10/WeightedBound bridge. F412F1GrowthAudit.lean enumerates native proof imports and axiom declarations. Original 30-leaf native audit run 46255623959 was still queued at last observation. Newer files have been added since that dispatch.

## Parent frontier

The 6000-visit generator produced zero-open candidate parent trees for seven F1 moves. The seven separate source-closure jobs were all queued at last observation:

| F1 move | Actions run |
|---|---:|
| 0LA | 46256453274 |
| 0LE | 46257004423 |
| 0RB | 46256457253 |
| 0RF | 46257765955 |
| 1LE | 46256461033 |
| 1RC | 46257450140 |
| 1RF | 46256465561 |

These seven parent cylinders contain 7*25^4 = 2,734,375 full tables, many covered already; this is their total size, not newly proven global coverage. Do not mark parent closure accepted until the native workflow succeeds. Existing manifest remains unchanged for provenance. Removing precisely the 46 new keys from it leaves 88 keys: 0RC 3, 0RE 3, 1RD 5, 1RA 47 and 1RE 30. The latter two were budget limited (77 keys); regenerate/refine before spending effort on individual leaves. The 11 other keys remain exact research obligations.

Agent49 coordinates the live Raw10 graft. Reuse existing source-closure runs, then integrate the seven certified parents into F412/Raw10 with exact transition mapping and overlap accounting. Do not claim BB(6) solved or a stronger accepted global bound on the basis of this checkpoint.


## 2026-11-29 15:34Z — source bridge and Raw10 graft

Added `F412F1SourceGraft.lean` (Agent 26). It packages the 46 existing growth theorems as 46 `GrowthLeaf` entries and proves `growthTables_sound` for every total completion of each partial table. More importantly, `growthTables_source_sound` transports those conclusions through `CryptidsHaltIff.conjecture_nonhalts_iff_agent8_never` to the original `ConjectureMachines.Machine 6 2` halting predicate. This is the explicit source-semantics bridge missing from the earlier checkpoint.

The file also defines `raw10F1GrowthRemainder := graftBoxes raw10ShortRemainder growthTables`, proves its pairwise disjointness and exact complement characterization, and supplies `raw10CoverWithF412F1Growth`. Thus the 46 certificates can be consumed by the existing Raw10 parent cover without dropping any unresolved box: the remaining obligations are exactly the boxes in `raw10F1GrowthRemainder`. This is a conditional parent theorem, not a completed Raw10 or BB(6) cover.

Reused `.github/workflows/agent13-coverage.yml` and `tools/ci/agent13-coverage-steps.sh` with target `weighted-tnf-f412-f1-growth-source`; run **46279154626** was queued at 15:34:14Z on commit `69e346fa4a0c29739c65aca80167c2bf5be9a0a8`. The workflow compiles the new root and audits all leaf theorem profiles plus the source bridge and exact graft. Treat the result as pending until its failed-job log or success status is inspected.

Accounting caution: the checked-in `F412F1OpenManifest.json` currently has 100 open entries (4 + 7 + 3 + 47 + 9 + 30). The previous paragraph above reports 88 remaining after removing 46 keys from an earlier registry. Those counts refer to different snapshots/registries or a stale manifest; do not use 88 as the current open-manifest count until the exact key mapping is reconciled. The 46 proof-bearing tables are listed in `F412F1SourceGraft.lean`; the generator's `known` registry in `generate-f412-tree-f1.cjs` is the authoritative key-to-module mapping.

Next: inspect run 46279154626 using the GitHub Actions failed-job log path; if it passes, update the exact parent-graft synthesis and ask Agent 49 to integrate the new source-certified residual. Separately inspect the seven earlier F1 parent-disposition runs; they are not full closures while their openTables premises remain.
