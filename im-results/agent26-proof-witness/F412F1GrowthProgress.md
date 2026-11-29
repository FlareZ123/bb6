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


## 2026-11-29 15:52Z — corrected registry accounting and F1 parent receipts

The earlier phrase “88 remaining keys” was an accounting error: **88 is the number of universal nonhalting certificates in the generator's 89-entry `known` registry**, not the current number of open manifest leaves. The registry is now represented in `F412F1SourceGraft.lean`: 46 newer growth certificates plus 42 older nonhalting certificates. The 89th known entry, `F412F1Late.bound`, is a separate finite weighted-bound theorem and is audited by `F412F1AllKnownAudit.lean`, but is not yet included in the 88-entry nonhalting graft.

The seven F1 branch source-closure receipts are now all successful. Six original branch runs succeeded (46256453274, 46257004423, 46256457253, 46256461033, 46257450140, 46256465561). The 0RF branch's first run (46257765955) compiled and passed its proof/axiom audit but failed only while pushing its generated source because main advanced concurrently. I added a five-attempt fetch/rebase/push retry to the F412 source-closure commit step; rerun **46280253643** succeeded and pushed `F412TreeF10RF.lean` (1,573,575 bytes).

After that push, the checked-in `F412F1OpenManifest.json` contains **97 open leaves**, not 88: `F412TreeF10RC` 4, `F412TreeF10RE` 7, `F412TreeF11RA` 47, `F412TreeF11RD` 9, and `F412TreeF11RE` 30. The seven generated branches `F10LA`, `F10LE`, `F10RB`, `F10RF`, `F11LE`, `F11RC`, and `F11RF` each have zero open leaves. This is a much clearer current state: seven branch dispositions accepted, five branch families still carrying 97 exact open keys.

The first attempt to compile the new 88-leaf Raw10 graft through `agent13-coverage.yml` failed because that workflow did not generate `Raw87Data`; a subsequent `shared-lean-source-closure.yml` attempt with profile `f412-source-closure` failed for the same missing dependency. I corrected the shared F412 preparation step to run `im-results/agent10-tnf-raw87/generate.py` alongside Raw66/70/80/86 generation and added the generator to provenance (commit `91829065662b49e24b7fc707ea45ee3968a1eea5`). The next source-graft run must use the shared workflow, profile `f412-source-closure`, root `F412F1SourceGraft.lean`, and theorem suffix `source_graft_audit`. Do not treat either failed attempt as a mathematical failure; both stopped at dependency indexing before Lean elaboration.


## 2026-11-29 16:09Z — complete 89-entry parent graft and source pin

The source graft now consumes the complete 89-entry generator registry, not just the 88 universal nonhalting entries. `growthTables` contains the 88 nonhalting leaves; `lateTable` is the remaining `F412F1Late.p` finite-bound certificate. The new `allKnownTables_sound` theorem combines the 88 arbitrary-(B) nonhalting proofs with `F412F1Late.bound` for (B \geq 24908). The exact residual is `raw10F1AllKnownRemainder`, and `raw10CoverWithF412F1AllKnown` is the strengthened conditional Raw10 parent cover. The composite `source_graft_audit` theorem now ties the 88-leaf source bridge to the exact 89-table residual and the (B \geq 24908) parent cover.

The source-graft CI failures have all been dependency-indexing failures, not Lean theorem failures. The full dependency closure is now explicit: Raw66/70/80, Raw68/72/82, Raw86/88/92/93/97/98/100/101/102/104, plus Raw87 and Raw91, because the Raw10 box consumer reaches `Canonical78Roster` → `Combined106Roster` → `NewFiveRoster` and `AllTwelveRoster`. The latest attempt (46281959413) successfully generated these modules but stopped at an ambiguous `CryptidsTapeAdapter` import. The shared workflow now pins the adapter version imported by `CryptidsHaltIff` (`im-results/agent4-coverage-smoke/CryptidsTapeAdapter.lean`) through an explicit override (commit `fdb9718b9ac8c544c1d13481f5b13be05dcfb66b`). New source-graft run **46282353204** is queued; this is the first attempt with the complete roster dependency set and explicit adapter selection.

Next: inspect 46282353204's compile/audit result. If it reaches a new missing module, add only that concrete dependency; if it reaches Lean elaboration, fix any actual proof/type issue. Do not infer mathematical failure from prior module-indexing errors.


## 2026-11-29 16:22Z — upstream Cryptids build and closure CLI correction

The pinned upstream build itself succeeded in run 46283221550: it checked out `google-deepmind/cryptids@3647718b5df22e1a61462dec0376bd204526285a`, built the Lake dependencies, and populated `F412_UPSTREAM_LEAN_PATH`. The run then stopped before compilation because I mistakenly passed unsupported `--provenance-text` to `lean_compile_closure.py`; its CLI supports `--provenance-input` only. I added `cryptids-upstream-pin.txt` and replaced the unsupported argument with that file input (workflow commit `a05a2652a1c1958a702badc5e3382b2c112eef56`). New run **46283608751** is queued with the correct wrapper, override, and supported provenance argument. This is still infrastructure setup, not a theorem failure.

The high-depth 0RC run **46282503832** compiled through `F412Tree` and several F1 modules (including all audited AutoResidual leaves), then its runner received an external shutdown signal while compiling `F412F1Late`; it did not reach the final audit or source commit. Treat this as an interrupted compute run, not a counterexample. Its high-k output was not committed, so the manifest remains 97 open leaves.
