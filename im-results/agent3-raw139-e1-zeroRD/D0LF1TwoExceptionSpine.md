# Raw139 E1=0RD/D0=1LF: nine-spine, 206-region source strategy

## Current status (2026-11-29)

The full **206-region ordinary bank is source accepted** in 16 independently compiled Lean 4.36.0-rc2 shards: [CI run 46191524626](https://github.com/FlareZ123/bb6/actions/runs/46191524626). This discharges every ordinary obligation in the nine-node partition; the previous "206 ordinary subtree proofs remain" statement below is superseded. Leaf 2265 is source accepted. The only exceptional proof gate is F067/leaf 3506. Runs [46210803490](https://github.com/FlareZ123/bb6/actions/runs/46210803490) and [46212811692](https://github.com/FlareZ123/bb6/actions/runs/46212811692) ended with runner shutdown during monolithic startup compilation. Run [46230397959](https://github.com/FlareZ123/bb6/actions/runs/46230397959) exposed an ambiguous `BlockFAR` module before Lean compilation; the workflow now selects Agent13's bridge-compatible implementation. Run [46230587734](https://github.com/FlareZ123/bb6/actions/runs/46230587734) compiled the numeric lemmas, phase-one support, all startup chunks and joins, then was interrupted by runner shutdown while compiling the wrapper's redundant intermediate axiom print. That print, and the analogous terminal-chain print, have been removed; the root retains the required single transitive audit of `f067_weighted_cover`. The 186-step terminal proof chain is partitioned into 13 sequential modules. Run [46231795241](https://github.com/FlareZ123/bb6/actions/runs/46231795241) compiled the startup wrapper but was interrupted during shared-dependency compilation; the next source attempt reuses the source-accepted 330-module ordinary-shard-0 closure with source-hash validation. F067 remains unaccepted pending a complete original-source compile and axiom audit.

The exact integration path is now implemented in .github/workflows/agent3-d0lf1-conditional-spine-source.yml mode aggregate:
- download all 16 ordinary-shard artifacts and the source-accepted F067 compiled closure;
- regenerate the exact per-shard generated Lean modules from the frozen replay plan;
- merge compiled manifests only when duplicate source/import/olean/module-identity hashes agree;
- construct the exact 206-entry CheckedAudits proof from the shard conjunctions;
- identify the F067 exception table with the parent table using tableOK_sound;
- compile and axiom-audit BB6.Agent3D0LF1Aggregate.parent_champion_cover.

The reusable merger is tools/merge_lean_closure_manifests.py; the parent theorem generator is emit-d0lf1-aggregate.py. The aggregation job is not yet source accepted: do not treat the branch Cover as complete until that job succeeds and the theorem's transitive axiom audit is clean.

**Scope:** a successful aggregate proves only the D0=1LF child branch for this Raw139 route. It does not close the full Raw139 parent, its other E1/D0 branches, the 38 global Canonical Cover hypotheses, or BB(6).

## Structural partition and original-source proof design (2026-11-28)

The exact Raw139 parent has 31,277 finite first-query splits and 4,875
cutoff-100 open children, of which only two are exceptional. Replay of the
original finite-tree simulator at cutoff 100, FAR depth 2, and the saved
parent table [7,24,11,24,14,24,22,16,24,13,24,24] partitions the
full source tree into **9 split nodes on the exceptional spines** and
**206 pairwise disjoint ordinary subtree regions**:

| Exceptional leaf | 24-branch path through the finite source tree | Status |
|---|---|---|
| 2265 | [12,6,5,3,20] | Exact 228-digit E0 first query source certified |
| 3506 | [13,18,8,3,0] | F067 tower project; full-root source audit pending |

The paths branch at the root. Each has five decision nodes, so their union
contains exactly 5+5−1=9 query nodes; each such node has 24 children,
of which either one or two continues to an exception. Thus the ordinary
frontier has **206** disjoint roots 9·23−1 = 206.
Every one of the other 4,873 open leaves occurs beneath exactly one of
these ordinary roots.

The finite data counts are **542,177** cyclic leaves, **146,564**
last-missing-instruction leaves, **25,756** FAR leaves, and **31,277**
split nodes. The **4,873** ordinary open recipes are 4,482 block/automaton,
378 final-query, eight one-split graft, and five cycle recipes. The same
206+9 partition covers all of these without replaying the ordinary
subtrees in each downstream hybrid proof.

## Reproducible computation versus Lean proof

1. plan-two-exception-spine.py recompiles and replays
   im-results/agent48-raw139-e0-0re/replay.cpp, checks the complete
   ordered 4,875 child table list and all aggregate counts against the
   frozen census-d0lf1.json, follows the two exact five-deep paths,
   verifies every exceptional leaf, and derives the 206 ordinary regions
   from all other sibling branches. This exact replay passed
   [CI 46151218241](https://github.com/FlareZ123/bb6/actions/runs/46151218241)
   and published JSON [artifact 15265488529](https://github.com/FlareZ123/bb6/actions/runs/46151218241/artifacts/15265488529).
   This is a reproducible finite **computation**; by itself it is not
   the mathematical proof of the parent Cover.
2. emit-two-bound-spine.py deterministically emits an original-source
   Lean theorem with the literal parent table, nine explicit
   TwoBoundAudit splits, 206 **explicit audited** ordinary finite
   subtree hypotheses, the fully source-accepted child2265 Cover
   leaf2265_cover_at_large, and a single independent F067 child3506
   WeightedBound largeBound hypothesis. Each split query and table
   identity is demanded by the original physical-run kernel checker.
   The generated parent_cover_conditional yields
   Cover (WeightedBound (2^32768)) for the parent, under only those
   declared premises, and lift_hybrid_cover transports it to the
   already-attained champion bound without computing the enormous exponent.
3. .github/workflows/agent3-d0lf1-conditional-spine-source.yml
   regenerates the entire source and compiles its full original-source
   closure with pinned Lean 4.36.0-rc2. The conditional statement remains
   a dependency gate, not a complete branch Cover, until the F067 and
   aggregate jobs succeed.

## Remaining mathematical obligations

The 206 ordinary subtree proofs are now source accepted; no additional
ordinary-region discovery or re-verification is needed. The remaining
obligations are (i) source acceptance of the complete F067/3506 weighted
Cover and (ii) the exact aggregate compilation that consumes all 16
ordinary artifacts, the F067 closure, and the 2265 Cover. Once both pass,
parent_champion_cover establishes one complete Raw139 D0=1LF branch
Cover at the attained champion score. This still does not by itself close
the full Raw139 parent, other E1/D0 branches, the 38 global Canonical Cover
hypotheses, or BB(6).

The numerical source tree, 206-region partition, and conditional theorem
are located in im-results; the branch is not yet listed as a completed
academic result.


## 2026-11-29 crosswalk caution

The label `D0=1LF` is not an exact parent identity. Agent14's source-accepted `Raw139D0OneLFCover` artifact (run 45728113457) has parent table `[7,24,11,24,14,24,22,16,12,11,24,24]`. This dossier's E1=0RD parent is `[7,24,11,24,14,24,22,16,24,13,24,24]`; the tables differ at E0 and E1 and are not interchangeable.

Agent6's 43-sibling integration run 45793950237 is failed, so `remainingRaw139AfterFortyThree` is not a source-accepted 80-entry interface at present. Exact membership/uniqueness of this parent in that residual list remains an exploratory crosswalk only; no Canonical64 residual-count reduction is claimed.


## 2026-11-29 F067 opaque startup-composition checkpoint

Run [46233223683](https://github.com/FlareZ123/bb6/actions/runs/46233223683) compiled the numeric/source bridge, all 59 startup transition theorems, their 12 joins, and the Phase3 form, then spent the remaining runner window elaborating `F067RayStartupChunks` before exit 143 / runner shutdown. The log contains no Lean diagnostic at that point; this is not a rejected transition or a failed mathematical bound.

The startup splitter now declares each five-transition join as an explicitly typed opaque theorem whose step-count type preserves the **same balanced Nat-addition expression** as its `ReachesIn.trans` proof term. The final phase wrapper uses `countedCast` with `omega` to prove that the composed count equals the literal source count **7,063,998,873,248,588**, avoiding definitional reduction across billions/trillions of successors. It still parses and checks all 59 exact transition lengths, adjacent endpoints, and the phase total. The initial opaque/numeric-literal variant is in [commit 464cbd7](https://github.com/FlareZ123/bb6/commit/464cbd703f60fa54a71e12d699eee9e6e3658ffc); the corrected symbolic-sum implementation is [commit ed0293e](https://github.com/FlareZ123/bb6/commit/ed0293ed94eece6efca769dc2ee036505ac8de8a).

A local Lean 4.36.0-rc2 harness using the actual `F067RayAtoms`/`F067RayCompat` machine and `ReachesIn` relation, all 59 actual step counts, and axiom stubs **only for the chunk leaves** compiled the 12 group theorem modules and final counted wrapper in about 14 seconds. This validates the real relation's type composition and arithmetic cast, not the underlying startup transitions. Those transition proofs had already compiled in CI 462332.

The first push-triggered run [46239503061](https://github.com/FlareZ123/bb6/actions/runs/46239503061) was cancelled after the local exact-relation test exposed the expensive numeric-literal normalization. The temporary push trigger was removed; the corrected original-source workflow was manually dispatched as [run 46240459431](https://github.com/FlareZ123/bb6/actions/runs/46240459431). Its `source-f067` job [141275881737](https://github.com/FlareZ123/bb6/actions/runs/46240459431/job/141275881737) failed during `Compile complete F067 weighted-cover source closure` at 08:19:04 UTC; the root axiom audit and artifact uploads were skipped. The failure cause is unknown until the failed-job log is retrieved. The Actions log endpoint has been rate-limited/returned 403; retry after the API reset. Do not mark F067 accepted.
The terminal trace contains 186 `terminalForm` theorems, split into 13 sequential modules of at most 15. Each `form_step` uses two `decide +kernel` certificates for `peelA3Loop 35` and `runSubSim 400`. The conspicuous 56,536/56,620 values are accumulated tick counts returned by the bounded sub-simulation, not 56k fuel iterations. Run 462404 failed in the complete source-closure compilation step; the failing module/diagnostic is not yet known. The terminal trace has 186 forms, each with two `decide +kernel` certificates for `peelA3Loop 35` and `runSubSim 400`; the conspicuous 56,536/56,620 values are accumulated tick counts returned by the bounded sub-simulation, not 56k fuel iterations. Once logs are available, identify the actual failing module before changing the bounded certificates or terminal chunking.
