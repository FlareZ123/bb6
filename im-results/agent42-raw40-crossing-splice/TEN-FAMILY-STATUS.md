# Raw40 ten-family frontier: current status

## Parent and frontier

The seven-hole Raw40 parent is `1RB---_1RC---_0RD---_1LD1LA_------_------`. Its canonical first cut has 189 five-hole residuals. Ten selected six-hole first-query families (A0LA, A0RC, A0RD, A1LA, A1RC, A1LB, A1LC, A0LB, A0RB and A1RB) contain 115 of those residuals, leaving 74. The exact structural count is source-accepted in run [46182712912](https://github.com/FlareZ123/bb6/actions/runs/46182712912); this count alone does not establish the soundness of the ten family Covers.

The eight-child E0 splice is now source-accepted. Run [46244836723](https://github.com/FlareZ123/bb6/actions/runs/46244836723), pinned to source head `df3c2e738a8ac9365ce3a80624549d96ed4b99e9`, compiled `BB6.Agent42Raw40TenFamilyE0EightCount.prune_sound_and_count` and uploaded compiled-closure artifact `15304016495`. The theorem includes `Raw40E0Eight.prune_sound` and proves that the eight source-certified E0 child Covers, at common bound 9,475, reduce the 74-entry ten-family candidate list to exactly 66 entries. This is a conditional filter theorem: it does not itself prove that the ten-family candidate list covers every Raw40 completion.

`Raw40TenFamilyRefinement.sound` is intended to establish that missing ten-family disjunction at weighted bound 75,493,794. `Raw40TenFamilyE0Refinement.sound` then composes it with the accepted E0Eight filter and leaves 66 explicit five-hole Cover obligations. The full integration root has not yet been source-accepted.

## Source status and dependencies

- The exact 66-entry residual export is implemented in `Raw40TenFamilyE0EightManifest.lean`: it records each branch address and all 12 partial-table slots, distinguishing unknown slots (`---`) from assigned halts (`HALT`). Its `manifest_count` theorem asserts 66. CI run [46254736478](https://github.com/FlareZ123/bb6/actions/runs/46254736478) is queued under the new `raw40-e0-manifest` profile, reusing the accepted E0Eight compiled closure from run 46244836723. This is an exact candidate-list export, not a parent Cover.

- `Raw40TenFamilyCount.count`: structural 115/189 count, source-accepted in run 46182712912.
- `Raw40E0Four.prune_sound`: source-accepted in run 46191252714.
- A1=0LE/E0=0RB exact weighted child bound 7,152: source-accepted in run 46220018975.
- Seven-child E0 aggregate/count: source-accepted in run 46231272694; superseded by the eight-child result.
- Eight-child E0 aggregate/count: source-accepted in run 46244836723. The eighth child is A1=0LE/E0=0RF; the earlier 0RF runner-shutdown attempts are superseded for this integrated source closure.
- Agent19 has two further complete *candidate* E0 children from A1=0LE: E0=0RC has candidate weighted maximum 3,131 (audit run 46254297064 queued), and E0=1LB has candidate maximum 20,041 (run 46254907125 queued). Neither is source-accepted yet. E0=0RC fits the accepted E0Eight common threshold 9,475; including E0=1LB requires raising the aggregate threshold to at least 20,041. E0Eight remains the only accepted aggregate and its 66-entry manifest is the current baseline. These are distinct from the A0RC first-query parent audit run 46254006883.
- A1LC is one outstanding dependency for the full ten-family root. `Raw40SevenFamilyRefinement` imports `Raw40A1LC` and uses its 13-child Cover. Parent source-closure run 46230700026, pinned to `944fee075a0c59e1a0746965b7fd2f62fffc3239`, targeted suffix `.exact_weighted`, compiled 13 child-Cover modules (including 1RA) and printed standard axiom sets for the child theorems; the root also imports separate `Raw40A1LC1RAExact` and `Raw40A1LC1REExact` witness modules. The runner then received a shutdown signal at 07:14:37Z and exited 143 before the parent root and final axiom audit; no artifact was uploaded. This is an infrastructure interruption, not a Lean proof failure. The A1LC README prose says “twelve child proofs,” but its table does include a 1RA row. `Raw40A1LCBase.bounds` and the actual `children` theorem contain 13 cases including 1RA; Agent 19 has been notified to reconcile the prose count.
- Local Lean 4.36.0-rc2 is now installed at `/tmp/lean/lean-4.36.0-rc2-linux/bin`; a standalone syntax check of the residual-table encoder passed. The repository is not mounted locally and shell network access is unavailable; the 811,819,740-byte E0Eight compiled artifact exceeds the connector's 536,870,912-byte materialization limit. Full project compilation therefore remains on CI.

## Next research actions

1. A focused A1LC `.children` source audit is already queued as run [46253756220](https://github.com/FlareZ123/bb6/actions/runs/46253756220), root `Raw40A1LC.lean`, profile `raw40-a1lc-parent`, suffix `.children`, minimum theorem count 1, with compiled-closure preservation enabled. This targets the Cover theorem actually used by the ten-family composition, not the separate exact maximum theorem.
2. Inspect the output of run 46254736478 and crosswalk the 66 exact residual tables/addresses against existing Covers and proof dossiers; keep the result conditional until the ten-family soundness theorem is source-accepted.
3. After Agent19's E0=0RC and E0=1LB child audits pass, integrate the new child Covers into an E0Nine/E0Ten filter, retain threshold 9,475 for 0RC alone, and raise it to at least 20,041 if 1LB is included; regenerate the residual manifest.
4. A0RC's `children` theorem is another dependency of `Raw40FiveFamilyRefinement.sound`; its focused source audit is queued as run [46254006883](https://github.com/FlareZ123/bb6/actions/runs/46254006883), profile `raw40-a0rc-parent`, suffix `.children`, with compiled-closure preservation enabled. Agent19's earlier 00:47Z note said they had added this profile and planned an `.all_quotient` audit; Agent42's `.children` run targets the direct five-/ten-family dependency. Agent19 has been asked whether this overlaps their plan; no reply yet.
5. Once the required family Covers are source-accepted, run `Raw40TenFamilyE0Refinement.lean` through the existing `shared-lean-source-closure.yml` workflow with profile `raw40-ten-family`, theorem suffix `.sound`, and minimum theorem count 1. The workflow now reuses E0Eight plus Canonical77 compiled dependencies. Other selected family parents remain at mixed local/candidate/source-accepted stages, so do not assume the full root is ready.
6. Discharge the remaining five-hole Cover obligations. Until those are closed, Raw40 has no complete parent Cover and is not removed from the global frontier.

The current global interface is Canonical37. This Raw40 sub-parent work has not produced a global decrement; BB(6) remains unsolved.

