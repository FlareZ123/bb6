# Raw40 ten-family frontier: current status

## Parent and frontier

The seven-hole Raw40 parent is `1RB---_1RC---_0RD---_1LD1LA_------_------`. Its canonical first cut has 189 five-hole residuals. Ten selected six-hole first-query families (A0LA, A0RC, A0RD, A1LA, A1RC, A1LB, A1LC, A0LB, A0RB and A1RB) contain 115 of those residuals, leaving 74. The exact structural count is source-accepted in run [46182712912](https://github.com/FlareZ123/bb6/actions/runs/46182712912); this count alone does not establish the soundness of the ten family Covers.

The eight-child E0 splice is now source-accepted. Run [46244836723](https://github.com/FlareZ123/bb6/actions/runs/46244836723), pinned to source head `df3c2e738a8ac9365ce3a80624549d96ed4b99e9), compiled `BB6.Agent42Raw40TenFamilyE0EightCount.prune_sound_and_count` and uploaded compiled-closure artifact `15304016495`. The theorem includes `Raw40E0Eight.prune_sound` and proves that the eight source-certified E0 child Covers, at common bound 9,475, reduce the 74-entry ten-family candidate list to exactly 66 entries. This is a conditional filter theorem: it does not itself prove that the ten-family candidate list covers every Raw40 completion.

`Raw40TenFamilyRefinement.sound` is intended to establish that missing ten-family disjunction at weighted bound 75,493,794. `Raw40TenFamilyE0Refinement.sound` then composes it with the accepted E0Eight filter and leaves 66 explicit five-hole Cover obligations. The full integration root has not yet been source-accepted.

## Source status and dependencies

- `Raw40TenFamilyCount.count`: structural 115/189 count, source-accepted in run 46182712912.
- `Raw40E0Four.prune_sound`: source-accepted in run 46191252714.
- A1=0LE/E0=0RB exact weighted child bound 7,152: source-accepted in run 46220018975.
- Seven-child E0 aggregate/count: source-accepted in run 46231272694; superseded by the eight-child result.
- Eight-child E0 aggregate/count: source-accepted in run 46244836723. The eighth child is A1=0LE/E0=0RF; the earlier 0RF runner-shutdown attempts are superseded for this integrated source closure.
- A1LC is the current blocker for the full ten-family root. `Raw40SevenFamilyRefinement` imports `Raw40A1LC` and uses its 13-child Cover. Parent source-closure run 46230700026, pinned to `944fee075a0c59e1a0746965b7fd2f62fffc3239`, completed with failure at 07:14:40Z after 86 minutes and produced no artifact. The previous status claiming it was still compiling was stale. The failed-job diagnostic has not yet been retrieved, so this is not classified as a Lean proof failure or as a runner interruption.
- The local Lean 4.36.0-rc2 bootstrap was attempted once with the supplied split archives; the container returned `ClientError` before command execution. No local compiler result exists. Do not repeat the identical bootstrap; use the existing source-closure CI after diagnosing the A1LC run.

## Next research actions

1. Retrieve only the failed-job tail for run 46230700026 after the Actions API rate limit clears. Repair the first concrete source error, or establish that the failure was infrastructure-related; do not rerun unchanged source.
2. Once the A1LC dependency is source-accepted, run `Raw40TenFamilyE0Refinement.lean` through the existing `shared-lean-source-closure.yml` workflow with profile `raw40-ten-family`, theorem suffix `.sound`, and minimum theorem count 1. Preserve the compiled closure if the run succeeds. If A1LC cannot fit the existing closure, investigate a smaller child/artifact strategy or a conservative nine-family refinement before another broad run.
3. Discharge the 66 remaining five-hole Cover obligations. Until those are closed, Raw40 has no complete parent Cover and is not removed from the global frontier.

The current global interface is Canonical37. This Raw40 sub-parent work has not produced a global decrement; BB(6) remains unsolved.
