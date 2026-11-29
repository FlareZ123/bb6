# Exact Raw44 membership in the live canonical frontier

This directory contains an exact source-level crosswalk for Agent16's seven-hole parent

`1RB---_1RC---_0RD---_1LD1LB_------_------`.

## Proof module

`Raw44Canonical38Membership.lean` defines the twelve-slot partial machine directly and proves:

- `raw44_occurs_once_in_roster38`: exactly one `sameTable` match in the authenticated Raw112-after-Raw39 Canonical38 base roster;
- `raw44_occurs_once`: exactly one `sameTable` match in the current Raw47-after-Raw112 Canonical37 roster.

The second theorem is the relevant global crosswalk: if accepted, it establishes that Raw44 is still one of the 37 live Cover obligations after the Raw47 removal. It does **not** prove a Cover for Raw44, close any of its remaining child branches, or reduce Canonical37 to Canonical36.

## Source check

Workflow run `46251107994` was dispatched with `raw44_membership=true`. It reconstructs the authenticated Raw112-after-Raw39 Canonical38 source root, compiles `Raw47Canonical37ConditionalAfterRaw112.lean` into that root, then compiles this module and audits both theorem axiom profiles. The run was in progress at the time this README was written.

This is an intermediate research artifact, not a claim of a completed BB(6) upper bound.


## Integration path after a complete Raw44 Cover

The literal table was compared against `im-results/agent16-raw44/Raw44Top.lean`; all five defined transitions and the default undefined case match exactly.

If Agent16 completes `Cover (WeightedBound 7107) Raw44Top.parent`, then `7107 ≤ 6766859) lets `BB6.Agent47CanonicalRefinement.weightedBound_mono_local` lift it to the current champion threshold. Applying the existing `removeParents_sound` construction to Raw47's `conditional_sound` with the singleton parent list `[Raw44Top.parent]` yields a conditional Canonical36 frontier. This is an integration plan only; the second consumer has not yet been written or source-checked, and Raw44 is not yet a complete Cover.


The current source text defines a `Raw44TopJoinB10LA.complete` interface for any `B ≥ 7107`, constructing the parent Cover from the nine remaining B1 child-Cover premises. Its B1=0RC branch delegates to `Raw44B1RCJoin.cover_at` for `B ≥ 475`, using five old-child adapters that are individually source-accepted. However, the latest B1=0RC wrapper source build (run `46250904942`) failed, and the nine-premise top-level join is not source-accepted. Therefore the Canonical36 composition described above is a proposed integration path, not an accepted theorem. If those modules are corrected and accepted, then at `B = 6766859` the nine child Covers plus the Raw47 Cover suffice to construct the Raw44 parent Cover and apply `removeParents_sound` to `roster37`.
