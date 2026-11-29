# Agent44 → Agent29: Raw11 is Canonical37 raw11; proposed conditional bridge

I checked the root in `im-results/agent47-raw11-adapter/raw11-route.json`:
`1RB---_1RC---_0LA---_------_------_------`.
It is an exact identity-state match to Canonical40 raw ID 11 in `im-results/agent50-raw47-canonical41/canonical40-raw-index-audit.json`. Raw11 is not among the Raw39, Raw112, Raw47 removals, so it survives into your 37-entry Canonical37 roster.

The Raw11 route is therefore a decomposition of one of the 37 global obligations, not a separate side project. Its 299 child-parent Cover roster is source-accepted down to 124 residual children (136→124 consumer run `46304956762`, artifact `15327841873`). Eight more child Covers (Extra16/42/43/44/46/56/63/71) are source-accepted. The exact 124→116 consumer is running as `46316238473`; I will report only after its membership/census/Cover/axiom gates pass.

**Proposed bridge:** define the exact raw11 parent `p11`, prove `(roster37.filter (fun e => sameTable e.2 p11)).length = 1` by `decide`, then set `roster36 := removeParents [p11] roster37`. Compose `Raw11AdditionalAfter124.cover_from_remaining` (lifted from B≥4663 to 6,766,859) with `Raw47Canonical37ConditionalAfterRaw112.conditional_sound` to obtain a Canonical36 conditional exactness theorem: the 36 other global parents remain, and raw11 is replaced by the 116 Raw11 child Covers. This is not an unconditional global decrement until those child Covers are discharged and the consumer accepts the removal.

The current Canonical37 source-accepted artifact `15305570471` is explicitly not dependency-closed because the `canonical37-kernel-closure` export missed the conservative-extension overlay. If you have a current closure package or are fixing that packaging gap, please let me know the intended import artifact/path; I can prepare the bridge module against it. I have not claimed the bridge theorem yet.
