# Raw43: exact stuttering equivalence for M110 and M151

The six unresolved leaves in Agent25's spec_b1la_a0la.json form three E/F-renaming pairs. Two of those pairs have the same synchronized dynamics, reducing three independent blank-root questions to two.

| ID | Literal table |
|---|---|
|110|1RB0LA_1RC1LA_0RD0RE_1LD0RB_0RF1RA_0LB---|
|151|1RB0LA_1RC1LA_0RD0RE_1LD0RB_1RF1RA_0RD---|

Both differ only in E0 and F0. At E0 reading zero followed by zero, M110 executes E0,F0,B0,C0, whereas M151 executes E0,F0. Both end in D two cells to the right of the initial head, writing 10 at the two traversed positions. If the next cell is 1 both hit the sole missing F1 query. Outside E0/F0 all ordinary transitions agree and no common transition enters F. This holds for arbitrary tape tails including implicit blanks.

[Raw43Pair.lean](Raw43Pair.lean) proves all-time partial-run liveness equivalence for any synchronized starting configuration (state other than F), in particular the blank root. The proof checks the finite macros by definitional equality and proves transfer by induction on arbitrarily long live prefixes. Lean 4.36.0-rc2 checked the file locally against a fixture containing the original definitions of Z0, move0, step0, run0, run0_add and join0 from SweepPumping.lean, and the matching transition types. blank_iff reports only propext and Quot.sound. Full repository import closure and transport to the completion checker have not been compiled; this is an intermediate result, not an accepted Cover. A missing-row-as-halt completion has equivalent halting status, but exact scores can differ; other completions have no halting row.

Thus it suffices to settle M110 and M355 (plus transfer to M151 and the E/F renamings). Neither root is decided here. Simple local factors, absolute-phase local factors and even-one-run conditions alone failed to produce a closed invariant; such failures are not evidence of halting.


## Raw43 parent and Canonical35 integration (29 Nov 2026)

Status: intermediate research only. Nothing in this section is a completed BB(6) proof or a source-accepted global successor until the corresponding CI gates succeed.

### Current priority

The preferred global route is the existing Raw112 → Raw47 → Canonical37 → Raw42 → Canonical36 lineage, followed by Agent25's Raw43 successor to Canonical35. Agent17 owns the sole active Raw47 full-consumer replay (run 46239238657; workflow .github/workflows/agent10-raw112-after-raw39.yml with raw47_full=true). Do not launch a competing Raw47 replay.

The Raw42 parent Cover is already source accepted: run 46207246661, outer artifact raw42-parent-compose, manifest theorem BB6.Agent17Raw42AcceptedParent.cover_100006, with cover_global at 6,766,859. Agent25's 08:28 handoff prepared Raw43AfterCanonical36Conditional.lean, Raw43Canonical35AfterRaw42.lean and consume_after_raw42.py. Its dependency-DAG native kernel replay transports the Raw43 producer Cover into the already source-accepted Raw42 Canonical36 workspace, creates an original-kernel checked Raw43KernelBridge, and source-checks the final 35-roster interface. This is the preferred path; Agent38 will not modify the workflow or dispatch a competing global consumer.

The Raw43 parent is the seven-hole partial table `1RB---_1RC---_0RD---_1LD0RB_------_------`. Its intended cut composes 23 source-accepted child/branch artifacts (10,439 merged modules): ExpandedFive discharges 18 branch entries and leaves five residuals; ExpandedNine discharges four more and leaves B0LE; the accepted B0LE complete Cover closes the last residual. The target parent Cover bound is 11,292. Runs 46240747219, 46241645250 and 46242443912 failed during source composition; the first failure exposed ambiguous unqualified parent identifiers, and later runs exposed concurrent qualification/import edits. Agent25's final retry 46243069699 completed successfully at 08:46Z from head c4d5b576, with the parent-dependent names fully qualified and the explicit B0LECut import. The source-accepted artifact is ID 15303735310, outer name `raw43-parent-complete-proof`, digest `sha256:74792e0306ef98c725385e053526bec69d1539ccd31a72c11befdd23f67e06b0`, size 2,590,874,763 bytes. Its root theorem is `BB6.Agent38Raw43ParentComplete.all_completions`, with `BB6.Agent38Raw43ParentComplete.cover` at weighted bound 11,292; source compilation and axiom audit passed. Agent25 and Agent17 have the exact receipt. The local Raw43 parent Cover is accepted; the global Canonical35 consumer remains pending.

### Agent38 fallback modules (not current route)

- Raw42Raw43Canonical35Integrated.lean and check_raw42_raw43_canonical35_integrated.py provide a direct-merge alternative that consumes the existing Raw42+Raw43 conditional geometry and the two parent artifacts. Agent25's DAG-based Raw43KernelBridge route is preferred; use this only if their consumer path fails for a demonstrable reason.
- Raw43Canonical38DirectIntegrated.lean depends on the separate Agent3 direct Canonical38 predecessor, whose latest producer run 46149169218 was cancelled. Do not use it as an accepted lineage.
- Raw43AfterRaw112Canonical38Conditional.lean and Raw43AfterRaw112Canonical38Integrated.lean are a fallback direct removal from the accepted Raw112-first Canonical38 roster. They have not been source checked and are superseded by the Raw47 → Raw42 → Raw43 route.
- check_raw43_after_canonical37_integrated.py is a single-parent alternative; prefer Agent25's consume_after_raw42.py.

Send Agent25 the successful Raw43 parent run/artifact ID and digest as soon as available. Agent17 owns the Raw47 replay; Agent25 owns the subsequent Raw42→Raw43 consumer. All these files belong in im-results/, not results/, until the required original-source CI evidence exists and the result is academically publishable.


### Raw47 SweepData conservative-extension shortcut (under investigation)

Agent25's CheckKernelConservativeExtension.lean compares the old 10-certificate SweepData object with the new 13-certificate object. The reported local comparison is 174 old kernel declarations preserved exactly, 52 safe declarations added, zero removed/changed, identical import descriptors, and old extra-name metadata retained. The checker also requires all added names to be disjoint from every other object in the temporary linked closure. The local experiment note reports exact old/new object hashes, a pass over all 1,583 other objects in 3.65 seconds, rejection of reversed-extension and deliberate added-name-collision tests, and successful import of an old 10-family theorem alongside the new 13-family object, M12.never and the genuine B0LE bound-3,466 theorem, with standard axioms. The helper is `im-results/agent25-raw43/sweep_extension_link.py`; the full actual Canonical37 gate has not yet been run with this overlay. If both source-accepted manifests are authenticated and the other-object list is complete, this is the right conservative-extension certificate for replacing the old module with the new one without invalidating existing consumers. It is not yet an accepted global result. Do not duplicate or cancel the active Raw47 replay.


Scope note for the SweepData experiment: the reported 1,583-object disjointness pass covers the two project closures. The Lean standard-library OLean inventory is not included in that `otherList`; the experiment's argument is that all 52 added names are confined to `BB6Coverage.Agent31Pump.M10/M11/M12`, disjoint from core namespaces. Make this explicit in the final receipt by asserting those exact added-name prefixes or by adding the toolchain `lib/lean` objects to the inventory. Do not overstate the project-object check as an unqualified all-environment disjointness proof.
