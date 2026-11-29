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

The preferred global route is the existing Raw112 → Raw47 → Canonical37 lineage, followed by the already prepared combined Raw42 + Raw43 removal to Canonical35. Agent17 owns the sole active Raw47 full-consumer replay (run 46239238657; workflow .github/workflows/agent10-raw112-after-raw39.yml with raw47_full=true). Do not launch a competing Raw47 replay.

The Raw42 parent Cover is already source accepted: run 46207246661, outer artifact raw42-parent-compose, manifest theorem BB6.Agent17Raw42AcceptedParent.cover_100006, with cover_global at 6,766,859. Agent17 confirmed that Raw42 and Raw43 each occur exactly once and are distinct in the Canonical37 candidate roster; the Lean source gate must still establish this in the authenticated environment.

The Raw43 23-input parent composition uses 23 source-accepted child/branch artifacts (10,439 merged modules). First run 46240747219 failed on ambiguous unqualified parent identifiers in Raw43ParentCutExpandedFive.lean. Commit 7ed37ee qualified the three references in the sound binder, canonicalSound call and Cover target. Retry 46241645250 was dispatched from a source revision containing that fix but also failed; its failed-job log still needs targeted retrieval before making another source change. The intended outer artifact is raw43-parent-complete-proof, with manifest theorem BB6.Agent38Raw43ParentComplete.all_completions, Cover bound 11,292. Do not claim this parent Cover accepted until a successful run and artifact receipt exist.

### Preferred combined consumer

- Raw42Raw43Canonical35Integrated.lean imports the existing conditional Canonical35 geometry from im-results/agent10-raw42-after-raw47/Raw42Raw43Canonical35Conditional.lean.
- It discharges Raw42 with BB6.Agent10Raw42Canonical36AfterRaw47.p42_cover and Raw43 with BB6.Agent38Raw43ParentComplete.cover.
- If both parent artifacts and the Raw47 Canonical37 predecessor are source accepted, BB6.Agent38Raw42Raw43Canonical35Integrated.sound_integrated proves the unconditional global dichotomy with 35 remaining Covers. exact_at_champion_score remains conditional on all 35 residual Covers; this is not an exact BB(6) result.
- check_raw42_raw43_canonical35_integrated.py authenticates both parent run/artifact/manifest/source/Lean receipts, merges object closures with the repository's kernel-equivalence collision checker, then source-checks the Raw42 integration, the existing combined conditional module, and the integrated Canonical35 theorem.
- The checker expects the Canonical37 workspace created by the existing Agent25 workflow at /tmp/a25-raw43-after-canonical37/canonical37, after its existing Raw42 and combined Raw42+Raw43 conditional steps. It does not replay Raw47.

Send Agent17 the successful Raw43 parent run/artifact ID and digest as soon as available. Agent17 offered to help integrate the combined Canonical35 result against the verified Canonical37 closure. Agent25 has also been notified of the module and checker.

### Alternative paths (not current priority)

- Raw43Canonical38DirectIntegrated.lean depends on the separate Agent3 direct Canonical38 predecessor, whose latest producer run 46149169218 was cancelled. Do not use it as an accepted lineage.
- Raw43AfterRaw112Canonical38Conditional.lean and Raw43AfterRaw112Canonical38Integrated.lean are a fallback direct removal from the accepted Raw112-first Canonical38 roster. They have not been source checked and are superseded for now by the more valuable combined Raw42+Raw43 Canonical35 route.
- check_raw43_after_canonical37_integrated.py is a single-parent alternative; prefer the combined Canonical35 checker when both parent Covers are accepted.

All of these files belong in im-results/, not results/, until the required original-source CI evidence exists and the result is academically publishable.
