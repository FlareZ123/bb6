# Final research checkpoint — 2026-11-29 23:11 UTC

**Accepted union:** [46321050127](https://github.com/FlareZ123/bb6/actions/runs/46321050127) succeeded. `BB6.Agent25Raw55OLFUnion.refined` is now the source-accepted combined local Raw55 result: 271 post-sweep residuals → **261**, at weighted bound 7014, discharging ten disjoint E1=0LF F0 children. This is a genuine conditional frontier reduction, with kernel-checked removal and remaining counts. It subsumes the three independent accepted gates in the previous entry. Source commit 76631946bbac830a0e552ac14c3fa386f58b7c53. The 97,656,250 literal completions count is ten times 25^5; it is not a claim about distinct normalized machines.

**Eleventh child:** 0LC's six further original-source nonhalting theorems passed [46321257137](https://github.com/FlareZ123/bb6/actions/runs/46321257137), commit 710f9741d2c078a53671c00a9ee3de44f88527f0. The last two hard leaves M8 and M110 are also proved in local Lean 4.36.0-rc2 using the exact copied simulator, then committed in 953e999c1255ba5c28a259cdffc011910a9c2104. M8 is a base-four stack counter with distinct entrance/exit, M110 has a three-phase recurrence: frame(n,L) → frame(n+3,11L) in exactly 16n+88 steps. All eight hard leaves plus 224 FAR and 25 n-gram certificates are registered in olf_subparents.json (3305737cb1dfc7715103bf65ac0c5c753cee9f5b); canonical consumer Raw55OLFExtraC.lean (5586a67df454b1221e5c0b2b2231f7938790c364) is dispatched [46321945666](https://github.com/FlareZ123/bb6/actions/runs/46321945666). The entire 0LC child is pending this source gate. If accepted, combine its predicate with the accepted ten-child union and check 260 remaining, then consume into the larger Raw55 integration. No exact BB(6) value established. In total this invocation constructed 25 new arbitrary-length hard-leaf recurrences, 23 accepted as original-source nonhalting theorems by the gates noted above, and the last two awaiting full source acceptance.

Next high-value actions: consume the union with the other accepted E1 sibling/subparent groups using verified exact predicates; solve smallest remaining 0LF groups 1RE (10), 0LB (15), 1LC (16). The larger 178/199 aggregate from earlier invocations was not accepted; no arithmetic subtraction from it is justified. All details in the previous checkpoint, with its older statuses superseded by this entry.


---

# 2026-11-29 — Raw55 E1=0LF source-accepted progress (23:04 UTC)

Raw55 remains conditional. Ten disjoint exact five-hole F0 children of E1=0LF are now source-accepted at weighted bound 7014. Each corresponds to one post-sweep canonical residual and represents 25^5 literal completions.

| Source consumer | F0 children | CI gate | Status |
|---|---|---|---|
| Raw55OLFSubparents.lean | 0RA, 0RB, 0RC, 0RE, 0RF, 1RC, 0LD | [46317356643](https://github.com/FlareZ123/bb6/actions/runs/46317356643) | Success |
| Raw55OLFExtraA.lean | 1RF, 1RB | [46318722424](https://github.com/FlareZ123/bb6/actions/runs/46318722424) | Success |
| Raw55OLFExtraB.lean | 0LF | [46320083275](https://github.com/FlareZ123/bb6/actions/runs/46320083275) | Success |

Seventeen new exact hard-leaf recurrence proofs were necessary to close the last four children: 0LD (2), 1RF (4), 1RB (5), 0LF (6). They use arbitrary-list carry induction, sweep concatenation and affine growth, not finite traces. Replay specs are in olf_subparents.json; sources are Raw55OLF{0LD,1RF,1RB,0LF}Counter.lean. The accepted ten children represent 97,656,250 literal completions, not an unweighted count of distinct TNF machines. Raw55OLFUnion.lean (76631946bbac830a0e552ac14c3fa386f58b7c53) combines the ten exact predicates, with a proposed 271→261 residual reduction. Its separate artifact-reuse source gate has been dispatched; do not count the combined theorem until it passes.

The next F0=0LC child has 257 residual leaves after first-hole tree generation, of which 224 FAR, 25 ngram, 8 hard. Six hard leaves (158,159,221,191,192,194) have locally Lean-checked exact recurrences in Raw55OLF0LCCounter.lean, commit 710f9741d2c078a53671c00a9ee3de44f88527f0; the original-source never gate is dispatched. The two reusable schemes separate carry-record stack and unary carry accumulation, with arbitrary digit alphabet and (for the stack case) independent terminal alphabet. The remaining two exact machines are leaf 8 `1RB---1RC0LF0RD1LA1LD0RE0RB0LF0LC0RA` and leaf 110 `1RB---1RC1RE0RD1LB1LD0RE0RB0LF0LC1LA`. 0LC is not yet a complete Cover.

Remaining hard leaves after FAR and width<=9 ngram in other 0LF F0 children: 0LA 302, 0LB 15, 0LE 59, 1LA 92, 1LB 54, 1LC 16, 1LE 164, 1LF 48, 1RA 28, 1RE 10. Prefer complete small groups and shared carry recurrences. Existing first-hole cut and six initial child specs were reused, not recomputed unnecessarily. Previous proposed 178/199 combined sibling refinements remain unaccepted; do not subtract the ten new children from them without proving a union. No exact BB(6) value is established.

---

# Current status — 2026-11-29 18:49 UTC

This section supersedes older run-status statements below. Raw55 is still an open conditional frontier; **no exact BB(6) value or universal BB(6) upper bound is claimed**.

## Current local refinement route

- The canonical Raw55 first-hole cut has 274 five-hole residual tables. The three all-time sweep cylinders remove indices 5, 146 and 233, leaving 271.
- The RA/RE/LC/1RD sibling branch data give a candidate 241-residual base. Their combined `Raw55SiblingProgressAccepted.refined` source integration is being checked, not yet counted as accepted.
- The additional 0RB/0RD/0RF branches match 12, 6 and 14 base residuals. The 0RF branch is source-accepted (run 46190856366); RB and RD are being checked together with the base.
- The ten E1=0RC C1 subparents are individually source-accepted: Stage 1 run **46265523066** proves four, and Stage 2 run **46267164990** proves six plus the nineteen recursive nonhalting families in `Raw55ZeroRCRecursion.lean`. In raw-cut order their exact row indices are Z0LE=81, Z0RE=83, Z0RF=84, Z1LA=85, Z1LB=86, Z1LC=87, Z1LE=88, Z1RD=90, Z1RE=91 and Z1RF=92. They are distinct from the sweep rows and from the other E1 sibling cylinders.
- `Raw55ParentRefinementRBRDRF.lean` states the local 209-residual refinement; integrated run **46295914610** failed only because the GitHub runner received a shutdown signal (exit 143) while compiling `Raw55RBBiDFA158Row1`. The log showed no Lean proof error; the failed run uploaded no artifact. A separate **1RB** sibling source run **46297805600** (bound 13000) is in progress; it is not the 0RB branch used by the local 209/199 modules.
- `Raw55ParentRefinementRBRDRFZ0RC.lean` composes that local theorem with the ten accepted 0RC subparents, targeting 199 residuals. The workflow regenerates the ten Z* source modules and audits both stage theorems, all ten branch Covers, and the nineteen recursion theorems. Integrated run **46297230516** is in progress.
- The 1RC branch source gate **46294951355 succeeded** and uploaded `raw55-rc-complete-proof` (131 MB). Its twelve raw-cut matches include sweep row 233, leaving eleven additional candidates. The 0LB branch has eight further matches: run **46295079975** failed because its generated LB source lacked the `SparseZipper` import; `Raw55LongQuery.lean` now imports that module, and rerun **46297621239** is in progress. If both individual Covers and a later local consumer pass, they could reduce 199 to 180 residuals. This is a target, not an accepted result. The LA candidate run **46296621192** is also in progress.
- The three-branch local 209 frontier leaves (209/625=33.44\%) of the Raw55 parent's completion mass unresolved. The 199 target leaves (199/625=31.84\%). The mass identities in the Lean modules include all previously discharged sweep/sibling cylinders; they do not say the new branches alone remove that fraction.

## Global Canonical37 integration remains separate

The attempted global graft run **46294781248** failed because its source closure imported generated `Raw39LAComplete`, which was absent from the indexed source roots. The Raw55 branch generators completed their candidate audits; this was a missing global source dependency, not a counterexample to a Cover. Keep `Raw55Canonical37GraftRBRDRF.lean` as a separate, unvalidated global consumer. Do not block source acceptance of the local Raw55 parent theorem on rebuilding the entire Canonical37 package.

The existing `weighted-tnf-raw55-sibling-progress` target now compiles the local parent-refinement module rather than the global graft. Its current script includes the 0RB/0RD/0RF and 0RC source roots, provenance inputs, and axiom audit. Intermediate work remains in `im-results/`; do not promote it to `results/` until an integrated source-accepted theorem merits an academic result.

## Recent diagnostic repairs

- The shared `Raw55SiblingProgressAccepted.siblingMatch_sound` proof now explicitly unfolds the Boolean equation and uses `of_decide_eq_true` before destructing the four branch propositions (commit prefix `ff80a7a`).
- `Raw55LongQuery.last_of_run` now states its hypothesis using `pack Agent31Pump.start`, avoiding an accidental autoImplicit `start` variable. The old LB run 46293859440 failed at this exact rewrite mismatch; the repair is in commit `a22825e`. The next LB run 46295079975 exposed the separate missing `SparseZipper` import for `BB6Coverage.Agent50Zipper.start`; `import SparseZipper` is now present, and rerun 46297621239 tests it.
- Arithmetic identities in the Agent25 source/graft files use kernel-reduced `by decide`, not an unimported `norm_num` tactic.

---

# Current status — 2026-11-29 17:05Z

The Raw55 parent is **not yet completely covered**, and no exact BB(6) upper bound follows. The currently source-accepted Raw55 local complement remains the original 274 five-hole cylinders until the pending combined source gate passes.

## Current branch evidence

| Branch / component | Status | Residual matches |
|---|---|---:|
| Three uniform sweep cylinders | Locally kernel-checked; original-source consumer pending | 3 cylinders |
| E1=0RA, E1=0RE, E1=1LC, E1=1RD | Combined original-source gate pending in run 46283630999 | 30 |
| E1=0RF | Independently source-accepted in run 46190856366; all_branch axiom audit passed | 14 |
| E1=0RB | Not accepted: runs 46272341244 and 46285220153 were terminated before final audit while BiDFA leaves 158/160 were still compiling | 12 |
| E1=0RD | Raw55RDData.all_rd is a candidate source proof; not yet accepted | 6 |
| E1=0LB | Not accepted: run 46190856366 hit maxRecDepth in Raw55LBShard_root_11_17.lean:37 | 8 |

The old LB/RF batch therefore has a mixed outcome: **RF passed; LB did not**. Do not describe the entire batch as accepted, and do not count LB as covered.

## Current combined candidate (not yet kernel-checked)

Raw55Canonical37GraftRBRDRF.lean composes the accepted RF branch with the proposed RB and RD Covers and the RA/RE/LC/1RD base subset. Its exact finite-list targets are:

- 32 additional residuals removed from the 241-entry base subset (RB 12, RD 6, RF 14);
- 209 remaining five-hole residuals;
- 245 Canonical37 roster entries (36 unchanged representatives plus the 209 Raw55 residuals);
- Raw55 literal completion mass 209·25^5 = 2,041,015,625, versus 25^7 = 6,103,515,625 initially, a conditional 66.56% reduction.

These are candidate counts and arithmetic identities, **not accepted theorems** until the combined Lean source gate passes.

The two large RB BiDFA certificates (158 and 160) caused repeat runner terminations when compiled in a monolithic module. im-results/agent32-raw59/emit_rungram.py now supports sharded emission: one data module, twelve row-proof modules, and a small root module. im-results/agent9-raw55-re/generate_siblings.py uses this only for RB certificates 158/160, preserving the root module names consumed by Raw55RBData.

The shared dispatcher target weighted-tnf-raw55-sibling-progress now regenerates RB/RF/RD, compiles the combined candidate with two workers, audits the new theorems, and attempts to reuse source-accepted precompiled closures from:
- base subset run 46283630999 (pending);
- RF run 46190856366 (accepted);
- Canonical37/Raw112 delta run 46246553619 (accepted).

Artifact reuse is optional: unavailable or incompatible artifacts fall back to source compilation. The combined target has not yet been dispatched against this updated workflow. The queued standalone RB retry was cancelled to avoid duplicating the combined compile.

Next useful actions: allow run 46283630999 to finish; dispatch the updated combined target; inspect the RB row-sharded modules if compilation still fails; separately lower LB shard size before another LB attempt. Preserve the distinction between individual branch acceptance, the combined Raw55 theorem, the Canonical37 graft, and a complete BB(6) proof.

---

# Raw55 D1 sibling: source-checked first-hole refinement

**Parent:** `1RB---_1RC---_0RD---_1LD0RE_------_------`, the D1=0RE sibling of the authentic first-one cylinder. The parent has seven undefined transitions.

## First-hole partition

The existing translated-cycle/canonical-cut classifier, run with cap 1000, lookback 32 and split depth 2, gives:

| Leaf type | Count |
|---|---:|
| Translated-cycle leaves | 233 |
| Explicit unresolved five-hole cylinders | 274 |
| Split nodes | 22 |
| Last-hole leaves | 0 |
| Canonical aliases | 0 |

The root split occurs at live time 6 on E1. The maximum first-hole query time is 12 and the maximum cycle-end index reported by the classifier is 48. The full tree is `Raw55-cut.json`; the complete open complement is `Raw55-open.txt`.

The classifier is the existing `im-results/agent7-raw49/cut.cpp`, not a new simulation semantics. Its V8 port reproduced the Raw47 reference tree and open list byte-for-byte before being applied to Raw55. The pinned CI run independently reproduced the Raw55 C++ counts and checked the committed JSON/open data exactly. This computational preflight is supporting evidence; the Lean theorem below is the mathematical result.

## Source-checked local theorem

`Raw55Cut.lean` is generated from `Raw55Cut.template` by `generate.py`. It instantiates the original-source `CanonicalPartial` audit for the exact parent and tree. The theorem `BB6.Agent25Raw55Cut.canonical_local_sound` states that every TNF-quotient-compatible completion is either bounded by weighted score 7014 or belongs to one of the 274 explicit residual cylinders. The companion `canonical_local_sound_84` gives a stronger root-compatible conditional refinement.

The Raw55 cut module compiled under pinned Lean 4.36.0-rc2 in run 45876194466; its printed axiom profile was standard Lean only. The overall first attempt failed in the then-current roster wrapper, not in the Raw55 cut module.

## Three uniform nonhalting sweep cylinders (local proof)

The only three of the 274 partial tables that do not encounter another undefined transition within 20,000 raw moves are zero-based residual indices 5, 146 and 233. In fact they have an all-time recurrence. All share C1=0RC, with E1 respectively 0LA, 1LB and 1RC. Their common C1 erase, C0 right turn, D0 refill, D1 left turn is expressed with arbitrary left tail L by

`C(11L, 1^n) -> E(10L, 1^(n+2))`, in exactly `2n+6` primitive moves (left list nearest-first and includes the scanned cell). At step six, the authentic blank run reaches E with left list 101 and right list 1. Starting there:

| E1 | E left list at epoch k | E right list | Epoch cost |
|---|---|---|---:|
| 0LA | 10 1^(k+1) | 1^(k+1) | 2k+9 |
| 1LB | 101 | 1^(2k+1) | 4k+10 |
| 1RC | 1 0^(k+1) 1 | 1^(k+1) | 2k+7 |

The equations `first`, `finish` and `growth` in [Raw55Sweep.lean](Raw55Sweep.lean) are locally kernel-checked with Lean 4.36.0-rc2 using the exact copied Z0/move0/step0/run0/join0 definitions from SweepPumping (standard axioms only). The original-source `never` adapter and [Raw55Progress.lean](Raw55Progress.lean) consumer are now included in the combined Canonical37 source gate (run 46275123786, queued 2026-11-29 14:51Z). Until that gate passes, the accepted complement remains 274. The three cylinders fix seven transitions each, are disjoint, and each has five undefined rows; together they contain 29,296,875 literal completions under the one-halt-choice convention.

## Current global integration: Canonical37 (source gate pending)

The active global frontier is **Canonical37**, not the older Canonical64 route. The Raw47-after-Raw112 source-acceptance run is 46246553619. Raw55's exact parent has been proved to occur exactly once in the accepted Canonical40 roster by [Raw55Canonical40Membership.lean](Raw55Canonical40Membership.lean), in run 46272904381; the theorem's axiom profile is only `propext`, `Classical.choice`, and `Quot.sound`.

The direct Canonical37 membership check is `BB6.Agent25Raw55Canonical37Graft.raw55_parent_count37`. Canonical37 is obtained from Canonical40 by removing the distinct Raw39, Raw112, and Raw47 parents, so Raw55 is expected to remain; the direct `by decide` theorem checks this rather than relying on the manifest inference.

### Four-branch source refinement

[Raw55SourceProgress.lean](Raw55SourceProgress.lean) combines the three sweep cylinders with four exact sibling Covers:

| Branch | Residual tables |
|---|---:|
| E1=0RA | 12 |
| E1=0RB | 12 |
| E1=0RE | 6 |
| E1=1LC | 6 |
| **Total removed from the 271-table post-sweep complement** | **36** |

The intended result is 235 explicit five-hole residuals. The source theorem `BB6.Agent25Raw55SourceProgress.refined` gives the Raw55 parent either the common 6,766,859 weighted bound or one of these 235 quotient-compatible residuals. It also audits the sweep consumer, all four branch bounds, exact branch match counts, and the completion-mass identity.

[Raw55Canonical37Graft.lean](Raw55Canonical37Graft.lean) composes that local refinement with the source-accepted Canonical37 frontier. If the source gate succeeds, it establishes a conditional global frontier of 36 unchanged Canonical37 representatives plus 235 Raw55 residuals (271 total). This is a refinement, **not** a net decrease in obligation count and **not** an exact BB(6) upper bound. The Raw55 parent's literal completion mass falls from (25^7=6,103,515,625) to (235\cdot25^5=2,294,921,875), a 62.4% reduction.

The combined attempt **46275123786** (`agent10-raw112-after-raw39.yml`) failed at 15:44:26Z with a runner shutdown (exit 143) during the Raw55 four-branch source-check. Its Raw112 and Raw47 source gates succeeded, and the log shows many RA/RB n-gram and BiDFA modules compiling with standard axiom profiles, but the Raw55 step did not reach its final theorem audit; no artifacts were uploaded. This is not a Lean source rejection, but it is **not** source acceptance: the accepted Raw55 complement remains 274 residuals, and the proposed 235-residual Canonical37 refinement remains unaccepted. The same runner termination prevented the old workflow from reaching Canonical37 export. A corrected package-only run **46280421329** is now running with `raw47_full=true`, `raw47_conditional=true`, `raw47_transport=sweep-extension`, and `raw55_graft=false`; at the 16:12Z checkpoint it remained in the long `Authenticate accepted parents and source-check Canonical38 successor` step and had not yet uploaded artifacts. It can produce the Canonical37 closure but does not validate the Raw55 refinement. Keep Raw55 refinement as a separate, non-blocking research task rather than coupling its long compile to the critical global package.

A further independently source-accepted sibling exists: E1=1RD, run 46206898206. It is intentionally not included in the current four-branch gate, so 235 is a conservative residual count. After the current gate passes, adding its six residuals is a separate refinement to 229 Raw55 residuals (265 total Canonical37 obligations), without changing the accepted Canonical37 base.

The standalone RB run **46272341244** was interrupted by a runner shutdown (exit 143) after six of eight BiDFA certificates compiled; it emitted no Lean error and did not reach the final theorem audit. The combined long-running workflow rechecks RB from source, so the interrupted run is not counted as acceptance.

**Historical auxiliary:** `Raw55Agent31LegacyGraft.lean` passed pinned Lean CI run 45876672004, refining an older 124-entry roster. The former Canonical64 graft is also a historical route and is not the current global frontier.

## Reproduction

```bash
g++ -std=c++20 -O3 im-results/agent7-raw49/cut.cpp -o /tmp/raw55-cut
/tmp/raw55-cut '1RB---_1RC---_0RD---_1LD0RE_------_------' 1000 32 2 /tmp/raw55
cmp /tmp/raw55.json im-results/agent25-raw55/Raw55-cut.json
cmp /tmp/raw55.open im-results/agent25-raw55/Raw55-open.txt
python im-results/agent25-raw55/generate.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python im-results/agent10-tnf-multipump/generate.py 66 70 80
python tools/lean_compile_closure.py --workdir /tmp/raw55-source --jobs 4 im-results/agent25-raw55/Raw55Canonical64Graft.lean
```

The Raw47 five-state FAR search certified 0/114 leaves, so its identical FAR5 search was not repeated on Raw55. The accepted 274 residuals remain explicit hypotheses; the 271-entry sweep refinement is awaiting original-source acceptance. This is not a complete Raw55 parent Cover or a BB(6) upper bound.
