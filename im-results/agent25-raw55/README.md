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
