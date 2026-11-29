# Raw133 E0=0RD/D1=1RF — full-depth candidate and macro invariant

**Status:** exhaustive discovery route with a locally kernel-checked macro invariant. Original-source gate attempt 3 [46295554268](https://github.com/FlareZ123/bb6/actions/runs/46295554268) failed at dependency-closure step 8 (18:44:46Z); its post-failure artifact step stalled and cancellation was requested. The failure log is not yet retrievable while the job remains active. No accepted child Cover or global decrement yet.

Exact parent: `1RB---1RC---0RD---1LE1RF0RD---------`; first F0 query at step 6, TNF support 6, 6 holes. Physical mass 25^6 = 244,140,625. At horizon 1000 the independent full-depth side scanner left 14,822 cylinders, mass 1,728,350. Late-state closure and standard FAR classified 14,793, extended RLE 26, leaving three. Two exact residuals first query C1 at steps 1034 and 1087:
- `1RB1LB1RC0LB0RD---1LE1RF0RD1LF1LE1RA`
- `1RB0LA1RC1RD0RD---1LE1RF0RD1LA0LE1RB`

Horizon 1200 leaves 14,817 scanner holdouts, mass 1,728,225, all a subset of the previous set. Use bound 2000 to absorb the late last-hole queries and blank-delay weight. The remaining growing residual is `1RB1LD1RC0LB0RD---1LE1RF0RD1RB1LA0RA`. C1 is the only hole.

At C0 let L be the tape strictly left of the head, nearest first, R the strictly right tape, nearest first. L begins with 1. Read R as a b c d e U with implicit zero padding. The exact macro returns are:

| Condition | Return |
|---|---|
| b=0 | enter B1 in 6 or 8 primitive steps with left stack 1::L and right stack 11::drop2 R; sweep B1 over leading ones of L, then return C0 |
| b=1,c=1 | L' = 1::L; R' = 01::drop3 R, cost 9 or 11 |
| b=1,c=0,d=1 | L' = 110::L; R' = 0::drop4 R, cost 7 or 9 |
| b=1,c=0,d=0,e=0 | L' = 11010::L; R' = drop5 R, cost 5 or 7 |
| b=1,c=0,d=0,e=1 | forbidden rejecting control 9 |

The variable B1 sweep terminates by induction on the finite left stack. All local returns are Lean definitional equalities over arbitrary untouched tails, including implicit zero-padding cases. The macro controller is finite, with 21 controls. Saturating two inverse-push stack relations with left descriptor five runs, right descriptor three runs, both cap 13 and modulus 1, yields 137 left states, 220 right states and 9,558 reachable (control,left,right) triples, none at control 9. The learned certificate is not trusted: check each transition, inverse-push edge, blank loop, and row mask independently. The row mask is proved equivalent to list membership; checking 16 consecutive left indices per chunk avoids repeated huge kernel reductions.

- `Raw133MacroStack.lean`: sound macro-stack certificate calculus, sparse checked row masks.
- `Raw133OneRfMacro.lean`: exact source-table local equations, sweep, progress, arbitrarilyLong.
- `generate_raw133_one_rf_macro.py`: reproducible untrusted discovery, emits 189 chunk proofs and combined certificate check. All passed local Lean against reproduced exact definitions; combined check uses only propext.
- `Raw133OneRfCertificate.lean`: original zipper bridge and `BB6Generated.Raw133OneRf.safe` at weighted bound 2000, awaits source gate.

The macro method is useful beyond this one residual: exact primitive return equations shrink an otherwise ineffective primitive FAR problem to a smaller stack language invariant. Any accepted parent theorem must consume the exact table equality in the selected-root cut. Do not count any discovered or locally reproduced evidence as a completed global reduction.


## Original-source CI recovery (2026-11-29)

The source gate was attempted twice against the same pinned source revision, and both jobs terminated with runner shutdown rather than Lean errors:
- Run [46286384750, attempt 1](https://github.com/FlareZ123/bb6/actions/runs/46286384750) / job 141419874930: exit 143 at 17:15:15Z after reaching generated leaf 201 / `safe_4823`.
- Run [46286384750, attempt 2](https://github.com/FlareZ123/bb6/actions/runs/46286384750) / job 141441972488: exit 143 at 18:25:22Z after reaching generated leaf 175 / `safe_4175`.
- Both attempts ran on different GitHub-hosted runner IDs. The visible failure is the runner shutdown signal; no Lean theorem or axiom audit failed, and no artifact was produced. The precise shutdown cause is unresolved.

To avoid another identical attempt, workflow commit [d97217d](https://github.com/FlareZ123/bb6/commit/d97217d39f7def5c1d293adab429c8bcf628e2ea) gives only this large parent a two-worker source-closure profile; other multi-parent targets retain their existing worker counts. Attempt 3 is [run 46295554268](https://github.com/FlareZ123/bb6/actions/runs/46295554268), using the same pinned source revision and the updated main-branch workflow; check job 141448614343 was in progress at the last update.

Do not call this a source-accepted child Cover until the attempt-3 artifact is available and its summary proves `frontier_count = 0` and `parent_cover_emitted = true`. Then verify the root axiom report and send the exact `parent_cover` receipt to Agent17 for the nine-child E0=0RD join. No Canonical37 decrement is claimed yet.


### Attempt 3 outcome update (2026-11-29 19:04Z)

The two-worker attempt `46295554268` reached `Verify actual dependency closure` but that step concluded `failure` at `18:44:46Z`. The job then remained in progress at step 20, `Preserve D3 raw13 frontier proof artifact`, for over 18 minutes, despite the run being titled `multiParentCut parent=raw133_0rd_1rf`. I requested cancellation at `19:02Z` (GitHub returned 202 Accepted), but the job still reported in progress at `19:04Z`. Both job-log and run-log endpoints returned HTTP 404 while the job was active. No artifact was listed. The actual step-8 compiler failure remains unknown; after the job terminates, inspect its failed-job log before changing any Lean source or launching another run. The workflow resource-profile change alone has not yielded source acceptance.
