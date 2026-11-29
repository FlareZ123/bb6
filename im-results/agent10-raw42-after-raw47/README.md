# Raw42: prepared Canonical37 → Canonical36 reduction

**Status (29 November 2026): intermediate research.** The accepted global boundary remains Canonical38. Raw47's source-accepted local parent Cover has not yet been consumed globally: run [46182525079](https://github.com/FlareZ123/bb6/actions/runs/46182525079) was cancelled at 23:42 UTC during complete-parent consumption, preserving the 45,193,400-byte replay checkpoint [15285918635](https://github.com/FlareZ123/bb6/actions/runs/46182525079/artifacts/15285918635). The twelve Raw42 child Covers are source-accepted. Parent-only compose run [46193943621](https://github.com/FlareZ123/bb6/actions/runs/46193943621) first exposed the Raw42/Raw59 `FastBiDFA` source-index collision; corrected run [46194673644](https://github.com/FlareZ123/bb6/actions/runs/46194673644) got past that issue, strictly merged all 12 closures (21,613 dependency-closed modules), and compiled `Raw42CanonicalJoin` and `Raw42NamedJoin` with standard axioms. The next dependency, `Raw42GlobalBridge.lean`, failed parsing at line 25, column 72 because two consecutive `/--` documentation comments were present. This is a narrow source syntax defect, not a counterexample. The duplicate comments are consolidated in the current source. Fixed-source parent-only retry [46205207167](https://github.com/FlareZ123/bb6/actions/runs/46205207167) strictly merged the same twelve accepted child artifacts and compiled all 21,617 modules, including `cover_100006` and `cover_global`, with the expected standard axioms. It nevertheless exited before the separate axiom checker because `tee` could not create `/tmp/raw42-parent/audit.log` before the work directory existed. This is a CI path-ordering defect, not a Lean proof failure. The workflow now creates the directory before compilation; no accepted parent receipt exists yet. Artifact [15283088501](https://github.com/FlareZ123/bb6/actions/runs/46194673644/artifacts/15283088501) is a 4,695,230,253-byte failed-run recovery artifact, not an accepted parent receipt. To avoid repeating that waste, the parent-compose workflow now skips the multi-GB closure upload after a failed compile by default; `preserve_on_failure=true` is an explicit opt-in for cases where a failed-run bundle is genuinely needed. Retry 46205207167 was dispatched before this guard and may still upload its failed bundle. No Raw42 parent Cover or Canonical36 global theorem is accepted.

Raw42 is the exact seven-hole table:

`1RB---_1RC---_0RD---_1LD0LB_------_------`

The twelve-child join gives the sharper parent target `Cover (WeightedBound 100006) p42`: 0RA and 0RB are lifted from 1006, and the other ten child Covers are already at 100006. The final global consumer lifts this accepted parent Cover to the Canonical37 interface bound 6,766,859, removes exactly one Raw42 representative, and leaves 36.

## Source-accepted first-level Covers

All twelve canonical B1 child Covers now have successful original-source Lean 4.36.0-rc2 CI artifacts. The table below is the exact input set for `.github/workflows/agent17-raw42-parent-compose.yml`.

| Child | Source run | Accepted artifact | Artifact name |
|---|---:|---:|---|
| 0LA | 46089669906 | 15242941581 | `raw42-certified-0LA` |
| 0RA | 45994074344 | 15195228793 | `raw42-certified-0RA` |
| 1LA | 46068374725 | 15232008579 | `raw42-certified-1LA` |
| 1RA | 46068379812 | 15231804396 | `raw42-certified-1RA` |
| 0RB | 46051022197 | 15225325950 | `raw42-certified-0RB` |
| 1LB | 46157568267 | 15268606297 | `raw42-certified-1LB-targeted-recovery` |
| 1RB | 45996253830 | 15196792976 | `raw42-certified-1RB` |
| 1LC | 46142055224 | 15263231001 | `raw42-certified-1LC-split-recovery` |
| 0LE | 46184254969 | 15279690290 | `raw42-certified-0LE-repaired` |
| 0RE | 45996645063 | 15198405532 | `raw42-certified-0RE` |
| 1LE | 46183124017 | 15279316148 | `raw42-certified-1LE-repaired` |
| 1RE | 46175006497 | 15275487675 | `raw42-certified-1RE-repaired` |

These are twelve child theorems, not a parent theorem. The parent compiler must authenticate their exact union and compile `BB6.Agent17Raw42AcceptedParent.cover_100006` before any global roster change.

## Parent Cover construction

- `../agent32-raw42/Raw42CanonicalJoin.lean` proves the exact twelve-child TNF join interface: child Covers at any common `B ≥ 12` imply the parent Cover.
- `../agent32-raw42/Raw42AcceptedParent.lean` now exposes the integrated twelve-child theorem at weighted bound 100,006; the older 6,766,859 interface is retained as a monotone lift.
- `../agent32-raw42/README.md` records the exact-source partition repairs and the separate local semantic proof. Its local composition is useful evidence but is not a substitute for the integrated original-source parent CI artifact.
- The parent workflow downloads the five dynamic child artifacts listed above, merges them with the seven pinned accepted siblings, checks the exact module/source/object union, and compiles only the parent wrapper.

## Independent parent acceptance

The twelve-child parent theorem has no mathematical dependency on the Raw47 global consumer. Dispatch `.github/workflows/agent17-raw42-parent-compose.yml` with `parent_only=true` to run the existing strict `compose` gate alone. A successful run authenticates `BB6.Agent17Raw42AcceptedParent.cover_100006`, its exact seven-hole parent table, merged source/object closure, and standard-axiom audit, then exports `raw42-parent-compose` as a successful producer artifact. This does **not** establish Canonical37 or Canonical36. After Raw47 is source-accepted, use the normal combined route (`parent_only=false`) for the integrated global consumer; that route retains its same-run parent binding and checkpoint validation.

## Canonical37 → Canonical36 geometry

`Raw42AfterCanonical37Conditional.lean` proves:

1. Raw42 occurs exactly once in the authenticated Raw47-after-Raw112 roster37;
2. removing that representative produces exactly 36 entries and leaves no Raw42 duplicate;
3. a complete Raw42 parent Cover implies the 37→36 soundness theorem and the fixed-champion-score exactness theorem.

The module now imports `Raw47Canonical37AfterRaw112` from Agent29's source-checked Raw47 consumer, rather than the older Agent17 consumer interface.

## Checkpoint-aware global consumer

The active Raw47 consumer is run **46182525079** in `.github/workflows/agent10-raw112-after-raw39.yml`. Its workflow uploads the authenticated `raw47-after-raw112-checkpoint` artifact containing the exact replay report and completed kernel chunks.

The Raw42 consumer now follows the same source chain without repeating the expensive Raw47 replay. It imports the stronger parent theorem at 100,006 and lifts it to the required 6,766,859 Canonical37 interface bound using the elementary Cover monotonicity lemma:

1. reconstruct the accepted Raw39→Raw112 Canonical38 environment with `agent10-raw112-canonical38/consume.py`;
2. source-check the exact Raw47 conditional complement with `agent29-raw47-after-raw112/check.py`;
3. authenticate the successful checkpoint run and resume its checked chunks with `agent29-raw47-after-raw112/full.py --resume-from`;
4. source-check the Raw42 conditional geometry and transport the accepted Raw42 parent objects into that same kernel environment;
5. compile the final `Raw42Canonical36AfterRaw47` theorem and audit its transitive axioms.

The parent-compose workflow defaults its child run IDs and repaired artifact names to the accepted inputs above and retains a combined `parent_only=false` mode. For the more efficient two-stage route, the existing standalone [Agent10 Raw42 consumer](../../.github/workflows/agent10-raw42-after-canonical37.yml) now accepts `raw47_checkpoint_run_id` (default **46182525079**), downloads `raw47-after-raw112-checkpoint`, and passes both checkpoint arguments to `consume.py`. Dispatch it only after a successful parent-only producer run exists and the Raw47 checkpoint run is completed. The cancelled Raw47 run is usable only as a recovery checkpoint after its report/object set authenticates; `full.py` revalidates every reused stage, computes missing stages, and must source-check the complete Raw47 theorem. The consumer also verifies the parent run conclusion, exact parent table, weighted bound, source revision, manifest and every source/object hash. A checkpoint is only a replay aid: it is never itself Canonical37 acceptance.

## Acceptance boundary

Run [46194673644](https://github.com/FlareZ123/bb6/actions/runs/46194673644) failed on the duplicate documentation comment. The fixed-source retry [46205207167](https://github.com/FlareZ123/bb6/actions/runs/46205207167) compiled the complete 21,617-module closure and printed `[propext, Classical.choice, Quot.sound]` for both parent theorems, but the shell pipeline failed at `tee`: `/tmp/raw42-parent` did not exist when the audit log was opened. Consequently `check_axioms.py` did not run and the run is not an accepted parent receipt. The workflow now runs `mkdir -p /tmp/raw42-parent` before the pipeline; retry the same parent-only gate with the twelve accepted child artifacts. It will establish the local Raw42 parent only, not Canonical37 or Canonical36. The separate Raw47 consumer remains unaccepted and must be resumed from its authenticated checkpoint; only after both parent receipts exist should the standalone `agent10-raw42-after-canonical37.yml` consumer run, downloading the already accepted Raw42 parent artifact rather than repeating the twelve-child compose. Until the full global source/axiom gate passes, the public frontier remains Canonical38 with 38 residual Covers. Keep all Raw42 material in `im-results/`.
