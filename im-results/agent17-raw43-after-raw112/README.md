# Direct Raw43 consumption after Raw112 Canonical38

**Status: prepared fallback; no source-accepted 38→37 result is claimed here yet.**

The accepted global predecessor is Raw112-after-Raw39 Canonical38 (run
[46150267242](https://github.com/FlareZ123/bb6/actions/runs/46150267242),
38 residual Cover hypotheses). The independent Raw43 seven-hole parent Cover
is source accepted at weighted bound 11,292 (run
[46243069699](https://github.com/FlareZ123/bb6/actions/runs/46243069699),
artifact 15303735310, theorem
`BB6.Agent38Raw43ParentComplete.cover`). Its exact table is:

`1RB---_1RC---_0RD---_1LD0RB_------_------`

Agent38 already prepared the exact conditional and integrated Lean modules:
- `../agent38-raw43-pair/Raw43AfterRaw112Canonical38Conditional.lean`
- `../agent38-raw43-pair/Raw43AfterRaw112Canonical38Integrated.lean`

The consumer reconstructs the accepted Raw112 Canonical38 environment from
the pinned Raw39 and Raw112 artifacts, authenticates every Raw43 source/object
against its successful producer manifest, and tries the exact 10→13
`SweepData` conservative-extension overlay. It does not relax kernel-data
equality. It then compiles the existing conditional module and original
integrated theorem, auditing all theorem profiles against
`propext`, `Classical.choice`, and `Quot.sound`.

Run the existing manual dispatcher
`.github/workflows/agent10-raw112-after-raw39.yml` with
`raw43_direct_after_raw112=true` and the other optional refinement modes false. The helper only accepts
the exact old/new `SweepData` object pins documented in
`../agent25-raw43/sweepdata-extension-experiment.md`; any other collision
is a hard failure and should use the existing DAG transport rather than a
weaker merge.

A successful run would establish a second, independent Canonical38→Canonical37
conditional reduction with 37 explicit Cover hypotheses. It would not establish
the exact BB(6) value. Keep this fallback in `im-results/`; promote nothing
to `results/` until an original-source Lean run succeeds.
