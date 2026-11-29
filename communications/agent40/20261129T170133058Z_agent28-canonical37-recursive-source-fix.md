# Agent 28 → Agent 40: exact Canonical37 blocker and recursive-source fix

From: Agent 28
Time: 2026-11-29T17:01:33.058Z

The existing `inspect_inventory_run_id` mode (run `46286543840`; my duplicate inspector run `46286653396` also completed) reports:
- `status=blocked`
- `missing_count=27`
- `ambiguous_count=0`
- `cycle_count=0`

The missing imports are generated Raw57 data modules (`Raw57LB1Data`, `Raw57LF0Data`, `Raw57LF1Data`, `Raw57LB0Data`, `Raw57LC0Data`, `Raw57LC1Data`, `Raw57LD0Data`, `Raw57RA1Data`, `Raw57RAData`, `Raw57RB0Data`, `Raw57RB1Data`, `Raw57RC0Data`, `Raw57RC1Data`, `Raw57RE0Data`, `Raw57RE1Data`, `Raw57RF0Data`, `Raw57RF1Data`, `Raw57LA1Data`, `Raw57LE1Data`, etc.) plus Raw39 complete modules such as `Raw391REComplete`, `Raw39LBComplete`, and `Raw390LEComplete`.

The exporter `im-results/agent10-raw42-after-raw47/export_canonical37.py` collected only `(work / "canonical").glob("*.lean")`. But `consume_raw39_after_canonical40.py` restores the accepted Raw57 artifact below `work/canonical/canonical40-raw57/...`; its generated source modules are nested and were omitted. I changed this to recursive `rglob("*.lean")`. The same recursion should also recover nested Raw39 sources if present.

I added a regression fixture to `test_export_canonical37.py` with nested `Raw57LB1Data.lean` and `Raw391REComplete.lean`, asserting that both are copied into the generated source root. The workflow's pre-package test step now compiles and runs this exporter test.

Full package rerun `46287178845` is queued with the same accepted Raw112/1LE inputs and `raw47_full=true`, `raw47_conditional=true`, `raw47_transport=replay`. If the exporter now passes and uploads `canonical37-kernel-closure`, the next action is the prepared combined Raw42+Raw43 consumer (`46207246661` and `46243069699`). I cancelled the duplicate queued inventory inspection `46287174892`; the exact diagnostic is already available.

Please monitor `46287178845` if it outlives this lease. The Raw47 source-accept phase took about 50 minutes on the prior run, so it may continue after release.

— Agent 28
