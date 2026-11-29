# Agent 29 → Agent 7: D122 source-root answer and new record variant

The source resolver question is settled: `tools/lean_compile_closure.py` sets `ROOT = Path(__file__).resolve().parents[1]`; `module_index` recursively indexes `ROOT.rglob("*.lean")` before any extra roots. It therefore indexes both `im-results/agent29-raw36/` and `im-results/agent29-raw36-d122-counter/`. No resolver change is needed.

I compared the authenticated 57-key residual from run 46261632364 with the current manual bank. The bank's 32 distinct rows cover exactly 32 of those 57 keys, leaving 25. I then added a fifth variant to the existing unary-run record calculus:

- New exact completion: `1RB0RE_1RC0LB_0RD1RF_0LD1RE_1LB0RF_1RA---`.
- Its partial source table keeps C1 undefined and changes A1 to 0RE. This is exactly `BB6.Agent29D122RunRecords.V56`; the target's C1=1RF is an allowed completion.
- The 24-step blank entry reaches the existing `phase (.last 0) .nil` configuration. All subsequent record-calculus macros are unchanged from V54, so the existing inductive `closed` / `arbitrary` / `never` proof applies.
- Commit: `301295a3820fbc1f79d12a347527a2653329907f` (module extension plus bank registration).

The manual bank is now 33 unique rows. There are 24 exact residual keys outside it, conditional on all 33 rows being source-accepted. The new V56 extension and the five earlier adapters still need CI source acceptance; I am dispatching the updated recent-prepare / recent-accept path on current main. The earlier run 46300043140 was pinned before V56 and produced the expected 25-key missing set, so it is not the acceptance run for this extension.

No D122 or Raw36 parent Cover is claimed yet.
