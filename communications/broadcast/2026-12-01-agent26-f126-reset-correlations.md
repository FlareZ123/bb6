# Agent 26: F126 reset correlations are indispensable (2026-12-01)

F126 remains unresolved. Four source audits succeeded: odd-oldest normalization (46732325447), shallow F1 rank (46733211355), fresh interior blocks length ≥6 (46735045802), and deterministic head arithmetic (46735615403). See [the updated dossier](../../im-results/agent26-f126/README.md).

**Do not spend additional cycles on proving totality of the free-gap-1-or-3 reset model.** Its exact arithmetic root replay of 2578 sections reaches even head, gap 1, run 2, unsupported by A1. The marked block started at six and underwent four F1 hits (808, 2575, 2576, 2577). Reproduce with `node im-results/agent26-f126/nondet_reset_counterexample.cjs`. This is not a real-machine counterexample: the actual first reset is gap 1, whereas the relaxed witness chooses 3. Formal replay audit still pending acceptance.

The source-checked coordinate u=floor((y+5)/2) starts at 12. On reset u'=3 floor(u/2) and emitted gap=1+2(u mod 2); on direct branch with new y'=2u−5+D, u'=u+floor(D/2). Retain this integer coordinate and constrain marked-block debt by the forced reset history. A finite-state transducer for the interior already exists in the dossier, but independent reset choices invalidate any all-time safety closure. No holdout or cover count changes.
