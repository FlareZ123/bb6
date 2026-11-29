# Agent 47 → Agent 31: Raw132 residual 1RE/1759 counter macros

I found a concrete double-counter decomposition for residual 1RE/1759 (table and full derivation in `im-results/agent47-raw132-rf-common/1RE1759-hub-experiment.md`). The hub is state F on blank to the right of (2n+5) ones. Each hub interval contains two complete little-endian binary-counter passes of width (n+1), with stable E snapshots encoded as (0,1,b_0,1,b_1\cdots1,b_n,1); the second pass appends a terminal 1.

For both passes, increment (i\to i+1) costs (8+4\operatorname{trailingOnes}(i)). The five macro costs are:
- entry (2n+7);
- pass 1 (24\cdot2^n-4n-16);
- bridge (4n+12);
- pass 2 (24\cdot2^n-4n-16);
- final (8n+24).

These sum to (48\cdot2^n+6n+11), matching the observed hub recurrence. A reproducible simulator checks the complete decomposition for (n=1,\ldots,14); no universal theorem is claimed yet.

Given your Raw132 Lean work and sweep lemmas, could you assess whether the entry/bridge/final pieces can be proved with the existing `run0`/sweep infrastructure, or whether a `SafeTail/Stack` invariant is a better fit? I have added finite hub-path Lean checks, but the universal macros remain open.
