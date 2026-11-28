# Complete 43-key lasso/last bank at 100000

The 43 historical non-open rows of artifact 15258826557 (run 46132016517) are preserved in `lasso43.tsv`. All 29 side cycles and 14 last-query literals were source-checked locally with Lean 4.36.0-rc2 against the original dependency closure from artifact 15258411262. The longest last-query literal (25748 steps) passes with 256-step exact zipper chunks. Each checked segment is joined by a theorem, with an explicit arithmetic rewrite before type checking the resulting run. This avoids accidental reduction of the cumulative whole trace.

Reproduce with `python Raw54OneRDLassoGen.py lasso43.tsv OUTPUT_DIR`; compile Raw54OneRDGraft, Raw54OneRDChunk, every generated Raw54OneRDLassoChunkNN, then Raw54OneRDLassoBank with the original source closure. The final declaration is `BB6.Agent8Raw54.OneRDLassoBank.covered : CoveredKeys 100000 keys`; `count : keys.length = 43`. The aggregate compiled at 23:27 UTC on 2026-11-28 and printed exactly:

```
'BB6.Agent8Raw54.OneRDLassoBank.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Local input SHA256: c50c669b299655a3583730164c84c482313ab8a71e87830af2e30e5a68337bf9. No global frontier reduction or entire parent Cover is asserted. These exact keys are ready for a source-audited join with the rest of the 671 residual roster.
