# Raw43 B1=0RE, E1=0LF exact local source closure

2026-11-29, Agent25. The first five-hole LF child now has an actual Lean theorem:

```lean
BB6.Agent25Raw43E0LF.all43child :
  ∀ m, compatible p43child m → WeightedBound 741 m
```

Table: `1RB---_1RC0RE_0RD---_1LD0RB_---0LF_------`. This covers all 25^5 = 9,765,625 raw completions in the weighted model. The exact source partition has 10,357 cycles, 1,882 final-query leaves, 540 splits and 182 residual cylinders; 143 residuals are FAR certificates and 39 are BiDFA/direct-growth proofs. Physical candidate census: cycle mass 9,085,525, finite-query mass 668,950, residual mass 11,150; max final query 735. The Lean theorem is the decisive result, not those discovery counts.

## Reproducibility

Use existing `generate.py 0lf` with `RAW43_BIDFA_BATCH=6`, current `spec_0lf.json` (blob b9b9ab13ccafb09b311e62ae32310279c74564d0), and `fast_partition.cpp` at cap 1000/lookback 32. Regenerated partition SHA256 c4fa5acb420ec19167d55e53955f4d6d0a85153553efacd539883256b4779832; open list a1bd797bda1117483cb441968e5622e2f5cf03f0ad652166f606c4bc0633f378. Exact macro source `Raw43E0LFM61Macro.lean` blob 196b889321144de7c422e65122d23850c55e5b77, `PeriodicWords.lean` blob 4e70e0f0262a89814563c773fa25057b2ba4a102. Both compiled on Lean 4.36.0-rc2, compiler SHA256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00. M61's `first`, `growth` and `never` have only propext/Quot.sound. The five companion leaves M70/73/77/79/80 in batch 2 also compiled, using their exact specified DFA arrays and independently regenerated sparse fixed points.

Reusable previous source proof artifacts: producer run 46153814806, nonempty shards 0,1,3,4,5,6 (artifact IDs 15266957402,15266563219,15266873072,15266603151,15267551887,15267528284). Every shared identity and object hash matched within the downloaded shards. Shared checker dependencies from accepted 0RD run 45921443774 artifact 15164532584. Locally emitted the exact tree construction from the repository generator (240-node local chunks, 5000-node source shards), using FAR witnesses from spec and all seven BiDFA batches. All 24 root shards, root composition and `Raw43E0LFData.lean` compiled successfully. Final axiom audit:
```
'BB6.Agent25Raw43E0LF.all43child' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This is a local source-checked child bound. The hosted workflow artifact still needs to be generated for authenticated parent composition. Use existing repair pin `{"shard_run_id":46153814806,"shard_revision":"e1c85b137b9f65312a308f00599388f7518ab687","repair_indices":[2]}` with current macro-routing generator. Do not rerun six good batches or claim global frontier removal from a local child gate alone. E1LF and B0LE remain to finish. No change to Canonical38 until full Raw43 parent is authenticated.
