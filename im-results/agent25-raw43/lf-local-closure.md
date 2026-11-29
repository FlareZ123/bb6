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

This is a local source-checked child bound. The hosted workflow artifact still needs to be generated for authenticated parent composition. Use existing repair pin `{"shard_run_id":46153814806,"shard_revision":"e1c85b137b9f65312a308f00599388f7518ab687","repair_indices":[2]}` with current macro-routing generator. Do not rerun six good batches or claim global frontier removal from a local child gate alone. B0LE remains to finish. No change to Canonical38 until full Raw43 parent is authenticated.

# E1=1LF second five-hole child: exact local closure

```lean
BB6.Agent25Raw43E1LF.all43child :
  ∀ m, compatible p43child m → WeightedBound 433 m
```

Table `1RB---_1RC0RE_0RD---_1LD0RB_---1LF_------`. All 25^5 = 9,765,625 completions are covered. Exact tree: 28,774 cycles, 6,075 last queries, 1,536 splits, 480 residuals; 426 FAR, 52 BiDFA/direct-growth, 2 additional growth. Discovery physical masses 8,713,150 cycle, 972,675 finite query, 79,800 residual; max final query 427.

Source `spec_1lf.json` blob 23e37f4eeec1aa69dc18ed51067773ce5af329ec. Regenerated tree SHA256 b31a59a3f5efc511d8499ef0fc9cb77926b268b2b5d6365d1208c60eb4820ccb, open list 7333e5fc8c789b5ed5cf1bd296226af088ea6b9d5071e7d6052e8a4e7ebe357a. Exact original M276 macro blob b631facd60b1c721d56ceb9d9b7f75034d8bda7c compiled, proving 108n+187 move growth with only propext/Quot.sound. Exact LF1Growth blob af0f7129ace1b24f31f7f28006a3ad1cbeb64992 compiled for M71 and M82, using RD1Growth blob 3d573561d75f173470f64c44d684062709ca75ee. All companion leaves M292/301/302/305/312 of missing batch 6 compiled. Reused accepted producer 46153818408 shards 0,1,2,3,4,5,7,8, artifact IDs 15267076247,15267480301,15267227052,15266658466,15266908367,15267082423,15267626371,15267627347. All 24 root shards, root composition and final Data module successfully compiled locally on the same Lean binary as above.

```
'BB6.Agent25Raw43E1LF.all43child' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hosted acceptance requires the existing repair pin `{"shard_run_id":46153818408,"shard_revision":"412ca264aecc107ae3c27b05a2027f7e6a0f364a","repair_indices":[6]}`. Both LF child bounds are now locally proved and only artifact transport/hosted producer gates remain. B0LE's E1LA and E1RA gates remain separate problems. No global frontier deletion yet.

# B0LE E0=1RA exact local source closure

```lean
BB6.Agent25Raw43B0LE_E1RA.all43child :
  ∀ m, compatible p43child m → WeightedBound 386 m
```

Table `1RB---_1RC0LE_0RD---_1LD0RB_1RA---_------`. Distinct from the two LF cylinders; covers another 9,765,625 raw completions. Exact partition: 14,764 cycles, 4,174 final-query leaves, 847 splits, 544 residuals; 444 FAR witnesses and 100 BiDFA/direct growth proofs. Physical masses: 8,980,900 cycle, 730,925 bounded query, 53,800 residual; max query 380. Current spec blob f3899af0dba8feed95c25745a2c37030ae2184fe; regenerated open list SHA256 04d8ce028574d2fb990784ea04bf145cfb1096a192d20b64967e07a259f4c93c, tree 9be64ff743a070e72f12ec6684d2db294198ef34fcb673e7eac09aa76be22a96.

The exact original M454 direct periodic proof (Agent38, blob 5a7a85d8f6a71ed612eaaefa7058c0721284f2ac) compiled, with growth cost 88n+756 after 1935-step blank entry. Missing batch 14 M454/455/458/461/463/464 compiled with existing FastBiDFA checker, M454 macro replacing the 4252-state certificate. The other 16 batches from producer 46153893758 were verified by source/object hashes and common module identities. Rebuilt 51 tree modules (base, 48 proper descendant shards, root and Data) with 240-node local chunks/5000-node source shards. All compiled. Final audit:

```
'BB6.Agent25Raw43B0LE_E1RA.all43child' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Hosted reusable producer is **46153893758**, revision 5567ccfc9e928a453db1794847b99f9d0483e2fc, repair index 14. The alternative run 46199588486 has no artifacts. Do not treat a local theorem as a hosted authenticated artifact.

## E1LA recursion-depth repair: residual 31

Added `Raw43B0LECycle31.lean` in commit 50ff2e8fa384797cdf0526de1db8298cc366d507 (blob 8ff8ec0e95107f37d43592e13057771850c55cf6). Exact local original-source check proves every completion of `1RB0LA_1RC0LE_0RD0RE_1LD0RB_1LA1RF_1RD---` never halts. Explicitly checks 26 zipper prefix segments (25×1000 + 134 steps), joins via `zrun_add`/ `join`, checks 57-step right-retained window at boundary 51 and translated tail equality (+3 head shift). Standard axiom audit only. The checker never has to reduce the 25134-step prefix in a single `decide` call. `prepare_b0le_bank.py` commit 6fb018807063e3ccc51735f7497ba492ee0e1582 consumes this as a growth/proven leaf rather than a raw cycle (no BiDFA batch renumbering). The original 25134-step cycle was previously discovered; new result is the smaller source proof and removal of the recursion-depth bottleneck.

The only unresolved B0LE source-gate child is E1LA. All other Raw43 mathematical branches have local or hosted proof closure, but the global canonical frontier is unchanged until accepted parent artifacts are integrated.
