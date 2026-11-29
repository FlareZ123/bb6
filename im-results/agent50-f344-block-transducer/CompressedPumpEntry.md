# Compressed final pump-entry route for F344

The 35,699,765 primitive transitions from the phase-3 pre-event to the translated pump admit a much smaller compositional witness than a single large fixed-width hierarchical bank. Exact finite computational result (not yet an original-source Lean proof): **636 controller macro intervals and 328 direct gaps**, covering the entire trajectory. Only 2,290,407 transitions (6.416%) are direct gaps. All 328 gaps reduce to **119 distinct power-of-two local summaries**, each at width at most 512; their total distinct primitive cost is 1,459,494. Because each gap's visited region is contained in its summary window, the exact same summary can be used with arbitrary exterior tape tails. This is an independent fallback route; it does not assert nonhalting before source composition.

The direct literal-table replay uses the phase-3 pre-event specified by `generate_pump_entry_input.py`. It reaches state B, head 4529 (relative displacement +2481), with 1407 nonblank cells and no nonblank cell to the right of the head. The 153-bit left pump window and implicit three right zero cells were checked separately. The macro/gap reconstruction checks the *entire* final tape against the primitive replay, including the arbitrary left tail that must be preserved for the pump theorem.

## Reproduce

From this directory:

```sh
python3 generate_pump_entry_input.py /tmp/pump.in /tmp/pump.json
g++ -O3 -std=c++17 suffix_frontier_scan.cpp -o /tmp/suffix_scan
/tmp/suffix_scan /tmp/pump.in /tmp/pump.end > /tmp/frontiers.tsv
python3 compress_suffix_gap.py /tmp/pump.in /tmp/frontiers.tsv /tmp/pump.end /tmp/compressed.json
```

The two added programs are generalized to any finite literal F344 input with the same controller frontier grammar. The plan maximizes covered steps within the enumerated positive intervals via weighted interval scheduling; it does not claim global optimality over all possible symbolic macros. The planner imports the existing exact block-call simulator and controller-prefix functions in `anchor_plan.py`. The gap verifier independently replays primitive transitions, tests the exact global start of every macro, substitutes its calculated output, and checks the complete independent final word. It records the power-of-two local entry/exit words, heads, states, cost, physical window base, and full global before/after configurations. The input was reconstructed locally from the literal published phase-3 word in `generate_pump_entry_input.py`; the scripts were tested with a local equivalent of the existing controller routines. The local exact counts are:

- 747 frontier views, 746 positive candidate intervals, 309 complete growth and 327 exceptional-prefix macros selected.
- 6,450 successful G calls across the selected macros.
- 328 positive direct gaps, 119 unique translated local summaries, maximum width 512, largest distinct gap 771,810 transitions.
- Exact hashes of standard-format input and endpoint: `f86a294e40ae772ace4d69e7c6f1b4de865969835aa90aa2fa3c5236bbe40737` and `ec592041996d4d863d76032a99cd7422c2464318c7f04492c7673a56e0b43937`. Frontier TSV SHA256 `ba60493b69b7c5efeb5a09ba18cd6e040a88809380d5e88363d20394cfdad1e2`.

## Shared hierarchical DAG

`merge_gap_banks.py` independently replays each of the 119 distinct local roots and interns exact `(width, entry, exit, cost)` summaries across gaps. It retains their transitive child closure and reports the bank-level root indices. The local check retained 39,722 nodes out of 71,688 separately generated nodes, with widths 1 through 512. The full 35,699,765-step fixed-window replay produced 636,948 nodes: the shared gap bank is 16.0 times smaller in node count. The DAG SHA256 is `cfa2537414f45d2058dae67f2f242f0207c8259709858121f8f3512614097d8d`, and roots JSON SHA256 is `9b099c8e458b4cf40cfa8807c9fff5a729678b0087dd246a32165eea41fdd010`.

```sh
g++ -O3 -std=c++17 hierarchical_replay.cpp -o /tmp/replay
python3 merge_gap_banks.py /tmp/compressed.json /tmp/replay /tmp/gaps.dag /tmp/roots.json
python3 gen_hier.py /tmp/gaps.dag . --tag SuffixGap --chunk 64 --group 8 --max-width 512
python3 gen_compressed_pump_entry.py /tmp/compressed.json /tmp/roots.json .
```

The final generator was locally exercised through all 328 exterior-tail instantiations (`--gaps-only`). It checks unchanged exterior cells and padded zipper equality computationally, then emits corresponding kernel-checkable statements. Full macro generation and Lean acceptance remain pending. The final proof root is `CompressedPumpEntryInterface.lean`; its theorem `compressed_pump_entry` starts at the exact original phase-3 event and ends in the arbitrary-tail pump family.

## Source proof destination

Generate the 636 mode-A/B or prefix certificates using the already source-accepted compressed-anchor macro mechanism (separate namespace to avoid the original AnchorMacro names). For the 119 gap summaries, replay each only on its small power-of-two word, merge identical authenticated child summaries into a common hierarchical bank, and instantiate `Good table n summary` with the exact unchanged exterior left and right tails for each occurrence. Join via `AnchorPadding.zeq_of_pad_eq` and `eqExec_compose`. The terminal target is the actual full zipper with `pumpWindow ++ entryTail` on the left, empty right; no empty-left-tail assumption. Compose with the existing four-phase suffix and the accepted translated pump. The existing monolithic suffix-source run 46254461948 remains an independent route; the compressed anchor run 46261458650 and bridges 46253883246/46253887056 already completed successfully. Do not re-run those accepted proof targets merely to produce another receipt.


### Further source compression, 2026-11-29 13:46 UTC

`gen_cropped_pump_macros.py` traces each of the 6,450 successful G calls, retaining the union of the visited blocks and one genuine lookahead block. It verifies the suffix is unchanged and generates the existing arbitrary-tail GPath certificate on the cropped prefix. The untouched suffix is then instantiated as a single exterior list. All 636 generated macros reproduced their exact full endpoints; the total local active prefixes contain 6,156 blocks (maximum 77) instead of 365,363 full input blocks. Generated source shrinks from 47,345,864 to 25,706,444 bytes. No new mathematical assumption: the existing finite_call proofs are universal in the tail, and the concrete endpoint padding checks are unchanged. The interval composition now uses 61 groups of at most 16 explicitly typed joins, followed by explicit group joins, instead of one huge inferred term. The full source acceptance remains pending; local compilation of the original and cropped macro modules is underway.


### Hybrid certificate: 94 intervals, 2026-11-29 13:57 UTC

Maximizing macro coverage was not the right optimization objective for actual source compilation. `hybrid_plan.py` retains only macro intervals of at least 10,000 transitions and merges consecutive literal work (up to 250,000 transitions, width capped at 512). Exact full endpoint reproduction is mandatory. The new plan has 67 macros and 27 literal gaps (16 distinct), with 2,549,592 literal transitions (7.14% of the total). The merged bank has 68,412 nodes, 141,753 references, and 7 width512 roots. For comparison: threshold 1000 -> 120 macros/67 gaps/60,022 nodes; 5000 -> 81/35/65,348; 20000 -> 47/23/72,628. Chosen threshold 10000 balances source elaboration cost and literal hierarchy size; no optimality claim.

`gen_segmented_level.py` generalizes the accepted first-bridge root splitting to multiple roots while preserving every original leaf lookup index. At width512, the hybrid bank has 92 checked segments in 23 modules (128 references per segment, 4 segments per module). The entire hybrid hierarchy (all 205 generated source modules, including segmented width512 root) passed the local Lean check at 13:57 UTC; the first two joined groups passed as well. The earlier 39,722-node gap bank itself also passed local Lean checking; its 636-macro composition was superseded for efficiency.

Reproduce the hybrid route after the full plan:
```
python hybrid_plan.py /tmp/pump.in /tmp/pump.end /tmp/compressed.json /tmp/hybrid.json
python merge_gap_banks.py /tmp/hybrid.json /tmp/replay /tmp/hybrid.dag /tmp/hybrid-roots.json
python gen_hier.py /tmp/hybrid.dag . --tag SuffixGap --chunk 64 --group 8 --max-width 256
python gen_segmented_level.py /tmp/hybrid.dag . --tag SuffixGap --width 512 --chunk 128 --group 4
python gen_compressed_pump_entry.py /tmp/hybrid.json /tmp/hybrid-roots.json .
```

The workflow target `compressed_suffix` (734b07ae, c61eabf3) now builds both smaller certificates plus the accepted phases, bridge1/2 and pump, then checks the complete exact frontier-to-pump theorem `F344Suffix.lean`. It emits the same `f344-frontier-suffix` artifact expected by `compressed_join`; the join restore whitelist includes all new modules. The new target does not change the original suffix_source route or Agent50's separate compressed_suffix_source. The original queued 46267056650 pump-only run was cancelled in favor of the dispatched full compressed_suffix target. Pending until the full Lean and graft audits succeed.


### Local source acceptance — 2026-11-29 14:00 UTC

**The complete 94-interval finite hybrid pump-entry theorem and its exact literal phase-3-to-pump interface are locally Lean-accepted.** All 67 retained macro certificates, the 205 hierarchy modules, all 27 gap occurrences in 4 modules, all 6 joined groups, the final raw theorem, and the literal endpoint composition passed. The literal endpoint test uses the exact finalBlocks definition extracted from the accepted Phase3Calls artifact 15306502691 and checks both padded zipper equalities via `zeq_of_pad_eq`. This is an independent source-checked finite execution proof from the phase-3 literal event, not an assumption that the full blank-start theorem has been accepted.

```
'BB6.Agent50HierBlock.HybridGap.bankGood512' depends on axioms: [propext, Classical.choice, Quot.sound]
'BB6.Agent50F344Finite.compressed_pump_entry_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'BB6.Agent50F344Finite.compressed_pump_entry_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Exact hybrid DAG SHA256 ac7dd0006518b7754bc0ae3a6f1fb4116d661e6bbee171d3ec13f087c61cef5e; roots JSON d801a3ced0958dcd46071b376cf905873369e9d11c9e0e5d479ff2eff6cb2d66. Local generated source SHA256 f32db7ebb21bd9305a5948561dc97ef1b779770a87843160ec9334b88d16833c (CompressedPumpEntryRoot), 55680096f0f1e2071e83127cb897d5933d5f50e1d0241bd0f9313a28f35f6c40 (CompressedPumpEntryLiteral). Local generator used namespace HybridGap, preserved original full-plan macro indices for reuse of already checked modules, and named groups HybridEntryJoin; the repository fresh generator uses SuffixGap and fresh indices. The exact mathematical interval/endpoints and DAG are the same. Five already accepted original uncropped macro objects and later cropped objects were available; the retained hybrid macro subset is entirely checked. The independent literal interface can be regenerated with `python gen_literal_pump_interface.py .` after standard source generation. Pinned Lean binary SHA256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00.

The actual `compressed_pump_entry` imports Phase3Calls (already source-accepted by earlier CI) rather than literal copying. Its original-source integration and the complete F344Suffix / blank anchor / Raw0 graft remain pending in run 46270153259 and subsequent compressed_join. No global residual count change is claimed.
