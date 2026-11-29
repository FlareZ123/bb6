# Raw0 F1=0LE: every hard leaf kernel-checked, composition in progress

Exact table `1RB0RC_0LA---_1LD---_1LE---_1RF---_---0LE`. The deterministic tree has 35,185 nodes: 1,466 splits, 26,636 side cycles, 6,433 final-hole queries, 650 difficult leaves. NGram (633) and block-stack (15) invariants cover 648; all 648 finite safe theorems compiled locally on Lean 4.36.0-rc2. The remaining two are now exact parametric proofs (below). All hard leaves solved. **Do not claim the full five-hole bound until F1LE.closed compiles.** Lower cut assembly was running at this checkpoint.

## Two related binary counters

- ID 431 `1RB0RC_0LA---_1LD1RD_1LE1RA_1RF0LE_1LD0LE`: replace the F-return state with E in the checked F1LF140 proof, and use the exact new table. All macro timings and endpoints are unchanged. Generated F1LE431.lean SHA256 8ff95848229bce1a8f768d3d302d1290bad5cc8f57cd948045dce65ab3ce79ac. `BB6.Agent34F344F1.LE431.never` checked, only [propext, Quot.sound].
- ID 410 `1RB0RC_0LA---_1LD1RD_1LE1RA_1RF0LE_0RC0LE`: the same trajectories at block endpoints, with F0,D1,A1 compressed into a single F0 step when E0 has entered F on a blank. F1LE410.lean establishes a positive-block simulation for any live old configuration outside state F, by exhaustive symbolic cases on state, scanned bit, and head-neighbor bit. This avoids the need to separately derive all compressed counter timings. `BB6.Agent34F344F1.LE410.never` checked, only [propext, Quot.sound]. SHA256 6fa8a18e5c53614e2f1fbabcbbd90bc86b64787570b7ca507c5259cbe8554d76.

## Exact reconstruction

Use dependencies and tools pinned in ../agent34-f344-f0/README.md and ../agent34-f344-e1/README.md. Run `python build.py generated data tools`, generating the two exact direct counter sources, all finite certificates, and all 139 cut/proof modules. It checks input and output SHA256 hashes. Compile F0CutBase and its E1 dependencies, then F1LE431, F1LE410, then the F1LEorder.txt modules in order (44 level-0 certificate modules, 82 lower cuts, 12 intermediate cuts, and root; F1LElevels.json allows parallelization by level, with no more than two workers in 5.8GB). Target theorem `BB6.Agent34F344F1.LE.F1LE.closed` is a WeightedBound 7014 over the exact F1=0LE table. Exact root source SHA256 1520c1632d555101b5f5f4241c18da4ceef921296e9982ea8fe41e4cad6f6b06. All hard-leaf source acceptance is local against the source-accepted Raw133 closure; independent full CI and global roster integration remain pending.

## Final lease checkpoint (2026-11-29 16:43:14 UTC)

All 44 certificate modules (648 finite theorems), both direct counter proofs, and all 82 level-1 cut modules have passed local Lean kernel checking. The 12 level-2 modules and final root remain unchecked; orderly release at the measured 70-minute threshold stopped the local compiler. Reconstruct from the pinned build script, compile in dependency order, and check the final root theorem. F1-census.md preserves all 23 sibling discovery counts for future branch prioritization. No further machine search is necessary for 0LE.
