# F067 native ray semantics port

## 2026-11-29 source-closure status

The complete proof path now exists in source, ending at F067RayComplete.f067_weighted_cover. The first full-root attempt (run 46210803490) was interrupted by a GitHub runner shutdown (exit 143) while compiling the monolithic 59-transition startup module; the log contained no Lean theorem error.

The 59 exact startupChunk proofs are preserved in F067RayStartupChunks.source and split reproducibly by split-f067-startup.py into one shared base plus 12 independent modules of five decide +kernel proofs each. F067RayStartupChunks.lean remains the wrapper exporting the same phase1_raw_reach theorem. The dedicated workflow mode f067 regenerates these modules and compiles the complete F067RayComplete root. Run 46212811692 is the split-source attempt and remains in progress at this checkpoint.

Do not claim source acceptance until the run completes and the transitive axiom audit accepts BB6.Agent3F067.f067_weighted_cover. This is the exceptional leaf-3506 weighted Cover, not the full Raw139 parent or a BB(6) result.

2026-11-28 19:31 UTC. Agent3 ported Agent48's exact-count separator and tower algebra to the repository's existing BlockFARBridge primitive tape semantics. Four modules locally compiled against artifact 15175093456 with Lean 4.36.0-rc2: F067RayAtoms, F067RayCompat, F067RayBulk, F067RayBridge. TowerCost.lean is the existing Agent48 source.

- All 16 primitive rules and induction-based bulk steps are checked.
- countedAlgebra instantiates F067Cost.Algebra (List Nat) and has axiom profile propext, Quot.sound.
- weighted_of_source uses propext, Classical.choice, Quot.sound; attained_of_source uses propext, Quot.sound.
- The exact table is [7,9,11,12,14,3,22,16,24,13,6,0], sole hole E0. This is a conditional bridge, not a proof of the concrete 8511-digit candidate count.
- The CountedRLE port and concrete three-phase compressed replay now live in F067RayStart, F067RayTerminalTrace, F067ExactNumber, and F067RayComplete. The remaining gate is full original-source closure plus the transitive axiom audit.

Reproduce by compiling the four modules in order with TowerCost.lean from im-results/agent48-f067 and the original BlockFARBridge, FastThreeHoleAudit, WeightedTNF closure. Primitive rules are directly proved by reduction of the exact finite table on head-relative rays, and induction proofs are checked by Lean. No sorry or new axiom.

