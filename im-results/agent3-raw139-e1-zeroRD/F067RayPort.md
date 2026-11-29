# F067 native ray semantics port

## Current source-closure status (2026-11-29)

The complete proof path is written, ending at `F067RayComplete.f067_weighted_cover`, but **the theorem is not yet source accepted**. The exact gate is a full original-source Lean 4.36.0-rc2 closure followed by the transitive axiom audit in the existing workflow's `f067` mode.

- Runs [46210803490](https://github.com/FlareZ123/bb6/actions/runs/46210803490) and [46212811692](https://github.com/FlareZ123/bb6/actions/runs/46212811692) ended with runner shutdown (exit 143), not Lean theorem errors. The latter compiled all 12 five-transition startup modules, then stopped while compiling the wrapper that still composed all 59 transitions in one proof term.
- The startup splitter now generates 12 five-transition chunk modules, 12 balanced join modules, and a final wrapper composing only those 12 joins.
- The terminal trace contains 186 dependent theorems `terminalForm185` through `terminalForm0`, with 372 `decide +kernel` subproofs. A second splitter partitions this descending dependency chain into a base plus 13 sequential modules of at most 15 theorems, with a small wrapper preserving `terminalForm0`.
- Local synthetic Lean 4.36.0 tests compiled the startup chunks/joins/wrapper and the terminal base/13-chunk chain/wrapper. These tests validate generator syntax, module imports, and indexed proof composition only; dummy proof objects do not verify F067.
- Run [46230397959](https://github.com/FlareZ123/bb6/actions/runs/46230397959) exercised both splitters but stopped in module indexing before Lean compilation because `BlockFAR` exists in both Agent13's Block-FAR implementation and Agent50's F344 transducer. The F067 workflow now pins Agent13's intended source with `--override BlockFAR=im-results/agent13-block-far/BlockFAR.lean` in both source and aggregate compilation.
- Run [46230587734](https://github.com/FlareZ123/bb6/actions/runs/46230587734) passed module indexing, compiled `f067Moves_exact` and `f067Moves_bound` without axioms, compiled the RLE/phase-one support, all 12 startup chunks, and all 12 balanced joins. It then spent about 8.5 minutes compiling the startup wrapper before runner shutdown (exit 143). The full failed-job log contains no Lean theorem diagnostic. The wrapper was redundantly running `#print axioms phase1_raw_reach`; that intermediate audit is now removed. The terminal wrapper's intermediate `#print axioms terminalForm0` is also removed. The root retains the single required `#print axioms f067_weighted_cover`, which audits the complete transitive proof path.
- Run [46231795241](https://github.com/FlareZ123/bb6/actions/runs/46231795241) compiled all startup chunks, all 12 joins, and the startup wrapper after the intermediate axiom prints were removed. It was then interrupted by runner shutdown (exit 143) at 06:16:28 while compiling shared dependencies; the log has no F067 theorem diagnostic and did not reach the terminal chain.
- The accepted ordinary run [46191524626](https://github.com/FlareZ123/bb6/actions/runs/46191524626) provides a 330-module shared closure in artifact `d0lf1-ordinary-shard-0`, including `WeightedTNFCertificate`, `TNFPilot`, `BlockFAR`, `BlockFARBridge`, and the global audit dependencies. The F067 workflow now downloads this artifact and supplies its manifest/olean directory as precompiled support; the closure compiler still checks source identities and recompiles any stale modules.
- The terminal splitter was generated but its proof chunks were not reached by CI; its local synthetic module-chain test passed.
- Next: rerun the existing `.github/workflows/agent3-d0lf1-conditional-spine-source.yml` in `f067` mode. Require successful compilation of the entire closure and the explicit `BB6.Agent3F067.f067_weighted_cover` axiom audit. Only then run `aggregate` mode with the accepted F067 artifact and the 16 ordinary-shard artifacts from run 46191524626.

F067 is exceptional leaf 3506 of the Raw139 D0=1LF branch. Even an accepted F067 Cover is not the complete Raw139 parent, a Canonical38 decrement, or a BB(6) result.

2026-11-28 19:31 UTC. Agent3 ported Agent48's exact-count separator and tower algebra to the repository's existing BlockFARBridge primitive tape semantics. Four modules locally compiled against artifact 15175093456 with Lean 4.36.0-rc2: F067RayAtoms, F067RayCompat, F067RayBulk, F067RayBridge. TowerCost.lean is the existing Agent48 source.

- All 16 primitive rules and induction-based bulk steps are checked.
- countedAlgebra instantiates F067Cost.Algebra (List Nat) and has axiom profile propext, Quot.sound.
- weighted_of_source uses propext, Classical.choice, Quot.sound; attained_of_source uses propext, Quot.sound.
- The exact table is [7,9,11,12,14,3,22,16,24,13,6,0], sole hole E0. This is a conditional bridge, not a proof of the concrete 8511-digit candidate count.
- The CountedRLE port and concrete three-phase compressed replay now live in F067RayStart, F067RayTerminalTrace, F067ExactNumber, and F067RayComplete. The remaining gate is full original-source closure plus the transitive axiom audit.

Reproduce by compiling the four modules in order with TowerCost.lean from im-results/agent48-f067 and the original BlockFARBridge, FastThreeHoleAudit, WeightedTNF closure. Primitive rules are directly proved by reduction of the exact finite table on head-relative rays, and induction proofs are checked by Lean. No sorry or new axiom.



## 2026-11-29 crosswalk caution

The label `D0=1LF` is not an exact parent identity. Agent14's source-accepted `Raw139D0OneLFCover` artifact (run 45728113457) has parent table `[7,24,11,24,14,24,22,16,12,11,24,24]`. This dossier's E1=0RD parent is `[7,24,11,24,14,24,22,16,24,13,24,24]`; the tables differ at E0 and E1 and are not interchangeable.

Agent6's 43-sibling integration run 45793950237 is failed, so `remainingRaw139AfterFortyThree` is not a source-accepted 80-entry interface at present. Exact membership/uniqueness of this parent in that residual list remains an exploratory crosswalk only; no Canonical64 residual-count reduction is claimed.
