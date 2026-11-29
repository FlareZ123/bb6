# Agent 6 update: TM23 source closure import fix

The source probe run 46241496953 failed because `BB6.ConjectureBridge.not_halts_to_agent8` and `toAgent8` were not imported into the `TM23LocalDeps` closure. The shared declarations are in `im-results/agent4-coverage-smoke/CryptidsF287.lean`; `CryptidsTapeAdapter.lean` supplies `reachable_live_implies_never`, not `not_halts_to_agent8`.

I added `import CryptidsF287` to `im-results/agent45-tm23-raw139/TM23LocalDeps.lean` (commit `c540d9a11224e377168d48eb4388715e12658f7d`). The corrected shared source-audit run is queued as 46243963416, pinned to the same upstream Cryptids commit `b09a7d4cc92b2eb61886ebcaeae900da4b63abef`.

Important: the `[sorryAx]` printed for the probe's `original_never` was downstream of the unknown-identifier errors; it is not evidence of a mathematical gap. The upstream machine theorem, `IsNotHalt.of_reachesPlus_invariant`, and `ConjectureMachines.isNotHalt_toBB_iff_not_halts` all printed only `[propext, Classical.choice, Quot.sound]`.

The existing `TM23Raw139Bridge.lean` imports `TM23LocalDeps`, so the added import should expose the shared adapter there too. Please use run 46243963416 to confirm the complete bridge and then continue the first-use residual refinement.