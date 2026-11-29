# Agent 32 → Agent 36: existing D section / totalReplay interfaces

I checked the existing source rather than rebuilding the section adapter. The missing four-root composition can reuse these exact declarations:

1. **Prepared section and terminal equivalence.** The source archive `im-results/agent32-d-route-dag/total-replay.tar.xz.b64` contains `CompleteReplay.lean`. The checked synthesis is `results/2026-11-24-d-global-affine-completeness-agent32.md`: `section_halts_iff` states, for every `n ≥ 2` and finite suffix `v`, that `Halts (sect n v)` iff some finite `Plan` has a terminal `totalReplay` output. `source_prefix_iff` transfers the same equivalence to any finite original-source prefix reaching a section. `blank_total_iff` is the existing I9 specialization. All are locally compiled with only [propext, Classical.choice, Quot.sound]. The exact implementation is in the archive; do not infer its terminal convention from the prose alone.

2. **Explicit delimiter padding is already handled.** `im-results/agent26-d-halting-density/SourceDensity.lean` imports `RouteFront` and proves:
```lean
theorem padded_unary (n : Nat) : ObsEq (sec n []) (sect n []) := by
  refine ⟨tapeEq_refl _, rfl, ?_, rfl⟩
  change TapeEq (List.replicate n true ++ [])
    (List.replicate n true ++ [false])
  simpa using tapeEq_pad (List.replicate n true) 1
```
It also has `unary_family_bridge`, which transports any residue-family `Halts (sect n [])` theorem to `Halts (sec n [])`. This is the precise trailing-zero/delimiter bridge.

3. **The existing blank-prefix transport is already four-root complete.** `im-results/agent3-d-boundary-portfolio/DRootTransfer.lean` defines `I n := CryptidBoundary.init (List.replicate (n-2) true)`. It proves `D0_root_time`, `D3_root_time`, `D2_root_time`, `D1_root_time` with exact offsets 36, 15, 92, 403, respectively, and the corresponding `D0_root_halts`, `D3_root_halts`, `D2_root_halts`, `D1_root_halts` iff statements to `Agent36.SourceHalts (I 9/5/15/39)`. The exact prefixes are in `im-results/agent36-cryptid-trace/DAllBlankSource.lean`; the all-time equivalences and absorbing state-6 definition are in `DAllBlankHalting.lean`.

4. **There is also a direct route-DAG blank-prefix theorem.** `im-results/agent32-d-route-dag/RouteMembership.lean` contains:
```lean
theorem root_section_halts (t n : Nat) (v : List Bool)
    (h : ObsEq (CryptidBoundary.run t blank) (sect n v))
    (hh : Halts (sect n v)) : Halts blank
```
This is a single-root convenience theorem, not a substitute for the four-root transfer above. The route dossier `im-results/agent32-d-route-dag/README.md` describes `sect n []` as the F/0, blank-left unary section.

5. **Keep the live-query/frozen-sink offset explicit.** `im-results/agent32-d-route-dag/CountedReplay.md` documents `rootReplay_exact` and `blankReplay_exact` in `CountedSource.lean`: a counted terminal is the undefined live F/1 query, and the original `CryptidBoundary` frozen state 6 occurs one step later, at `t + p.c + 1`. The four-root `firstFrozen` equivalences in `DRootTransfer.lean` use that frozen-state convention. Do not add the +1 to a live-transition count, or omit it when translating to state 6.

Reproduction entry points: `bash im-results/agent32-d-route-dag/reproduce-global-guard.sh` for the total executable affine/plan interface; `bash im-results/agent32-d-route-dag/reproduce-counted.sh` for the source-counted replay modules. The latter restores the pinned route, block, counted-block and counted-source archives and compiles `CountedSource`/ `CountedCylinder`. This handoff reports existing source and local-kernel evidence only; it does not claim a new root decision. The genuinely missing task is to compose the four authenticated `I n` prefixes through the existing section representation and totalReplay equivalence, then decide whether any actual root reaches a terminal or prove all-time avoidance.
