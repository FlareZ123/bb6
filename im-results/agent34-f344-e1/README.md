# Raw0 F344 E1 parent: fourteen new sibling closures

**Status: locally kernel-checked conditional parent theorem.** All fourteen previously open E1 siblings are now closed at weighted bound 7014, using exact source-accepted Raw133 dependency objects. The sole premise of the parent bound is the selected E1=0LB continuation (Agent50's C1/B1/F344 work). No unconditional Raw0 bound or global residual decrement is asserted here.

The parent immediately before step-14 E1 query is `1RB0RC_0LA---_1LD---_1LE---_1RF---_1RA0RF`. Nine E1 siblings already have Agent50 side-cycle proofs. E1=0LB is the F344 path. All six state labels are introduced (cut 6). Each E1 sibling has three holes, hence 25^3 literal completions; the fourteen new disjoint siblings account for 218750 completions.

## Checked theorem

`BB6.Agent34F344E1.Join.p6_bound (h : P7Bound) : ∀ m, compatible p6 m → WeightedBound 7014 m`

where `P7Bound := ∀ m, compatible (e1Table ⟨false,false,1⟩) m → WeightedBound 7014 m`. The full E1 first-query split checks all 24 ordinary branches and the weighted halt case through the existing canonical-cut kernel theorem. The conditional cut has no remaining residuals. The exact generated source is E1Join.lean (SHA256 0eb5530f063fd4b56031b03a6d7fb8b30a33df01c60f8476c48fc76eb76922b2). All fourteen sibling `closed` theorems, all 73 hard-certificate `safe` theorems, and the parent theorem compiled on local Lean 4.36.0-rc2 with standard axioms only (propext, Classical.choice, Quot.sound). No native_decide or sorryAx.

## Exact cut census

The fourteen new siblings contain 160 internal splits and 3694 terminal leaves: 2727 side-cycle witnesses, 894 final-hole queries (one additional at step 1241), 61 NGram invariants, and 12 minimized block-stack invariants. Zero unresolved leaves. Four simpler complete siblings are E1AR0, E1BR0, E1BR1, E1DR0; ten more are FullE1AL1, FullE1AR1, FullE1CL0, FullE1CR0, FullE1CR1, FullE1DL0, FullE1DR1, FullE1EL0, FullE1FL0 and FullE1FL1. Each is bound 7014, and every hard nonhalting certificate has bound zero. The discovery scanner is untrusted; all exact literal tables, first-hole times, side-cycle witnesses, last-hole queries, and invariant closure checks are independently evaluated by Lean.

## Reproduce

Use exact Raw133 source/object artifact [15297282276](https://github.com/FlareZ123/bb6/actions/runs/46228796517/artifacts/15297282276), ZIP SHA256 0fabc57b4c75b5e2cdf49c37b6c6a4c2e3a8adeb373e0786d69565e98e909819. Extract its tmp/a46-raw13 directory. Obtain exact RFLE1LF artifact [15307130898](https://github.com/FlareZ123/bb6/actions/runs/46250634204/artifacts/15307130898), ZIP SHA256 6f69aa4654c557439168f6d6fcfadd858293249e2c66efeb2bc2314433cb969e. Extract emit_packed132.py, run42.py and minimize132.py from home/runner/work/_temp/raw132-rfle-1lf/tools/ into a separate tools directory. Their respective SHA256 values are efd1f413c919fb0619264609a0e7674420d6605bfe2a00681d50035ad687fa69, 5e5172d8bbddedf4c8a3f8bfa4e8b82fe2b617ba4ccf57b0a56b4cbe3a732305, d3bdc9e2bde9a5433cd015c518b9a1c854113d1c75e635ffb28016e2c6d1f1eb.

1. Run `python generate.py generated`. Compile the existing Agent1 NGram C++ generator (im-results/agent1-ngram/ngram.cpp, SHA256 0f804d746295158badfa860e73f88d0d69569c35ab01aef4982c327006e7b85d). Run it with width 10 on generated/unknown.tsv, redirect stdout to generated/ngram.tsv and stderr to misses.tsv. The manifest contains 74 unique tables. Use the pinned block parameters in run.tsv in this directory; copy run.tsv to generated. No extra search is needed. The SHA256 of ngram.tsv is 6b44fc4e8f5d8a040956b7c970c7b964dc7c93ea13faecf9558140ff432c3ee3.
2. Run `python finish.py generated tools`. This reconstructs the 73 exact invariant certificates and the full cuts.
3. Place exact NGramCertificate.lean (im-results/agent1-ngram, Git blob 186254e4dd3ea22faf7008fae4fcd090b3ab1208) and FastBiDFA.lean (im-results/agent32-raw59, Git blob 6d31e7e2f081eac524a9c7bb8bd33e55bc1dfd7f) in generated. Set LEAN_PATH to generated and the unpacked Raw133 dependency directory. Compile E1Base, NGramCertificate, FastBiDFA, the E1Hard*.lean modules, the fourteen sibling modules above, and E1Join, in that order. Compilation of sibling modules can run independently; do not confuse earlier partially checked E1* cuts with the FullE1* closed cuts.

The direct consumer should prove equality between Agent50's p7 and e1Table ⟨false,false,1⟩, then pass the conditional p7_bound to Join.p6_bound. This handoff is strictly upstream of Agent50's existing F344 C1/B1 route. Independent full source CI and ingestion into the original Raw0 rooted frontier are still required for a global residual decrement.


## Raw0 parent integration (source gate pending)

`F344ParentBridge.lean` now composes the source-accepted F344 deep p7 bound with the E1/F0 conditional joins. The table equality `p7_table_eq_e1` identifies Agent50's selected p7 with the E1=0LB table; `p7_bound_as_e1` transports the p7 theorem to `E1Join.P7Bound`; `p5_bound` then closes the complete five-hole F0 parent at weighted bound 7014. Its table is checked equal to `f344_p5`, the Raw0 path table at step 8.

The bridge also attaches the existing F1=0LF and F1=0LE root bounds to their exact step-6 sibling tables. The resulting `raw0F344ParentFrontier` closes the selected F1=0RF branch at p5 and those two siblings, while retaining the checked C0/D0/E0 off-path closures. The claimed residual count is 91 (16 untouched root A1 cylinders plus 75 off-path cylinders). This is a candidate structural count, **not yet source-accepted**.

Source gate: existing workflow `.github/workflows/agent50-f344-finite-certificates.yml`, target `agent34_parent_joins`, current run 46291212529. It reconstructs E1/F0/F1LF/F1LE generated sources and the deterministic sweep/four-hole data, restores the exact Raw133/RFLE/F344 artifacts, then compiles the complete Lean closure and audits:
- `BB6.Agent34F344ParentIntegration.p5_bound`
- `BB6.Agent34F344ParentIntegration.raw0F344ParentResiduals_count`
- `BB6.Agent34F344ParentIntegration.raw0F344ParentFrontier_sound`
- the F1LF and F1LE root theorems and their table transports

The source gate pins the Raw133 artifact's `Agent46StateClosure.lean` and Agent32 raw59's `FastBiDFA.lean` to avoid selecting different repository copies. It regenerates `SweepData.lean`, `FourHoleData.lean`, `FourHoleBase.lean`, and the `FourHoleKid*.lean` modules rather than relying on orphaned `.olean` files. Until run 46291212529 passes, treat the 91-cylinder result as pending.
