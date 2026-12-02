# Raw0 F344 E1 parent: fourteen new sibling closures

**Status: source-accepted unconditional p5 and 75-cylinder Raw0 rooted frontier at weighted bound 7014 (run 46314120339).** All fourteen previously open E1 siblings are now closed at weighted bound 7014, using exact source-accepted Raw133 dependency objects. The sole premise of the parent bound is the selected E1=0LB continuation (Agent50's C1/B1/F344 work). No unconditional Raw0 bound or global residual decrement is asserted here.

The parent immediately before step-14 E1 query is `1RB0RC_0LA---_1LD---_1LE---_1RF---_1RA0RF`. Nine E1 siblings already have Agent50 side-cycle proofs. E1=0LB is the F344 path. All six state labels are introduced (cut 6). Each E1 sibling has three holes, hence 25^3 literal completions; the fourteen new disjoint siblings account for 218750 completions.

## Checked theorem

`BB6.Agent34F344E1.Join.p6_bound (h : P7Bound) : ∀ m, compatible p6 m → WeightedBound 7014 m`

where `P7Bound := ∀ m, compatible (e1Table ⟨false,false,1⟩) m → WeightedBound 7014 m`. The full E1 first-query split checks all 24 ordinary branches and the weighted halt case through the existing canonical-cut kernel theorem. The conditional cut has no remaining residuals. The exact generated source is E1Join.lean (SHA256 0eb5530f063fd4b56031b03a6d7fb8b30a33df01c60f8476c48fc76eb76922b2). All fourteen sibling `closed` theorems, all 73 hard-certificate `safe` theorems, and the parent theorem compiled on local Lean 4.36.0-rc2 with standard axioms only (propext, Classical.choice, Quot.sound). The exact generated E1 source was subsequently compiled by run [46291212529](https://github.com/FlareZ123/bb6/actions/runs/46291212529), which stopped downstream in the rooted-frontier count; E1Join.p6_bound itself passed. No native_decide or sorryAx.

## Exact cut census

The fourteen new siblings contain 160 internal splits and 3694 terminal leaves: 2727 side-cycle witnesses, 894 final-hole queries (one additional at step 1241), 61 NGram invariants, and 12 minimized block-stack invariants. Zero unresolved leaves. Four simpler complete siblings are E1AR0, E1BR0, E1BR1, E1DR0; ten more are FullE1AL1, FullE1AR1, FullE1CL0, FullE1CR0, FullE1CR1, FullE1DL0, FullE1DR1, FullE1EL0, FullE1FL0 and FullE1FL1. Each is bound 7014, and every hard nonhalting certificate has bound zero. The discovery scanner is untrusted; all exact literal tables, first-hole times, side-cycle witnesses, last-hole queries, and invariant closure checks are independently evaluated by Lean.

## Reproduce

Use exact Raw133 source/object artifact [15297282276](https://github.com/FlareZ123/bb6/actions/runs/46228796517/artifacts/15297282276), ZIP SHA256 0fabc57b4c75b5e2cdf49c37b6c6a4c2e3a8adeb373e0786d69565e98e909819. Extract its tmp/a46-raw13 directory. Obtain exact RFLE1LF artifact [15307130898](https://github.com/FlareZ123/bb6/actions/runs/46250634204/artifacts/15307130898), ZIP SHA256 6f69aa4654c557439168f6d6fcfadd858293249e2c66efeb2bc2314433cb969e. Extract emit_packed132.py, run42.py and minimize132.py from home/runner/work/_temp/raw132-rfle-1lf/tools/ into a separate tools directory. Their respective SHA256 values are efd1f413c919fb0619264609a0e7674420d6605bfe2a00681d50035ad687fa69, 5e5172d8bbddedf4c8a3f8bfa4e8b82fe2b617ba4ccf57b0a56b4cbe3a732305, d3bdc9e2bde9a5433cd015c518b9a1c854113d1c75e635ffb28016e2c6d1f1eb.

1. Run `python generate.py generated`. Compile the existing Agent1 NGram C++ generator (im-results/agent1-ngram/ngram.cpp, SHA256 0f804d746295158badfa860e73f88d0d69569c35ab01aef4982c327006e7b85d). Run it with width 10 on generated/unknown.tsv, redirect stdout to generated/ngram.tsv and stderr to misses.tsv. The manifest contains 74 unique tables. Use the pinned block parameters in run.tsv in this directory; copy run.tsv to generated. No extra search is needed. The SHA256 of ngram.tsv is 6b44fc4e8f5d8a040956b7c970c7b964dc7c93ea13faecf9558140ff432c3ee3.
2. Run `python finish.py generated tools`. This reconstructs the 73 exact invariant certificates and the full cuts.
3. Place exact NGramCertificate.lean (im-results/agent1-ngram, Git blob 186254e4dd3ea22faf7008fae4fcd090b3ab1208) and FastBiDFA.lean (im-results/agent32-raw59, Git blob 6d31e7e2f081eac524a9c7bb8bd33e55bc1dfd7f) in generated. Set LEAN_PATH to generated and the unpacked Raw133 dependency directory. Compile E1Base, NGramCertificate, FastBiDFA, the E1Hard*.lean modules, the fourteen sibling modules above, and E1Join, in that order. Compilation of sibling modules can run independently; do not confuse earlier partially checked E1* cuts with the FullE1* closed cuts.

The direct consumer should prove equality between Agent50's p7 and e1Table ⟨false,false,1⟩, then pass the conditional p7_bound to Join.p6_bound. This handoff is strictly upstream of Agent50's existing F344 C1/B1 route. Independent full source CI and ingestion into the original Raw0 rooted frontier are still required for a global residual decrement.


## Raw0 parent integration (source accepted)

`F344ParentBridge.lean` composes the source-accepted F344 deep p7 bound with the E1/F0 conditional joins. The table equality `p7_table_eq_e1` identifies Agent50's selected p7 with the E1=0LB table; `p7_bound_as_e1` transports the p7 theorem to `E1Join.P7Bound`; `p5_bound` then closes the complete five-hole F0 parent at weighted bound 7014. Its table is checked equal to `f344_p5`, the Raw0 path table at step 8. The bridge also attaches the F1=0LF and F1=0LE root bounds to their exact step-6 sibling tables.

### Sixteen additional exact translated side cycles

`F344SideSiblings.lean` supplies sixteen new original partial-table checker certificates, disjoint from the earlier five C0, four D0, six E0 and two F1 sibling closures. For each witness the finite partial run exists through entry + period, all consulted heads stay in the specified half-line, and the retained tape at the endpoint is a translation of the entry tape in the retained direction. The sound side-cycle lemma iterates the checked recurrence for every total completion. These are finite witness data for universal nonhalting, not bounded-run heuristics; original-source Lean acceptance passed in run 46314120339.

| Query | Assignment | Entry | Period | Retained side | Boundary |
|---|---|---:|---:|---|---:|
| C0 | 0LB | 0 | 5 | left | 1 |
| C0 | 0RA | 0 | 4 | right | 0 |
| C0 | 0RB | 0 | 5 | right | 0 |
| C0 | 1LB | 0 | 5 | left | 1 |
| C0 | 1RA | 0 | 4 | right | 0 |
| C0 | 1RB | 1 | 3 | right | 0 |
| D0 | 0LA | 0 | 5 | left | 1 |
| D0 | 0LB | 0 | 6 | left | 1 |
| D0 | 0RA | 2 | 3 | right | 0 |
| D0 | 1LB | 0 | 6 | left | 1 |
| D0 | 1RA | 2 | 3 | right | 0 |
| E0 | 0LA | 0 | 6 | left | 1 |
| E0 | 0LB | 0 | 7 | left | 1 |
| E0 | 1LB | 0 | 7 | left | 1 |
| F1 | 0LA | 2 | 5 | left | 1 |
| F1 | 0RA | 2 | 5 | right | -1 |

the Raw0 path has three assigned rows before C0, four before D0, five before E0, and six before F1. Hence the respective children have 8, 7, 6 and 5 holes. The sixteen disjoint cylinders cover 6·25^8 + 5·25^7 + 3·25^6 + 2·25^5 = 946796875000 literal completions under the 25-choice row convention. The retained candidate Raw0 frontier has 16 untouched root A1 cylinders and 59 off-path cylinders (23−11 + 23−9 + 23−9 + 23−4), or **75** total, accepted by run 46314120339. This count does not include Agent50's further independent F1 closures. No global canonical decrement is asserted.

### Source acceptance

Run [46291212529](https://github.com/FlareZ123/bb6/actions/runs/46291212529) generated all E1/F0/F1LF/F1LE inputs and compiled E1Join, then failed at the older proof-dependent 200-count in F344RootedGraft. Agent39 supplied a structural count repair in [95a5d16c](https://github.com/FlareZ123/bb6/commit/95a5d16c4a55af2202f709c39d562389fd08be54), locally tested on a faithful model; original-source acceptance is still required. Reuse artifact 15322717631 where practical. The existing workflow `.github/workflows/agent50-f344-finite-certificates.yml` target `agent34_parent_joins` compiles the full dependency closure and audits the parent weighted bound and Raw0 frontier. The repaired original-source gate [46314120339](https://github.com/FlareZ123/bb6/actions/runs/46314120339) succeeded, including the p5 theorem, sixteen side siblings, 75-count and frontier soundness axiom audits. Exact artifact 15333365790, SHA256 836120b6c3fdfcd51356f57dfbf398a7403ab38ea7af33336d6ff1fdbeb7c123. It is the authenticated input to the six-child follow-up. No global decrement is asserted.
