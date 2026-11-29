# Canonical37 after Raw47: source-accepted conditional maximality reduction

**Status: original-source Lean source gate accepted in CI run [46246553619](https://github.com/FlareZ123/bb6/actions/runs/46246553619). BB(6) is not solved.**

## Theorem and scope

The accepted Raw39→Raw112 lineage gives a fixed-score Canonical38 maximality theorem with 38 residual Cover hypotheses. Let (p_{47}) be the seven-hole parent

`1RB---_1RC---_0RD---_1LD0RC_------_------`.

Its complete parent Cover is source accepted at weighted bound **143,977** in [run 46068688341](https://github.com/FlareZ123/bb6/actions/runs/46068688341). The integrated original-source theorem in
[`Raw47Canonical37AfterRaw112.lean`](../im-results/agent29-raw47-after-raw112/Raw47Canonical37AfterRaw112.lean)
proves that (p_{47}) occurs exactly once in the accepted Canonical38 roster and removes it, leaving a roster of **37** residual Covers.

The successful source gate also checks the exact parent-literal agreement `literal_eq_accepted_parent`, the imported parent theorem `p47_source_cover`, and the exact roster cardinality `count37`. The accepted theorem
`BB6.Agent29Raw47AfterRaw112.sound_integrated`
gives the global fixed-score disjunction at 6,766,859 with those 37 residual parents. Its companion
`BB6.Agent29Raw47AfterRaw112.exact_at_champion_score`
proves `BB6.Coverage.ExactBB6 (BB6ChampionArithmetic.proposedTM63Moves + 7)` assuming `Cover (WeightedBound (BB6ChampionArithmetic.proposedTM63Moves + 7)) e.2` for every `e ∈ roster37`. The exact attained champion score is the recursive integer `proposedTM63Moves + 7`, as established in [the champion attainment result](2026-11-24-champion-exact-attainment.md). **6,766,859 is the weighted reduction threshold for the already classified complement, not the champion score.** The 37 Covers at the champion score remain open, so no unconditional exact BB(6) value is claimed.

## Proof chain

1. [Canonical38 after Raw112](2026-11-28-canonical38-raw112-after-raw39-source-accepted.md) is source accepted in [run 46150267242](https://github.com/FlareZ123/bb6/actions/runs/46150267242), following the accepted Raw39 parent Cover. It leaves 38 residual parents.
2. The complete Raw47 parent Cover at 143,977 is accepted in run 46068688341.
3. The Raw47 producer environment uses a 13-family `SweepData` object while the Raw112 Canonical38 base uses the 10-family object. The accepted run uses the pinned conservative-extension transport in
   [`sweep_extension_link.py`](../im-results/agent25-raw43/sweep_extension_link.py)
   rather than replaying the large common import DAG. The old object hash is
   `44d38be4c8eb842f03159932301c6c7b0c990d936a5673ba8c5874a31244e655`;
   the new object hash is
   `31d80edeb0bb7cec3eae0324349dc25da29adfaa9e32f8576223912dd45976e9`.
   The checker requires exact preservation of old kernel declarations, exact kernel-data agreement for other shared modules, and disjointness of new names from the project and Lean standard library. Its method and declaration inventory are documented in
   [the SweepData extension experiment](../im-results/agent25-raw43/sweepdata-extension-experiment.md).
4. Run 46246553619 source-accepts the conditional complement and the complete Raw47 integration in Lean 4.36.0-rc2. The audited theorem profiles use only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction and packaging status

The workflow run uploaded evidence artifact
[15305570471](https://github.com/FlareZ123/bb6/actions/runs/46246553619/artifacts/15305570471), digest
`4e6009e63cfe894a1893a78e8c10aebdcc3dc1fc0cd2d467dae1a6fc92e7b4bb`
under the name `canonical38-raw39-raw112-accepted-delta`. The source-acceptance step succeeded. The separate dependency-closed `canonical37-kernel-closure` upload did **not** occur: the export step's import-root discovery searched only under the original `canonical` directory, while the conservative-extension transport places the accepted root in its overlay. The workflow export path is being corrected and must be rerun before the Raw42 consumer can use a packaged Canonical37 closure. This packaging gap does not change the successful original-source theorem check, but it is a real reproducibility handoff still to finish.

The remaining roster is defined in
[`Raw47Canonical37ConditionalAfterRaw112.lean`](../im-results/agent29-raw47-after-raw112/Raw47Canonical37ConditionalAfterRaw112.lean).
