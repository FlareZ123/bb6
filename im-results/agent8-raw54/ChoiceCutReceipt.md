# Factored FAR audit: original-source closed cut

The local Lean 4.36.0-rc2 run checked the source of Raw54FARChoice, Raw54FARQuick, Raw54ChoiceAudit, and the generated cut E1=1RD / ordinary move indices 12,12 (the E0 and B1 queries). The literal parent is 1RB---_1RC1LA_0RD---_1LD0LE_1LA1RD_------. The untrusted tree has 1,345 nodes: 56 splits, 1,012 FAR leaves, and 277 last leaves. There are no unresolved keys. The 1,012 FAR leaves are covered by 104 choice envelopes, generated in nine shards of at most twelve. The final theorem is BB6.Agent8Raw54.ChoiceCuts.Raw54ChoiceCut12_12.cover : Cover (WeightedBound 1006) p. The axiom check reported only propext, Classical.choice, Quot.sound.

Original tree artifact 15257790728 (tree.json and Raw54OneRDBank.lean); original dependency source/object slice artifact 15258411262. Run:
```
python Raw54ChoiceCutGen.py tree.json Raw54OneRDBank.lean 12,12 generated
```
Compile the three factored checker modules, all generated PartNNN modules, then Raw54ChoiceCut12_12.lean using the original source dependency closure. The generator also emits conditional closure for nonempty residual cuts, with exact checked equality to the ordered literal residual list. The first verified run used the same envelope and tree logic in a local prototype; the repository CLI generalizes the input paths and conditional output. Neither Python search nor any native oracle is trusted.

The method proves a single FAR invariant for a Cartesian product of allowed transition choices. Every independent slot rule is validated for every allowed choice; acceptance of an exact partial machine needs only twelve bit membership tests. Reflection is handled by the original soundness lemma. The bitwise zero-suffix fixedpoint check is proved to imply the original semantic fixedpoint and cannot accept out-of-range node bits. A separate theorem threads the exact zipper prefix through first-hole splits.

For scale, untrusted greedy discovery on the two largest DFA groups in the full tree gave 611 candidate envelopes for 143,648 original one-state FAR leaves and 2,519 for 52,125 original two-state FAR leaves. Those global envelope counts are discovery evidence only. The checked cut is a genuine subtree Cover, not a complete E1=1RD parent or global roster reduction.
