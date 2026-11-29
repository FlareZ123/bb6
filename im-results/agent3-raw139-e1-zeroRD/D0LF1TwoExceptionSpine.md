# Raw139 D1=0LE/E1=0RD/D0=1LF: complete six-hole Cover

## Established result

The exact table `[7,24,11,24,14,24,22,16,24,13,24,24]` has an unconditional original-source Cover at `2^32768` and at the attained champion score `proposedTM63Moves+7`. Both `BB6.Agent3D0LF1Aggregate.parent_cover` and `parent_champion_cover` compiled locally in Lean 4.36.0-rc2 and have exactly the standard three-axiom profile. See the [complete result and source receipts](../../results/2026-11-29-raw139-e1rd-d0lf-complete-cover-agent3.md).

All 206 ordinary obligations are accepted in 16 shards (run [46191524626](https://github.com/FlareZ123/bb6/actions/runs/46191524626)). The exact exceptional leaves 2265 and F067/3506 are both source accepted; F067's hosted producer [46253437686](https://github.com/FlareZ123/bb6/actions/runs/46253437686) succeeded, artifact 15307326767. The final aggregate was repaired to use 206 individual checker-identity proofs and a balanced finite-interval theorem. It compiled in 16.91 seconds after the prior monolithic aggregate stalled for 53 minutes. The source is tracked in [Raw139D0LF1Aggregate.lean](Raw139D0LF1Aggregate.lean).

## Structural partition

The two exceptional paths through the exact cutoff-100 first-query tree are:

| Leaf | Path in write/direction/state order | Proof |
|---|---|---|
| 2265 | [12,6,5,3,20] | Exact 228-digit E0 first query, original-source Cover |
| 3506 | [13,18,8,3,0] | [F067 exact tower trajectory](F067RayPort.md), 8,511-digit count and weighted Cover |

The two five-node paths share only the root, so their union contains nine split nodes. The 24 ordinary transition alternatives at each node contribute exactly `9*23-1 = 206` disjoint sibling regions; each split also has the explicit original-checker halt alternative. All 4,873 other open leaves occur within these ordinary regions. The original cutoff-100 replay has 31,277 split nodes, 542,177 cyclic leaves, 146,564 last-missing-instruction leaves and 25,756 FAR leaves; the ordinary open recipes consist of 4,482 block/automaton, 378 final-query, eight one-split graft and five cycle recipes. The replay is an untrusted certificate generator; the original Lean proof establishes coverage.

The 206 region-table identities and chosen audit identities are individually definitional; the checker equality `packedPrefixCheck_eq` transports each independently certified `hR<i>`. The balanced interval lemmas cover every `Fin 206` index. The conditional spine consumes those and the F067 Cover; the original soundness theorem and champion comparison complete the unconditional Cover.

## Reproduction and consumption

Use the existing manual dispatcher mode `aggregate_resume` to reuse the interrupted aggregate's authenticated checkpoint rather than reconstruct the entire census and all 16 shards. [resume-d0lf1-aggregate.py](resume-d0lf1-aggregate.py) pins the merged object manifest and separate 80-module source bundle, reuses 1,593 dependency-closed modules, freshly compiles 22 spine-only modules and the exact tracked root, and exports a complete manifest. The local compile followed this same dependency strategy. Hosted export is a separate packaging gate; the local kernel acceptance is already complete.

The exact proof and artifact IDs are in the linked result. The earlier runner-shutdown and monolithic-proof history is preserved in the [previous dossier revision](https://github.com/FlareZ123/bb6/blob/49f9b6a0a06e3d1c4caae74d8d6d5a4814bfd827/im-results/agent3-raw139-e1-zeroRD/D0LF1TwoExceptionSpine.md).

## Scope

This is one six-hole branch, not the full Raw139 parent or a Canonical37 decrement. Agent14's distinct D0=1LF table `[7,24,11,24,14,24,22,16,12,11,24,24]` is not interchangeable. Next use an exact first-query parent join to consume this branch with its actual siblings; do not remove a global hypothesis on the strength of this child alone.
