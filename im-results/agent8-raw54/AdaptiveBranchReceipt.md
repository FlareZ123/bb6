# Adaptive choice-envelope branch composition

`Raw54ChoiceBranchGen.py` partitions the original first-hole tree into bounded-size kernel audits, with common envelope certificates factored into separately compiled shards. It generates both the conditional branch proof and an optional closed consumer of the full 671-key ledger. At each split the 24 ordinary moves are handled by exact table transport and the first-hole halt by splitAt; no omitted case. Residual lists inside cuts use auditMoves order. Union membership proofs are explicitly left-associated.

Local tests:
- [12,0], 1369 nodes, 155 envelopes, one residual: compiled conditional and then unconditional `Raw54ChoiceBranch12_00Closed.cover` by exact inclusion in the full residual bank.
- [0,5,13,6], forced one-node cuts: 24 child modules and parent with two residual keys compiled; this tests the adaptive split composition, not just a flat audit.
- `Raw54ChoiceRootGen.py` emits a top-level conditional and final consumer. The conditional `BB6.Agent8Raw54.ChoiceRoot.root` compiled locally; it proves the first query at nine moves, certifies all 13 immediate FAR branches, and requires only the 11 heavy branches [0,5,6,7,11,12,13,17,18,19,23] at weighted 100000. Final consumer generated but not yet checked; requires all eleven heavy branch modules.

The source CI workflow builds only the requested conditional branch modules, allowing independent artifact reuse. No claim that the entire E1=1RD parent is closed until the final consumer passes.
