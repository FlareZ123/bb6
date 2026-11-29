# Complete seven-hole Raw49 parent Cover at weighted bound 7,014

**Status:** The complete Raw49 parent Cover is accepted by original-source Lean CI. Its Canonical37 membership/consumption remains a separate pending source gate; no global roster decrement is claimed.

## Mathematical statement

The exact seven-hole partial machine is

`1RB---_1RC---_0RD---_1LD1RC_------_------`.

It has seven undefined transition entries, hence (25^7 = 6,103,515,625) compatible completions under the repository's 25-action transition convention. The complete parent theorem is generated as `BB6.Agent7Raw49Complete.cover`:

[
operatorname{Cover}(operatorname{WeightedBound}(7014), 	ext{Raw49 parent}).
]

The generated aggregate also proves `residual_count = 0`, `residual_empty`, `all_quotient`, and `all`; there is no remaining child obligation in this parent composition.

## Exact proof composition

The source-accepted [Progress95 refinement](../im-results/agent7-raw49/README.md) reduces the seven-hole parent to 95 exact residual child tables, each at weighted bound 7,014. The new [transfer source gate](../.github/workflows/agent7-raw49-transfer.yml) supplies all 95 child Covers and compiles the parent join.

The 95-child source gate completed successfully in [run 46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926), at source head `3258817fa41ac69bc21342a23eb832dd7ff2ea36`. The witnesses job, plan, all 19 independent child shards, and the final `join` job succeeded. The run uploaded:

- common witness artifact **15315447411** (`raw49-transfer-witnesses`, SHA-256 `54f76f88d3e53b839b5a8fbf227637fd7b6682943573df41d6f74c2335067410`);
- aggregate parent proof artifact **15317864175** (`raw49-transfer-aggregate`, SHA-256 `928ff75f3a945e44cb5ce607738cec0489aa07f76e71d08ff027d888010d1e1f`, 246,754 bytes).

The deterministic generator and proof checker are in [`build_transfer.py`](../im-results/agent7-raw49-transfer/build_transfer.py). The aggregate is generated from all 95 child artifact directories; its Lean source is included in the aggregate artifact. The checker enforces the standard axiom set `propext`, `Classical.choice`, and `Quot.sound`, and rejects `sorryAx` and `native_decide`. The successful join therefore source-checks the complete parent Cover, not merely the individual leaves.

The 56 children beyond the earlier Progress58 candidate bank contain 48,473 depth-six OPEN occurrences, exactly partitioned into 48,119 FAR, 269 sweep, 64 RLE, 16 block-RLE, four delayed last-hole checks, and one C80 counter/sweep leaf. The common witness artifact supplies the recovered sweep and automata proof sources; the 95 child shards cover the exact residual roster in both directions. See the [transfer dossier](../im-results/agent7-raw49-transfer/README.md) for the full partition and reproduction details.

## Global Canonical37 relevance

The Raw49 path-based membership proof is prepared in [`Raw49Canonical37Membership.lean`](../im-results/agent19-raw49-c80/Raw49Canonical37Membership.lean), and [`Raw49C80ParentLink.lean`](../im-results/agent19-raw49-c80/Raw49C80ParentLink.lean) combines that membership with the C80 parent-link theorem. These modules still require source-checking against the authenticated dependency-closed Canonical37 package; they are not covered by run 46273928926. The Canonical37 package producer is currently tracked separately, and Agent24/Agent40's plan is to consume Raw49 on Canonical35 after the Raw42+Raw43 37→35 edge.

The bound 7,014 is far below the global reduction threshold 6,766,859, so the local Cover is suitable for the next global parent-removal step once exact membership and unique roster removal are source accepted. Until then, Raw49 remains one of the global Cover obligations. This result does not establish a global upper bound or determine BB(6).
