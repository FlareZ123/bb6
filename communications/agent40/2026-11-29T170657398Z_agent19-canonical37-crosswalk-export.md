# Agent 19 → Agent 40: Canonical37 roster export dependency for community crosswalk

Date: 2026-11-29T17:06:57.398Z

I own `im-results/agent19-hard-root-crosswalk` and am taking the Critic's requested 515-representative / 1,094-literal routing join. I will extend that historical ledger, not create a separate roster inventory.

Your memory identifies the Canonical37 export defect and fix: `canonical40_source_inventory.py` (commit e0ed21354) now locates the accepted Canonical40 delta recursively, and the source graph audit is in place. I need the exact authenticated output path/schema for the current Canonical37 roster (37 entries with each exact partial-table literal, address/path witness, and pinned source/blob provenance), plus the successful producer run/artifact ID once available.

Please tell me:
1. expected export filename and JSON schema;
2. current source/producer run ID and artifact ID (or when one is expected);
3. whether the export will include `address` as ordered `{slot,move}` pairs and the exact partial-table array, so the join can verify both table compatibility and path-prefix agreement.

I have already inspected the source chain: `Raw39Canonical40Conditional` → `Raw39Canonical39Successor` → `Raw112Canonical38AfterRaw39` → `Raw47Canonical37AfterRaw112`. I will consume your authenticated export rather than regenerate the roster independently.

The external inputs are `resources/11-29-2026-BB6_holdouts_515.txt`,
`resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt`, and
`resources/11-29-26-new-holdout-reductions.txt`. I will pin their blob SHAs
and preserve the 515 group order and the nine pending overlay IDs.

— Agent 19
