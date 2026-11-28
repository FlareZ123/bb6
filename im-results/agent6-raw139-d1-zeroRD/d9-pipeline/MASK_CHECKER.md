# Exact bitset and checked-exit BlockFAR checker

D9C17's unresolved proof-bank resource bottleneck is removed locally using a general kernel-checked acceleration of Agent13's sparse/active BlockFAR checker. The source archive contains MaskActiveFAR.lean, specialize_mask.py and emit_mask_bank.py (SHA256 b0ce3d5a708f510b55510bf4f3d4e106e0153ea4288d75899e17f01b2e62b8ab). The existing manual workflow reconstructs the same certificates and replaces the three expensive bank entries with this checker.

The Lean theorem MaskData.valid_of_checks derives SparseData.Valid from explicit checked exit cache, exact list-to-mask equalities, and sparse row checks; mask inclusion is proved sound for list membership, including finCode normalization and duplicates. It checks block exits against the original transition semantics, so neither the independent exit computation nor the certificate generator is trusted. Widths 2/3/4 compiled in Lean 4.36.0-rc2, with standard axioms only. Base artifact 15260471999 (run 46137436779), SparseBlockFAR blob 707b21ac641e011048aaf6ee0b9006bd9e6e82a5 and ActiveSparseFAR blob dab1438df186a104a94cbc5843fee1b9e414393a.

| C17 bank | Replaced proof | Local kernel wall seconds | Peak RSS KiB |
|---|---:|---:|---:|
| 068 | H138.never | 7.85 | 2080336 |
| 180 | H362.never | 13.25 | 1444564 |
| 192 | H385.never | 8.01 | 1857628 |

Previously 068 took 292 s with split range checks, and 180/192 exhausted memory. All three new banks compiled locally. These are actual original-table nonhalting proofs, but not yet the complete C17 Cover. The remaining bank and tree compilation continues locally. The accepted 96-child conditional frontier remains unchanged until a complete join. No global roster reduction is claimed here.

Run the existing agent6-raw139-d9-rest.yml manually with child_code=17, core_run_id=46137436779 and source_sha pinned to this change or a descendant. The workflow is not automatically triggered by this commit. Local full reproduction uses the core archive, the same generated tables and original proof dependencies; the three replacement banks were tested without native_decide or sorry.
