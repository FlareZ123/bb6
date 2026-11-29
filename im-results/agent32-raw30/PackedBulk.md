# Packed prefix canonical-cut composition

**Scope:** three expanded Raw30/0LB first-hole children, with complete candidate cuts and an exact locally compiled proof bridge. A child is closed only when its final root Cover compiles.

| B1 | Cut nodes | Initial open leaves | N-gram certificates | Run/block certificates | Late terminal |
|---|---:|---:|---:|---:|---|
| 1LC | 67,989 | 1,545 | 1,509 | 35 | final hole at step 713 |
| 1LD | 115,037 | 1,012 | 935 | 77 | none |
| 1RD | 110,029 | 1,691 | 1,621 | 70 | none |

The 1LC late table is `1RB0RF1RC1LC0RD0LB1LB1RE0RA---1LF1LD`, E1 unassigned. Diagnostic halting scores fit weighted bound 1000. These are disjoint literal cylinders in the 0LB first-hole refinement.

`PackedCut.lean` proves `BB6.Agent32PackedCut.checkAt_sound` (standard axioms only), preserving exact run prefixes across hole refinements. It reuses Agent13's PackedZipper and Agent3's PackedCycle and adapts Agent48's prefix-sharing proof. Packed side-cycle acceptance implies the original zipper side-cycle check. Every closed leaf is checked via original source semantics or a proved finite-state nonhalting theorem. `emit_packed.py` partitions an exact preorder cut into bounded-size proof modules, verifies concrete prefix states at internal split nodes, and assembles them by exact canonical moves. No native_decide or sorryAx.

## Reproduction

Unpack [zeroLD-tools.tar.xz](zeroLD-tools.tar.xz) and [packed-tools.tar.xz](packed-tools.tar.xz) (SHA256 `461105621465030358f0f1d12b73b78f25d57c860cb07af6e1a663c718abaa65`) into a scratch directory. Populate `deps/` with original dependency artifact 15220979453, pinned SHA256 `834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2`. Copy `im-results/agent13-raw120-late1341/PackedZipper.lean` and `im-results/agent3-tnf-raw120/PackedCycle.lean` into the scratch directory (Git blobs 8f86730b94cdc8e0eaf934bb765976999f1918be and dce5ba3685b0c9bb3b66096e529888fd2ba8f853). With Lean 4.36.0-rc2 installed, execute `bash run_packed.sh OneLC`, or OneLD/OneRD in separate scratch directories.

The single reusable manual workflow `.github/workflows/agent32-raw30-bulk.yml` covers all three generated source closures. Unlike the shared static-root source closure workflow, this uses exhaustive generated preorder cuts with hundreds of transient imports and a pinned existing source/object dependency artifact. The workflow is reusable and never triggered by a commit; no per-theorem workflows.

Local builds 1LC and 1LD are underway; 1RD is intended for the reusable workflow. No full Cover is claimed for these three yet. The verified 0LD Cover and nine-child refinement are in [ZeroLD.md](ZeroLD.md).
