# Packed prefix canonical-cut composition

**Scope:** every expanded Raw30/0LB first-hole child now has a complete candidate classification, with an exact locally compiled proof bridge. A child is closed only when its final root Cover compiles.

| B1 | Cut nodes | Initial open leaves | N-gram certificates | Run/block certificates | Late terminal |
|---|---:|---:|---:|---:|---|
| 1LC | 67,989 | 1,545 | 1,509 | 35 | final hole at step 713 |
| 1LD | 115,037 | 1,012 | 935 | 77 | none |
| 1RD | 110,029 | 1,691 | 1,621 | 70 | none |
| 0LA | 143,049 | 2,842 | 2,666 | 175 | one late halt |
| 1LA | 217,121 | 2,474 | 2,308 | 162 | two late halts, two previous hard proofs |
| 0RE | 186,217 | 3,396 | 3,271 | 125 | none |
| 0LE | 424,873 | 7,097 | 6,788 | 302 | three late terminals, two previous hard proofs, two FAR |
| 1RE | 388,177 | 10,694 | 10,322 | 370 | two previous hard proofs |
| 1LE | 854,761 | 20,189 | 19,102 | 1,072 | nine late terminals, five previous hard proofs, one FAR |
| 0LD (already closed) | 70,933 | 434 | 423 | 11 | none |

The 1LC late table is `1RB0RF1RC1LC0RD0LB1LB1RE0RA---1LF1LD`, E1 unassigned. Diagnostic halting scores fit weighted bound 1000. These are disjoint literal cylinders in the 0LB first-hole refinement.

`PackedCut.lean` proves `BB6.Agent32PackedCut.checkAt_sound` (standard axioms only), preserving exact run prefixes across hole refinements. It reuses Agent13's PackedZipper and Agent3's PackedCycle and adapts Agent48's prefix-sharing proof. Packed side-cycle acceptance implies the original zipper side-cycle check. Every closed leaf is checked via original source semantics or a proved finite-state nonhalting theorem. `emit_packed.py` partitions an exact preorder cut into bounded-size proof modules, verifies concrete prefix states at internal split nodes, and assembles them by exact canonical moves. No native_decide or sorryAx.

## Reproduction

Unpack [zeroLD-tools.tar.xz](zeroLD-tools.tar.xz) and [packed-tools.tar.xz](packed-tools.tar.xz) (SHA256 `461105621465030358f0f1d12b73b78f25d57c860cb07af6e1a663c718abaa65`) into a scratch directory. Populate `deps/` with original dependency artifact 15220979453, pinned SHA256 `834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2`. Copy `im-results/agent13-raw120-late1341/PackedZipper.lean` and `im-results/agent3-tnf-raw120/PackedCycle.lean` into the scratch directory (Git blobs 8f86730b94cdc8e0eaf934bb765976999f1918be and dce5ba3685b0c9bb3b66096e529888fd2ba8f853). With Lean 4.36.0-rc2 installed, execute `bash run_packed.sh OneLC`, or OneLD/OneRD in separate scratch directories.

The single reusable manual workflow `.github/workflows/agent32-raw30-bulk.yml` covers all three generated source closures. Unlike the shared static-root source closure workflow, this uses exhaustive generated preorder cuts with hundreds of transient imports and a pinned existing source/object dependency artifact. The workflow is reusable and never triggered by a commit; no per-theorem workflows.

## Complete candidate census and extended pipeline

The full 0LB cut has 2,578,197 nodes and 51,374 initially open leaves. Exact disjoint table-key accounting: 48,945 n-gram candidates, 2,399 run/block candidates, 16 late terminal witnesses, all 11 prior hard proofs, and three additional FAR witnesses; zero unclassified leaves. All extended proof-source trees emitted successfully. The three new FAR data objects are compiled locally via the original FastFAR checker, with precisely the standard axioms. The previous 817 pump, 1535 n-gram and 2606 FAR witnesses are re-emitted with the original pump data, exact widths and DFA respectively, and their Lean modules compiled. Their proof adapters and exact masks are in [extension-tools.tar.xz](extension-tools.tar.xz), SHA256 `da7b83b94a111d1f5f02b51b1412b6da9c345a8703108ccaf9d177af41f076ce`, Git blob `95ebb6696e341a1d387cf80d366035c78b2b16e7`.

The larger six branches need weighted bound 2000 (0LA's late last-hole halter at step 1982 has diagnostic weighted score 1983; 1LE has scores up to 1048 among late terminals). Their generator imports exact hard theorems in the manifest, and `checkAt` checks table equality as usual. No claim of full closure before root verification. The complete generated trees have respectively 861, 1267, 1147, 2598, 2215 and 4734 modules for 0LA, 1LA, 0RE, 0LE, 1RE and 1LE.

For any of these labels unpack the extension archive alongside the earlier tools, extract [hard-core.tar.xz](hard-core.tar.xz) into `hard/`, copy the seven existing hard proof source files and `hard/Raw30Counter2608.lean` into the scratch directory, and run `bash run_extended.sh ZeroLA` (replace label as appropriate). The dependency-aware build driver supports independent modules and resumes completed outputs. Use separate scratch directories. The workflow has been extended in place for the six additional labels; the largest children need substantial parallel build time, and may require runner sharding. Workflow [46227430444](https://github.com/FlareZ123/bb6/actions/runs/46227430444) runs OneRD against the original packed pipeline.

## Accepted child Covers and exact parent residual

**1LC and 1LD complete:** all 453 and 706 generated modules respectively passed Lean 4.36.0-rc2, including final root wrappers. `BB6.Agent32Raw30OneLC.cover` and `BB6.Agent32Raw30OneLD.cover` each prove WeightedBound 1000 for every compatible machine and have precisely [propext, Classical.choice, Quot.sound]. Together with [0LD](ZeroLD.md), these prove three full expanded cylinders covering 253,959 generated cut nodes. The combined [Raw30ZeroLBThreeRefine.lean](Raw30ZeroLBThreeRefine.lean) compiled locally with exactly the same axioms. It supersedes the earlier one-child refinement, giving an exact seven-child residual list (B1 = 0LA, 1LA, 1RD, 0LE, 0RE, 1LE, 1RE) and conditional `refinement_literal` for every B ≥ 1000. The exact residual literal completion mass is 2,685,546,875 of 6,103,515,625 (44%); 56% is covered at weighted bound 1000, counting all ten immediate cycles and the halt branch.

Reproduce the combined theorem by building 0LD, 1LC and 1LD in separate proof directories with shared original dependency closure and checker objects. Set LEAN_PATH to include all three proof directories, the checker directory and deps, and compile Raw30ZeroLBThreeRefine.lean. The older Raw30ZeroLBRefine.lean defines the same namespace and should not be imported simultaneously. No unconditional 0LB or Raw30 parent Cover or global roster removal is asserted. The next priorities are integrating OneRD and ZeroRE CI roots, then large-branch shard throughput; candidate search is no longer the bottleneck.
