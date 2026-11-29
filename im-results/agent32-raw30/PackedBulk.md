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

The full 0LB cut has 2,578,197 nodes and 51,374 initially open leaves. Exact disjoint table-key accounting: 48,945 n-gram candidates, 2,399 run/block candidates, 16 late terminal witnesses, 11 hard-leaf candidates, and three additional FAR witnesses; zero unclassified **candidate tables**. This is a discovery census, not proof closure. **Pump846 repair:** the focused combined diagnostic [46245865999](https://github.com/FlareZ123/bb6/actions/runs/46245865999) confirms that the second and third right-sweep `rp` prefixes each lacked exactly `[true,false,false]`; appending that suffix at both actions gives `traceRun = some`, preserves `a=534`, `b=1236`, passes `z_ok`, and makes the next left sweep pass all three checks. Production source commit `9bed49dc1cb0b74232b24df2dfc525fa29ac36d2` includes the two suffixes. The full compact ZeroLE child run [46246797648](https://github.com/FlareZ123/bb6/actions/runs/46246797648) failed in the main source-check step and uploaded artifact [15304897084](https://github.com/FlareZ123/bb6/actions/runs/46246797648/artifacts/15304897084) (3,292,471 bytes; SHA-256 `f90caaf39b19a6a2af8c33ba290bb9bfc90659c0ff42ec6e71e587f67b014a21`). The failure was `Raw30Pump846.lean:27:0: error: unterminated comment` because the repair header lacked its closing `-/`. Fixed in commit `2ceadd343ac2ccb567a1b56cd5abcece3f27981f`; compact full ZeroLE rerun [46248697583](https://github.com/FlareZ123/bb6/actions/runs/46248697583) was cancelled. Do not count ZeroLE as closed until its full Cover passes. The other ten hard-leaf claims still require individual source acceptance. The three new FAR data objects are compiled locally via the original FastFAR checker, with precisely the standard axioms. The previous 817 pump, 1535 n-gram and 2606 FAR witnesses are re-emitted with the original pump data, exact widths and DFA respectively, and their Lean modules compiled. Their proof adapters and exact masks are in [extension-tools.tar.xz](extension-tools.tar.xz), SHA256 `da7b83b94a111d1f5f02b51b1412b6da9c345a8703108ccaf9d177af41f076ce`, Git blob `95ebb6696e341a1d387cf80d366035c78b2b16e7`.

The larger six branches need weighted bound 2000 (0LA's late last-hole halter at step 1982 has diagnostic weighted score 1983; 1LE has scores up to 1048 among late terminals). Their generator imports exact hard theorems in the manifest, and `checkAt` checks table equality as usual. No claim of full closure before root verification. The complete generated trees have respectively 861, 1267, 1147, 2598, 2215 and 4734 modules for 0LA, 1LA, 0RE, 0LE, 1RE and 1LE.

For any of these labels unpack the extension archive alongside the earlier tools and extract [hard-core.tar.xz](hard-core.tar.xz) into `hard/`. The archive contains seven hard-proof source modules. Pump846's 857-step initial prefix was valid; the two later right sweeps had a common three-bit `rp` truncation. The combined repair diagnostic [46245865999](https://github.com/FlareZ123/bb6/actions/runs/46245865999) verifies the repaired full trace and the next left sweep; the production source now contains the fix. The whole ZeroLE child failed run [46246797648](https://github.com/FlareZ123/bb6/actions/runs/46246797648) solely because the Pump846 repair comment lacked `-/`; the source fix is committed and rerun [46248697583](https://github.com/FlareZ123/bb6/actions/runs/46248697583) was cancelled. Only import hard-proof modules actually referenced by the exact child root, and source-check each one. The dependency-aware build driver supports independent modules and resumes completed outputs. Use separate scratch directories. The workflow has been extended in place for the six additional labels; the largest children need substantial parallel build time, and may require runner sharding. Workflow [46227430444](https://github.com/FlareZ123/bb6/actions/runs/46227430444) runs OneRD against the original packed pipeline.

## Source-accepted child Covers and exact remaining frontier

Seven whole-child Covers are accepted: 0LD, 1LC, 1LD, 1RD, 0RE, 1RE and 0LA. The exact source-accepted remaining frontier is 1LA, 0LE, 1LE. The following complete source/object artifacts passed the Lean 4.36.0-rc2 compilation and standard-axiom gate:

| B1 child | Exported theorem | Weighted bound | CI run | Artifact | ZIP SHA-256 |
|---|---|---:|---:|---:|---|
| 0LD | `BB6.Agent32Raw30ZeroLD.cover` | 1000 | [46230664306](https://github.com/FlareZ123/bb6/actions/runs/46230664306) | 15298585428 | `10c723efc5db5cfba581811e58fe41880f4d545f5a248f9d0b968fef39dabd5d` |
| 1LC | `BB6.Agent32Raw30OneLC.cover` | 1000 | [46230667215](https://github.com/FlareZ123/bb6/actions/runs/46230667215) | 15298586140 | `c13c2c4b59382ca7b4dc68bd212af8138d82ed64a1fee5e790c5d948a9052a92` |
| 1LD | `BB6.Agent32Raw30OneLD.cover` | 1000 | [46230670347](https://github.com/FlareZ123/bb6/actions/runs/46230670347) | 15298765380 | `ee590ca78cd91feffccbd19dd997847232554dae846f9849aae23199c083249b` |
| 1RD | `BB6.Agent32Raw30OneRD.cover` | 1000 | [46227430444](https://github.com/FlareZ123/bb6/actions/runs/46227430444) | 15296893754 | `048da5765560fcc69f48c4ef82e2e5d99e52d1ccd2f30f10ba95afe223a95da3` |
| 0RE | `BB6.Agent32Raw30ZeroRE.cover` | 2000 | [46228712992](https://github.com/FlareZ123/bb6/actions/runs/46228712992) | 15298560271 | `4066c5d79e14eb228bdda6f03d07de4cc49391cf8bd9c24c627e93c7f4ab50bb` |
| 1RE | `BB6.Agent32Raw30OneRE.cover` | 2000 | [46237887762](https://github.com/FlareZ123/bb6/actions/runs/46237887762) | 15303710870 | `24de8decf206a8c666268f311a172e7ba0a4a1bebe25704596a651beac4c6cad` |
| 0LA | `BB6.Agent32Raw30ZeroLA.cover` | 2000 | [46246464142](https://github.com/FlareZ123/bb6/actions/runs/46246464142) | 15304044664 | `2c11483922ab5992a5055f58d31b3262b295f6a8fa82752d889140135d8641ed` |

The accepted integrated composition [46264887576](https://github.com/FlareZ123/bb6/actions/runs/46264887576) imports the seven exact child roots and verifies `Raw30ZeroLBRemainingThree.lean`. It uses alternate accepted ZeroLA artifact 15302286314 (ZIP SHA256 `51495e739017dd3f3b40cafc76734ece0325d1ef086374b7e261236164c83656`). The three remaining hypotheses are exactly 1LA, 0LE, 1LE; the literal mass is 1,220,703,125 = 5 × 25^6 = 20% × 25^7. The previous residual masses were 44% for seven and 24% for four. The standard-axiom profiles of `cover_of_remaining_three`, `refinement_remaining_three`, and `refinement_literal_remaining_three` are exactly `[propext, Classical.choice, Quot.sound]`. Accepted assembly artifact 15312385157, SHA256 `d0bf7809d135f9f50755129c872e6345f118957f90134b020b21af2192881e44`. The prior run 46255954286 compiled the same theorems but failed its textual gate due to two missing closing apostrophes. Commit d0c9733baed3d23910e7590287e593fba8248b20 repaired those gates. No unconditional parent Cover or global roster reduction is claimed.

## Bounded resumable proof-DAG sharding

Full OneLA and OneLE builds were interrupted by runner shutdown (exit 143) rather than a Lean proof error. Of the prior OneLA 8-shard matrix, only shard 6 completed: artifact 15309083614, digest `10b92ac43f4de234ef4a9707e780db13d00b34587accec00c73a7f66fda1a29e`, run 46256003910. The fixed OneLA plan has source ref `65c01ea06e5d1f7e36bf868d29e068f6d389dae2`, compact=true, shard_count=8, shard_target=80.

The updated existing manual workflow adds a bounded compile budget (default 300 seconds) and exact plan-bound checkpoint receipts. The new `shard_checkpoint.py` seals only successfully compiled dependency-closed objects and authenticates resumed ZIPs against immutable SHA256, the exact source-bound plan and per-object hashes. A partial successful workflow is **not** a complete shard or child Cover. Inspect the receipt's complete field before merging. Re-dispatch the same shard parameters with its previous artifact ID/digest as the resume inputs. Once all eight shards are complete, use `assemble_shards=true` with all complete artifact IDs/digests; `merge_dag_shards.py` requires exact selected inventories and rejects inconsistent duplicate objects. The complete-root axiom gate remains mandatory.

The source/object proof plan stays pinned to the original ref; only the operational bounded builder is read from the dispatch revision. The first bounded smoke test is [46265441262](https://github.com/FlareZ123/bb6/actions/runs/46265441262); pending at this checkpoint. Do not count it as accepted closure.
