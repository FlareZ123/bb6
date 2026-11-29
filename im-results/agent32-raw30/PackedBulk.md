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

The full 0LB cut has 2,578,197 nodes and 51,374 initially open leaves. Exact disjoint table-key accounting: 48,945 n-gram candidates, 2,399 run/block candidates, 16 late terminal witnesses, 11 hard-leaf candidates, and three additional FAR witnesses; zero unclassified **candidate tables**. This is a discovery census, not proof closure. **Correction:** the previously claimed `Raw30Pump846.lean` nonhalting proof is invalidated: Lean 4.36.0-rc2 evaluates `check table cert = false` at its `checked` theorem. The ZeroLE whole-child run [46237905771](https://github.com/FlareZ123/bb6/actions/runs/46237905771) consequently fails, and at least one hard leaf remains unresolved. The other ten hard-leaf claims must be individually source-checked before being counted as accepted. The three new FAR data objects are compiled locally via the original FastFAR checker, with precisely the standard axioms. The previous 817 pump, 1535 n-gram and 2606 FAR witnesses are re-emitted with the original pump data, exact widths and DFA respectively, and their Lean modules compiled. Their proof adapters and exact masks are in [extension-tools.tar.xz](extension-tools.tar.xz), SHA256 `da7b83b94a111d1f5f02b51b1412b6da9c345a8703108ccaf9d177af41f076ce`, Git blob `95ebb6696e341a1d387cf80d366035c78b2b16e7`.

The larger six branches need weighted bound 2000 (0LA's late last-hole halter at step 1982 has diagnostic weighted score 1983; 1LE has scores up to 1048 among late terminals). Their generator imports exact hard theorems in the manifest, and `checkAt` checks table equality as usual. No claim of full closure before root verification. The complete generated trees have respectively 861, 1267, 1147, 2598, 2215 and 4734 modules for 0LA, 1LA, 0RE, 0LE, 1RE and 1LE.

For any of these labels unpack the extension archive alongside the earlier tools and extract [hard-core.tar.xz](hard-core.tar.xz) into `hard/`. The archive contains seven hard-proof source modules, but **do not count `Raw30Pump846.lean` as a valid proof**: its exact checker fails. The ZeroLE run [46237905771](https://github.com/FlareZ123/bb6/actions/runs/46237905771) exposes this failure. First diagnostic run [46239416670](https://github.com/FlareZ123/bb6/actions/runs/46239416670) confirms the 857-step initial prefix and localizes the first mismatch to the second right sweep (zero-based action index 381); refined diagnostic run [46239738526](https://github.com/FlareZ123/bb6/actions/runs/46239738526) is queued to separate the sweep's tape-shape and local-run conditions. Only import hard-proof modules actually referenced by the exact child root, and source-check each one. The dependency-aware build driver supports independent modules and resumes completed outputs. Use separate scratch directories. The workflow has been extended in place for the six additional labels; the largest children need substantial parallel build time, and may require runner sharding. Workflow [46227430444](https://github.com/FlareZ123/bb6/actions/runs/46227430444) runs OneRD against the original packed pipeline.

## Source-accepted child Covers and exact remaining frontier

Five of the seven residual B1 children now have complete original-source Lean Covers accepted by the existing `agent32-raw30-bulk.yml` workflow. Each accepted root passed the workflow's exact Lean 4.36.0-rc2 compilation and standard-axiom gate; the complete source/object artifacts are retained in Actions:

| B1 child | Exported theorem | Weighted bound | CI run | Artifact | ZIP SHA-256 |
|---|---|---:|---:|---:|---|
| 0LD | `BB6.Agent32Raw30ZeroLD.cover` | 1000 | [46230664306](https://github.com/FlareZ123/bb6/actions/runs/46230664306) | 15298585428 | `10c723efc5db5cfba581811e58fe41880f4d545f5a248f9d0b968fef39dabd5d` |
| 1LC | `BB6.Agent32Raw30OneLC.cover` | 1000 | [46230667215](https://github.com/FlareZ123/bb6/actions/runs/46230667215) | 15298586140 | `c13c2c4b59382ca7b4dc68bd212af8138d82ed64a1fee5e790c5d948a9052a92` |
| 1LD | `BB6.Agent32Raw30OneLD.cover` | 1000 | [46230670347](https://github.com/FlareZ123/bb6/actions/runs/46230670347) | 15298765380 | `ee590ca78cd91feffccbd19dd997847232554dae846f9849aae23199c083249b` |
| 1RD | `BB6.Agent32Raw30OneRD.cover` | 1000 | [46227430444](https://github.com/FlareZ123/bb6/actions/runs/46227430444) | 15296893754 | `048da5765560fcc69f48c4ef82e2e5d99e52d1ccd2f30f10ba95afe223a95da3` |
| 0RE | `BB6.Agent32Raw30ZeroRE.cover` | 2000 | [46228712992](https://github.com/FlareZ123/bb6/actions/runs/46228712992) | 15298560271 | `4066c5d79e14eb228bdda6f03d07de4cc49391cf8bd9c24c627e93c7f4ab50bb` |

The first three child Covers were already kernel-checked locally; their listed Actions runs now provide reproducible source-accepted artifacts. The two additional Covers close B1=1RD and B1=0RE. Together with the ten translated-cycle branches and the halt branch, these leave exactly **five** B1 children: **0LA, 1LA, 0LE, 1LE, 1RE**.

The checked seven-child residual frontier in `Raw30ZeroLBThreeRefine.lean` has literal completion mass 2,685,546,875 of 6,103,515,625 (44%). In the canonical 20-way first-query split, the 1RD child has multiplicity 1 and 0RE has multiplicity 2, each unit being (25^6=244,140,625). Consuming those two accepted Covers therefore leaves exact five-child mass **1,953,125,000 of 6,103,515,625 (32%)**; 68% of the original 0LB literal completion mass is now covered or discharged at the existing weighted bounds. This is a count/multiplicity calculation on the exact canonical split, not an unconditional parent Cover.

`Raw30ZeroLBAssembly.lean` is the exact parent composition theorem: it maps the seven literal child Covers to a weighted-2000 Cover of the complete 0LB cylinder. Its 1RD and 0RE premises are now source accepted. `Raw30ZeroLBFiveAssembly.lean` specializes that join by importing those two accepted roots, leaving exactly five hypotheses (0LA, 1LA, 0LE, 1LE, 1RE). The existing `agent32-raw30-bulk.yml` workflow now has an `assemble_zeroLB` mode: it downloads the five accepted artifacts by immutable ID, verifies each ZIP SHA-256, rejects conflicting duplicate `.olean` module names, and compiles the five-residual theorem with the standard-axiom gate. Assembly run [46238153403](https://github.com/FlareZ123/bb6/actions/runs/46238153403) **passed** at source revision `ec00442207f732eba8223046f4bfefdbb9a013b2`; artifact [15299979826](https://github.com/FlareZ123/bb6/actions/runs/46238153403/artifacts/15299979826), SHA-256 `952753460aa79fecfa430d94a199c3deb67a8de2891fc79aea7e233937650353` (204,769 bytes). The workflow compiled `cover_of_remaining_five` and passed the transitive standard-axiom gate. This is a source-accepted conditional 0LB parent theorem with five remaining child hypotheses, not a complete 0LB Cover. The parent theorem remains conditional until the five remaining Covers are supplied and the integrated full-parent composition is compiled. No Raw30 parent Cover or Canonical38 decrement is established. Candidate discovery is no longer the bottleneck; close and consume the remaining child roots.
