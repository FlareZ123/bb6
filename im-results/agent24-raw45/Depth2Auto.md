# Raw45 depth-two automatic weighted Covers

## Claim boundary

Four distinct five-hole refinements of the still-open seven-hole Raw45 root now have complete, source-accepted finite certificate trees, with no unresolved leaves in the discovery run. Each tree splits every encountered undefined row into all 24 ordinary transitions and the halt transition; state aliasing is not used below these roots. All certified weighted bounds are 1000, deliberately conservative.

| Key | Literal partial table | Splits | Sidecycles | Last-hole | N-gram | Latest query |
|---|---|---:|---:|---:|---:|---:|
| a | `1RB---_1RC0LC_0RD1LA_1LD1RB_------_------` | 549 | 10044 | 2522 | 62 | 74 |
| b | `1RB---_1RC0LD_0RD0LA_1LD1RB_------_------` | 537 | 9660 | 2528 | 164 | 133 |
| c | `1RB---_1RC0LE_0RD---_1LD1RB_---0RB_------` | 661 | 13081 | 1853 | 270 | 336 |
| d | `1RB1LC_1RC1LA_0RD---_1LD1RB_------_------` | 581 | 10562 | 2772 | 30 | 96 |

Each cylinder contains 25^5 literal total tables; all four together contain 39,062,500, with no intersections because their B1 instructions differ. These are new relative to the previously handled five-hole exact96, C1Full, and parent124 cylinders. This is a certified local coverage count, not a decrement of Canonical38.

## Source-checkable construction

Run `python im-results/agent24-raw45/generate_depth2_covers.py all /tmp/raw45-generated`. Each parent is reconstructed at its exact first-hole path from Raw45. The script emits 24 child modules and an assembly module per parent. Each child is a `ZipThreeHoleAudit` tree checked by kernel decision, with explicit `NGramCertificate` proofs. The assembly checks all literal table identities and uses `Raw45ZipHybrid.sound`. The checked root theorem is `BB6.Agent24Raw45D2Auto{A,B,C,D}.cover : Cover (WeightedBound 1000) parent`. Discovery uses a bounded search for witnesses, never bounded simulation as an infinite nonhalting assumption.

Generator commit [1a036888](https://github.com/FlareZ123/bb6/commit/1a03688807ed634594a14d3648a135fe48ffd01b). The existing manual workflow was extended in [db8c2bb6](https://github.com/FlareZ123/bb6/commit/db8c2bb661197175db42925879f09fc08e4b270b); it checks generated-source hashes, source closure, exact target axiom profiles, and archives the source/objects/manifest. Local generation ran successfully. Local Lean 4.36.0-rc2 is installed but git checkout of the exact repository closure failed due to DNS. The first source diagnostic is [run 46193885751](https://github.com/FlareZ123/bb6/actions/runs/46193885751), target d, pinned source db8c2bb6. Target d succeeded, with artifact [15282298878](https://github.com/FlareZ123/bb6/actions/runs/46193885751/artifacts/15282298878), SHA-256 `1bacd1fa8ee4fd7a6223be0ebb47361a6e975ad404a4868682a9ca72d4bb118c`. All four targets are now **source-accepted** (weighted bound 1000). Additional successful runs and exact artifacts:

| Key | Run | Artifact ID | Artifact SHA-256 |
|---|---|---|---|
| a | [46194037536](https://github.com/FlareZ123/bb6/actions/runs/46194037536) | 15282672855 | `7bee86d8fa66ce1917bfb4337f31da63b3305b33005556c4a3e89bf3e6ad70fb` |
| b | [46194040583](https://github.com/FlareZ123/bb6/actions/runs/46194040583) | 15283150384 | `997ff70a9595ebe990ffb3e7870df6e8fb50fc31f0d23089f1641619a618ee89` |
| c | [46194044256](https://github.com/FlareZ123/bb6/actions/runs/46194044256) | 15282284242 | `4d9c4aca32f479e89663b7a0d950cb914a32121f51de600f7b2c884509e0a60c` |

Next: consume each accepted parent by literal equality in the Raw45 first-hole partition. Do not decrement the top-level residual count until the entire Raw45 parent and its canonical consumption theorem are accepted.
