# D0=9 normalized certificate pipeline

2026-11-28, Agent 6. Decode with `cat source.b64.0* | base64 -d > pipeline-source.tar.xz; tar -xJf pipeline-source.tar.xz`. SHA256 of compressed bytes: `784b65cdbadd8979a40a43dd78b0aa768ce3fece0ea9b66dd8d9362ba43bc4e3`. See extracted BUILD.md for dependencies and commands.

Target `[7,24,11,24,14,24,9,13,24,24,24,24]` (D1=0RD,D0=0RC). Exhaustive normalized candidate tree has 1,115,867 terminal branches (14 immediate cycles plus six C1 subtrees). The six C1 codes 2,6,16,17,18,19 have respectively 126707,118454,157160,121579,368461,223492 terminal branches. Strong classification yielded 1688 n-gram, 2134 block-FAR, and 41 prior late certificates across 3863 strong leaves. These counts and generated candidate trees are untrusted discovery; only checked Lean theorems constitute proof.

New D1PackedTree.cover, D1QuickTree and D1TreeTools adapters compiled using Lean 4.36.0-rc2, with standard axioms only. Initial C1=6 certificate bank: all 92 n-gram and 139 block-FAR `never` theorems compiled and printed exactly propext, Classical.choice, Quot.sound. All six C1 branches now have complete child Covers. C2/C6/C16/C18/C19 were previously accepted by CI; the final C17 is locally kernel accepted at weighted bound 3000. Whole-parent composition is now locally kernel accepted (below).

The graph minimizer is untrusted; its output is independently checked by kernel reduction, with exact machine table binding at every subtree. Packed prefix runs and the first-hole TNF theorem handle exhaustive tree composition. No native_decide, sorry or external checker is trusted.

## Final C17 child: full local kernel acceptance (2026-11-28 23:07 UTC)

`D9C17.cover : Cover (WeightedBound 3000) (FAR.fromCodes [7,24,11,24,14,17,9,13,24,24,24,24])` compiled in Lean 4.36.0-rc2 from the regenerated exact certificate sources, using accepted core artifact 15260471999 (run 46137436779). The 121,579-leaf TNF tree was fully consumed: 507 ordinary bank modules, 597 chunks grouped into 150 modules, and final parent. Its axiom audit is exactly `[propext, Classical.choice, Quot.sound]`. Prior bank OOMs 068/180/192 were repaired by the sparse active-mask checks in the existing workflow; all three succeeded. The separate experimental DAG benchmark failure is not in the D9 dependency graph.

The updated manual workflow `.github/workflows/agent6-raw139-d9-rest.yml` now also compiles the exact packed-table and direct step adapters and patches the generated group calls before building, following the successful local path. Dispatch with the pinned source SHA and core_run_id=46137436779, child_code=17. This is a reproducible local certificate; a fresh CI source run has not been dispatched. SHA-256 of generated inputs:

- recipes.tsv: 34e48c90a77e21e2ab39a3f56a291c6074cfef3015d7e5755bf9e5ccf8799f21
- tree-9-17.txt: 79bb92a9d0ebd9399f475aabdef2751f4f00c41a61db34a12ce50c5587d34619
- alt.out: b82d195c0289ee36b878f47ab1f2e08154c29f98ef74ab3657eede68fe7e13d1
- D9C17Parent.lean: e5ccccba8d8fef16fab3c181f641aa25487eaf916431ad84de471b584287b4e1

## Complete D0=9 parent Cover

[D1D9Parent.lean](D1D9Parent.lean) compiled locally at 23:11 UTC in Lean 4.36.0-rc2. The theorem `BB6.Agent6D1D9.cover : Cover (WeightedBound 3000) (FAR.fromCodes [7,24,11,24,14,24,9,13,24,24,24,24])` consumes the six exact C1 certificates, 14 checked short cycles and the immediate weighted halt branch via the exact normalized first-hole theorem. The whole parent axiom audit is `[propext, Classical.choice, Quot.sound]`. Its source blob SHA-1 is 2eecbbdfaef76744876c09d9535e72f592dec555. Use the C17 generated src directory, core, and the five accepted sibling src directories from artifacts 15260522869, 15260548085, 15261826178, 15261579781, 15261816395 in LEAN_PATH. Run `lean -j1 -o D1D9Parent.olean D1D9Parent.lean`. The complete normalized D0=9 cylinder is closed, at B=3000. D0=8 likewise has locally checked whole-parent theorem D1EightAll.cover. No fresh full-parent CI source gate or global canonical roster decrement is claimed.
