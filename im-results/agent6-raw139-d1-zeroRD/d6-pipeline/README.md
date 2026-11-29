# Raw139 normalized D0=6: child closures and late exceptions

## Complete second-level child Covers

The D0=6 normalized cylinder has ten hard C1 actions. **C1=0, 4, 6, 9 and 16 are completely closed at weighted bound 3000**, using the original-source TNF first-hole, translated-cycle, graph-closure, exact last-hole and FAR certificate checkers. The complete generated Lean banks and tree joins compiled in Lean 4.36.0-rc2 against accepted core artifact 15260471999 (run 46137436779); all three local builds completed with zero errors and the exported theorems depend only on propext, Classical.choice, Quot.sound. C4/C6/C9 are local kernel acceptance; C0/C16 have full source-gate CI acceptance as listed below.

| C1 | Terminal TNF leaves | Initially open | Final theorem |
|---:|---:|---:|---|
| 4 | 98,939 | 149 | `D6C4.cover : Cover (WeightedBound 3000) (FAR.fromCodes [7,24,11,24,14,4,6,13,24,24,24,24])` |
| 6 | 138,142 | 223 | `D6C6.cover : Cover (WeightedBound 3000) (FAR.fromCodes [7,24,11,24,14,6,6,13,24,24,24,24])` |
| 9 | 115,054 | 199 | `D6C9.cover : Cover (WeightedBound 3000) (FAR.fromCodes [7,24,11,24,14,9,6,13,24,24,24,24])` |

C0 and C16 separately passed pinned source-gate CI, for exact tables `[7,24,11,24,14,c,6,13,24,24,24,24]` at weighted bound 3000:

| Child | Theorem | Run / artifact |
|---|---|---|
| C0 | `D6C0.cover` | [46214412844](https://github.com/FlareZ123/bb6/actions/runs/46214412844), 15291133199 |
| C16 | `D6C16.cover` | [46214730608](https://github.com/FlareZ123/bb6/actions/runs/46214730608), 15292411623 |

Both archives were downloaded and parent signatures, axiom audits and SHA-256 checked. Digests respectively `37217738af8ee2086c0d5eb493272d9dab579e59fa7e7d3aad3ee8cf8cd8bb65` and `4904f0342aed63301bd17840aad7daa891d3311ee720bd097a1c55be7b768508`. [D1SecondLevel83Factored.lean](../D1SecondLevel83Factored.lean) locally proves the exact residual length 83 and uniform composition for B≥3000, with independently checked D8/D9 parent and five D6 child Covers as explicit inputs. It compiled using artifacts 15093190882, 15260946325 and 15260471999, plus exact D1ZeroRD and D1SecondLevel88OfParents sources. Standard axioms only. No monolithic source-gate join or global roster decrement is claimed.

The discovery counts partition the generated tree; the formal covers are established by exact source checks rather than the counts. [D1ResidualFilter.lean](../D1ResidualFilter.lean) defines an exact finite-table equality subtraction and proves its soundness; its `cover_of_frontier` removes these two obligations from the original 102-element list, with a kernel-computed length of 100. [D1SecondLevel87OfParents.lean](../D1SecondLevel87OfParents.lean) composes the same two checked covers with the previous factored 89-obligation interface. Its length is 87, conditional on the D0=8 parent and five D0=9 child covers listed in that theorem, which earlier work already checked separately. [D1SecondLevel86OfParents.lean](../D1SecondLevel86OfParents.lean) additionally consumes C6, with kernel-computed length 86 and the same hypotheses. All three interfaces compiled locally using artifacts 15260946325, 15093190882 and 15260471999, and the exact repository source D1SecondLevel89OfParents.lean (blob 6a1516fd186858327531adf2b3ae46339ddfc81f). No global roster decrement or new CI source acceptance claimed.

To reproduce the complete C4/C9 proof banks from the core archive (working directory is its extracted root; LEAN must point to Lean 4.36.0-rc2):

```sh
for c in 4 9; do
  w="$PWD/d6c$c"
  python pipeline/discover.py 6 "$c" "$w"
  python pipeline/emit_lean.py "$w/certs.jsonl" "$w/src" 8 "D6C$c"
  python pipeline/gen_tree_general.py "$w/tree-6-$c.txt" "$w/src" 384 6 "$c" 8 "$w/late.json"
  python pipeline/group_chunks.py "$w/src" "D6C$c" 8
done
JOBS=2 python pipeline/compile_groups.py "$PWD" "$PWD/core" D6C4 D6C9
```

Expected SHA-256 of the generated source inputs:

| C1 | recipes.tsv | tree-6-C1.txt | parent Lean source |
|---:|---|---|---|
|4|ab90f6a0ad355357807020f433efeab97ee41dbc22728ee60971b82d76bb8c24|b50094416c43d7467a0eca959969c3cba0ab358047c325fa26349488fefb8a51|288255472e27513dec2dbbc54a0ff881574975f0cd214d17406c0985b82671b5|
|9|c21fce39b9ee09b21028e66a3a195454534ba147d1804330a60eb0999742f4d9|ef2c526ab4a41e9403360581b5cd4ca62d2361af7362587b4f10d011b805ee61|5920cbdd99db2678d006b0d64a5d94ce820ac083d5b3123461891bb05fa13acf|

## Exact packed-table acceleration and C6 reproduction

[D1PackedTable.lean](D1PackedTable.lean) proves that replacing a transition slot in a five-bit field preserves the exact function-valued partial table. Its tree checker is equal to the original packed-tape checker for every tree, table and prefix, with a kernel-checked root equality. [D1Direct.lean](D1Direct.lean) further replaces the primitive step with direct integer arithmetic and proves step, iteration, window, and full tree checker equivalence. Both Cover theorems have the standard axiom profile only. On the identical C6 Group0197, single-worker local Lean 4.36.0-rc2 compilation took 9.36 s / 2,026,456 KiB for PackedTable and 7.63 s / 1,956,900 KiB for Direct; this one matched observation is not a universal performance claim.

Copy the two Lean sources into the extracted core directory; compile them in order with LEAN_PATH=core from that directory. Copy [prepare_d6.py](prepare_d6.py) and [patch_packed.py](patch_packed.py) into pipeline/. Create gen_tree_bound.py from gen_tree_general.py by replacing the assignment B=3000 with B=int(sys.argv[8]) and the literal WeightedBound 3000 in the final parent-source f-string with WeightedBound {B}. Run:

```sh
python pipeline/discover.py 6 6 "$PWD/d6c6"
python pipeline/prepare_d6.py "$PWD" 6
JOBS=2 python pipeline/compile_groups.py "$PWD" "$PWD/core" D6C6
```

The C6 build uses PackedTable, bank batch 2 and four chunks per group. It contains 112 banks, 231 groups, and one parent. C6 generated recipes SHA-256 231a29372acabe79e8ead8e43fbb50740b0745f6ce50e4993ad500d13e5d49f4; tree and tree-proof SHA-256 4054e804e5fc4c3523fc9294f903bf17a685c69f044a22f532d65cd981458221; parent source SHA-256 813c59230007ba123e181cffd9fabaf57ad336fa5ee3c998348eda2e1c9ad462. All 138,142 terminal leaves are consumed.

## Late two-hole closure


The two late first-query leaves with two unassigned slots in the D1=0RD, D0=1LB normalized cylinder now have **complete original-table weighted Covers at B=20,000**, compiled locally in Lean 4.36.0-rc2 against the source-accepted core artifact 15260471999 (run 46137436779). No fresh CI dependency rebuild is claimed.

| C1 code / leaf | Exact table (24 = unknown) | First F1 query | Ordinary completions | Lean theorem |
|---|---|---:|---|---|
| 17 / 155 | `[7,24,11,20,14,17,6,13,12,11,8,24]` | 367 | 23 n-gram nonhalting proofs, one exact last-hole arrival at 374 | `D6Late17.cover` |
| 19 / 578 | `[7,24,11,8,14,19,6,13,4,21,3,24]` | 566 | 21 n-gram nonhalting proofs, three exact last-hole arrivals at 568, 747, 1072 | `D6Late19.cover` |

The action-code 1 child of the second table, left open by stage 1, has a width-14 n-gram closure with 2,190 reachable abstract states; the actual kernel checks the full certificate. The two covers use the existing packed exact first-hole TNF checker, including each immediate halt branch, all 24 ordinary actions, exact child table identities and the weighted bound. Both exported theorems print exactly `[propext, Classical.choice, Quot.sound]`. The bound 20,000 is chosen for integration with the rest of D0=6 (largest discovered late last-hole arrival 11,886), not as a sharp bound for these two leaves.

Together with the previously checked `D1SixGrowth.cover` for C1=17 leaf 99, this resolves every former late exceptional D0=6 leaf at the mathematical witness level. Five D0=6 child bank and tree compositions remain (C2,C15,C17,C18,C19). The 96-residual source-accepted D1=0RD interface remains unchanged until a new pinned-source gate.

## Reproduction

Use the extracted [D9 pipeline](../d9-pipeline/README.md) core artifact, which supplies the exact `strong_emit` executable, `emit_lean.py` and dependencies. Put this directory's `gen_d6_late.py` into its `pipeline/` directory. From the extracted artifact root, with this dossier copied to `$DOSSIER`:

```sh
mkdir -p d6c17 d6c19 d6late
pipeline/strong_emit "$DOSSIER/late17.tsv" > d6c17/late-155.jsonl
pipeline/strong_emit "$DOSSIER/late19.tsv" > d6c19/late-578.jsonl
python pipeline/gen_d6_late.py . d6late
ROOT="$PWD"
cd d6late
export LEAN_PATH="$PWD:$ROOT/core"
lean -j1 -o D6Late17.olean D6Late17.lean
lean -j1 -o D6Late19.olean D6Late19.lean
```

The two C17 manifest state counts for IDs 21 and 22 were swapped (actual 89 and 87); the old shared workflow consequently exited 2 before Lean for both C17 and C19. Commit 9ab657136c7da4f09fcfed6f02611c2d8635b533 fixes these counts and makes late generation child-local. Both corrected late subtrees were regenerated and compiled locally with standard axioms. Corrected C17 manifest SHA-256: `203196ab2998caf85c728b767667c28a8ce4d8535e0cb9bb2f38df67f91404ec`. C17 and C19 JSONL digests: `939e96cf5ffe95efecc832fed7b31d63378fa548fb6e28bac85feade7dd2ca6e` and `5c892365e5c19afa508790d3c15a11330cc9e8921ce4e6240f6d2246ccfebd16`. The untrusted manifests specify deterministic discovery witnesses and the Lean checker rechecks them. Generated source SHA-256s:

- D6Late17.lean: `61fb3b405c1e8f0e4b6ac7eadb6eec07a070970fec8c7c18bf9dd21d63fb2d44`
- D6Late19.lean: `e917550a4a9597ae47821f77134d56187de5b00d084e9d687e752e4aa747a9c1`


## Remaining D6 banks: compact block-FAR substitutions (discovery)

For C0, all four original n-gram certificates larger than 1,000 states have deterministic block-FAR alternatives. [merge_banks.py](merge_banks.py) groups the generated two-certificate banks by 24,000 source bytes and at most six banks per bundle; C0's 239 banks become 74 bundles (222 groups and parent, 297 modules). This changes only module boundaries and imports. Reproduce C0 with prepare_d6.py, replace_alt.py from the D9 pipeline and the alt_large.py helper, then patch_packed.py Direct and merge_banks.py ROOT/d6c0/src D6C0 24000 6 before compile_groups.py. C0's complete tree has 154,303 terminal leaves. The four substituted nonhalting certificates (H2, H5, H185 and H206) independently compiled at 23:17 UTC in a single A6C0Alt namespace, all standard axioms. Extract each H namespace from its original generated two-certificate bank (not the bundles) and combine with the emit_lean.py HEADER. The resulting D6C0AltProof.lean SHA256 is 5525c9cd724fc15efa948bdbb60bc1a9db072bbcd3223f9d475e517a60c95217. Full C0 kernel closure subsequently passed source CI as recorded above. C0 alt.out SHA256: 5c256fa89dfb06a5ce14b7cf892a34d88b398d0f81b7a84ae7dbf2a7ec8bf12c.

The same search on the six other unresolved C1 branches found block-FAR alternatives for 198/199 large n-gram witnesses:

| C1 | Alternatives / attempted | SHA-256 alt.out |
|---:|---:|---|
|2|4/4|b2e650cad349b201c9ddd299d4455b5ef0b60599605d14aa14250deccea7d836|
|15|66/66|54af8b3343e17efddb5b8c989092ce9281addd4f48fb4ea841b932688f910a75|
|16|7/7|2d67a0da14d6a863606a5422cf75f3b30692502df3f26298b5a18c571d84865b|
|17|25/26|a68aa07e450fecfa59f191b55f007e9e662ea2764d3b8925ddd7fa5336dfdc7c|
|18|10/10|cc6b4714cafa1b253f87005fed5e3d586def718ba1f269f374f8a1c79f35a4ab|
|19|86/86|e19baecbd6789507c8ac9459b1e2a2ff8b764884b98a3be48c7f3b241fb7cfc6|

The C17/H308 witness now has a complete original-table nonhalting theorem using the row-mask checker below. The other substitutions are untrusted candidates until their generated bank declarations compile; no C17 parent Cover is claimed. The C15/H314 largest n-gram witness (81,816 states) has a width-2 block alternative, but the block checker may require range splitting.

## H308: exact kernel-checked row-mask n-gram invariant

`H308.never` proves `NeverHalts m` for **every** compatible completion of `[7,24,11,23,14,17,6,13,14,20,1,16]`, including every possible A1 action. The unchanged discovery recipe is `308 ng 8 8 18838 7,24,11,23,14,17,6,13,14,20,1,16`. The certificate has 18,838 abstract states, 782 occupied (control/scan/left-window) rows and 116/141 left/right edge keys. The new [NGramMask.lean](NGramMask.lean) theorem `BB6.Agent6NGramMask.never` reuses the original NGramCertificate tape invariant and source zipper bridge. Each right-window support is checked by exact equality to a bitmask, and all listed states are checked for ordinary transition existence and both admissible extension bits. The soundness proof covers all left windows via finite range joins and exact bit membership. No assertion about the discovery algorithm is trusted.

Both the generic checker and generated H308 theorem compiled locally in Lean 4.36.0-rc2 against core artifact 15260471999 from run 46137436779. Axiom audits are exactly `[propext, Classical.choice, Quot.sound]`. H308 concrete compile: 48.72 s elapsed, peak RSS 2,346,180 KiB, exit 0. A dense block-FAR alternative exceeded 4 GiB; the other range-split dense alternative was stopped in favor of this completed proof. Expanded discovery also found a candidate `308 block 3 1 3 5 0 1 211 950 1303 7,24,11,23,14,17,6,13,14,20,1,16`, minimizing to 182 left states and 499 right nodes, but it is unnecessary for H308 and is not certified here.

Reproduce using the core pipeline's `strong_emit`, [h308.tsv](h308.tsv), [emit_ngram_mask.py](emit_ngram_mask.py) and NGramMask.lean. Compile the checker into the extracted core, run `pipeline/strong_emit h308.tsv > h308.jsonl`, `python emit_ngram_mask.py h308.jsonl H308Mask.lean 16`, then compile H308Mask.lean with LEAN_PATH pointing to core. The generated JSONL SHA-256 is `df022f86caac60a54d4c85c07b001e1cd174b45d3425e2d702901724bfe226d1`; generated Lean source SHA-256 is `a3b5988bbb2e41cfe39759b6a718b6fb8e41e0d0578500cd110b845090da0a0e`. This is a complete leaf nonhalting proof and a reusable memory-bounded checker, not a new whole-child Cover or global roster decrement.
