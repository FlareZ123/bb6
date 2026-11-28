# Raw11 Extra29: original-source parent Cover and exact 148→147 consumer

**Exact Raw11 extra-roster index 29 parent:**
`1RB0LB_1RC1LC_0LA0RD_------_------_------`.

**Current status:** the complete original-source parent Cover is locally kernel-checked against the frozen CI checkpoint. Independent successful source CI is pending. The exact consumer still requires its own check.

## Discovery evidence (not a proof)

The six-hole discovery run **45896597080** had already classified the five exceptional last-hole leaves of Extra29, as well as Extra24 and Extra30. The reconstruction in `scan.cjs` is therefore not a new discovery claim. It reproduces a retained candidate with 186,373 nodes, weighted bound 886, 137,896 side-cycle leaves, 2,411 bank automata, 1,882 FAR leaves, 7,767 splits and 36,417 last-hole checks. These are search/candidate statistics; none is a kernel-checked parent Cover.

Reproduce the separate candidate reconstruction from the repository root:

```sh
node im-results/agent44-raw11-extra29/scan.cjs /tmp/extra29-scan
RAW11_PARENT_KIND=extra node im-results/agent5-weighted-tnf-queue/generate-coarse-parent-shards.cjs 29 /tmp/extra29-scan /tmp/extra29-source 400 800
```

## Source proof route

The existing manual dispatcher `.github/workflows/agent5-raw11-parent-covers.yml` accepts extra-parent indices. Run **46176117900** (job **141075087618**, `cover (29)`) was dispatched for `parents=[29]` with the frozen six-hole artifacts and extended automata enabled. The job was cancelled after exact source generation and compilation of 118/149 source-closure modules. Artifact **15277377720**, SHA-256 `2f1501becbe7696c11e5b9153b9bd6c42d3eb1ac545ae67cae17c426560e64e2`, retains all 149 source copies and 118 compiled objects. The remaining 31 modules were compiled locally against those exact objects, including the 1.21 MB final subtree. All completed successfully on Lean 4.36.0-rc2 (commit b35cb10). The final `BB6.Agent5Raw11Extra29.cover` reports exactly `[propext, Classical.choice, Quot.sound]`.

Use the same dispatcher with `parents=[29]`, `generation_run=46176117900`, `resume_checkpoint=true`, `generator=generic` to finish the source checkpoint on CI without repeating discovery. The source-copy-checked dependency-closed resume option is available. The original theorem source SHA-256 is `22f4b0b92a9a68c979f773ab1598c95d552beae15ccbe364737a6c50a2f7e9dc`. Local compiled parent SHA-256 is `baf199298fbc54adbfc0c13d1673882a995350bad3d03be02da32799d1c6054c`; object bytes can differ across workdir paths. This is an artifact-backed local kernel result, not a claim that the cancelled GitHub run succeeded.

## Exact global-consumer interface

`Raw11Extra29After148.lean` defines the literal six-state partial table (base-26 table code `26318896915106664`), proves it equals the generated source parent with `sameTable_sound`, proves exact membership in the accepted 148-entry predecessor, and computes the exact 148→147 census. It then composes the source-checked parent Cover into `raw11_cover_from_147` at the existing common bound (B\ge 4663).

The existing manual consumer workflow `.github/workflows/agent44-raw11-q0148-after148.yml` has been generalized to select either its original q0-148 target or Extra29. For Extra29, it downloads the accepted parent artifact and checks the new consumer module against the exact Raw11 299→148 predecessor, Extra132 and Extra140 proof objects.

**No Raw11 148→147 decrement is claimed until that consumer succeeds.** Even a successful 148→147 theorem leaves 147 conditional Covers; it is not a BB(6) upper bound.
