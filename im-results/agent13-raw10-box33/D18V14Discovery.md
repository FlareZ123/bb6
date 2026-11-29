# D0=18, E0=14: complete direct discovery candidate

**Status:** complete untrusted proof-witness discovery; no source-accepted `sourceBound` yet. Run [46254406190](https://github.com/FlareZ123/bb6/actions/runs/46254406190) generated the complete 253,939-node proof tree (1,713 shards, 164 generated files; artifact 15307974022), then failed before Lean invoked because its downloaded D17V21 cache was expected at a flat manifest path. The accepted multi-path artifact stores the compile workspace below its archive root. [Commit c6ed5796](https://github.com/FlareZ123/bb6/commit/c6ed5796a83a3a105a593fab98881502a3cb252b) resolves a unique nested manifest and supplies its directory to the existing closure compiler, retaining the exact generated revision/cylinder checks and emitting explicit errors if either fails. The focused retry is [46263239717](https://github.com/FlareZ123/bb6/actions/runs/46263239717), pinned to c6ed5796a83a3a105a593fab98881502a3cb252b. The first failure was a cache-layout defect, not a Lean diagnostic. The exact six-fixed-row cylinder is
`[8,-1,11,-1,1,13,18,-1,14,-1,-1,-1]` in the existing code convention (0 = halt; −1 = unspecified). It is precisely `Box33D0.child 18 14`, not a whole Raw10 parent or a Canonical37 removal.

A local run of the existing direct first-hole search, n-gram saturation, extended trace and lag/RLE saturation resolved every leaf. The 127-step first-hole scan partitions the 25^6 = 244,140,625 completions into the following disjoint masses:

| Witness type | Partial leaves | Completion mass |
|---|---:|---:|
| Halt | 32,444 | 15,180,332 |
| Exact/one-sided translated cycle | 111,772 | 225,671,404 |
| Last-row ordinary completion (total table) | 128,688 | 3,088,512 |
| Initially open | 3,673 | 200,377 |

The n-gram pass closed 3,446 of the open leaves (mass 178,910), leaving 227 (mass 21,467). Extended primitive traces found 13 halting leaves, maximum **188 ordinary transitions** before the halt query. All 214 remaining leaves (mass 21,454) have lag/RLE candidates; maximum discovered abstract relation size 602. No unresolved leaf remains in this discovery pass. The weighted score bound proposed for the existing source proof route is 1,000,000 (not a claim of the exact weighted maximum).

The local experiment reused the algorithms in `../agent13-raw10-box4/scan.cpp`, `../agent13-raw10-box4/classify.cpp`, `../agent13-raw10-box4/finish.py`, and `../agent13-raw10-box3-branches/rle_scan.cpp` with the all-completion modifications from `replay_direct.py`. Local Lean 4.36.0-rc2 was reconstructed successfully; local repository cloning failed on DNS, so the exact source closure is being checked by the existing manual workflow.

Reproduce with `python im-results/agent13-raw10-box33/replay_cylinder.py --d0 18 --second 14 --bound 1000000` from the repository root in a working checkout. The direct route is enabled by commit a635909813000b13963d5d0f4ffbd59bb1aea69d. The generator must independently reconstruct every leaf, generate the actual kernel-audited tree, prove its root equals `Box33D0.child 18 14`, and establish `BB6.Agent13.Box33D18V14.sourceBound` with standard axioms before this cylinder is consumed into the parent. A successful discovery or an uploaded generated source artifact is not source acceptance.

The compressed candidate bank `d18v14-discovery.json.zlib.b64` contains the 214 exact RLE table/parameter rows (12 row codes, two four-integer parameter tuples, abstract state count), and 13 late halt table/witness records. Decode with Python `zlib.decompress(base64.b64decode(...))`; raw JSON SHA-256 `118900ee9794d1d45d6af180b84b946582294270d7cfd54c2ed83ac94ffe8772`. The bank is evidence and a reproducibility aid, not trusted by Lean.
