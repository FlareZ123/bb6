# D0=18, E0=14: complete locally kernel-checked cylinder

**Status: source accepted.** The original-source run [46263239717](https://github.com/FlareZ123/bb6/actions/runs/46263239717) succeeded on revision `c6ed5796a83a3a105a593fab98881502a3cb252b`. It proves the exact theorem `BB6.Agent13.Box33D18V14.sourceBound : ∀ m, compatible (Box33D0.child 18 14) m → WeightedBound 1000000 m`, with root equality and standard axiom output `[propext, Classical.choice, Quot.sound]`. Full source-accepted artifact **15311753416** is `raw10-box33-cylinder` (169,780,488 bytes; SHA-256 `c9eaf66b58f59f84736172a0b9b18ef468f44c0f62cc24201000d8802a5f99d4`). The initial run [46254406190](https://github.com/FlareZ123/bb6/actions/runs/46254406190) generated the complete 253,939-node proof tree (1,713 shards, 164 generated files; artifact 15307974022), then failed before Lean because its downloaded D17V21 cache was expected at a flat manifest path. Commit c6ed5796 resolved the nested manifest path; the focused retry accepted the complete source closure. This is a complete child cylinder, while parent acceptance remains separate. The exact six-fixed-row cylinder is
`[8,-1,11,-1,1,13,18,-1,14,-1,-1,-1]` in the existing code convention (0 = halt; −1 = unspecified). It is precisely `Box33D0.child 18 14`, not a whole Raw10 parent or a Canonical37 removal.

A local run of the existing direct first-hole search, n-gram saturation, extended trace and lag/RLE saturation resolved every leaf. The 127-step first-hole scan partitions the 25^6 = 244,140,625 completions into the following disjoint masses:

| Witness type | Partial leaves | Completion mass |
|---|---:|---:|
| Halt | 32,444 | 15,180,332 |
| Exact/one-sided translated cycle | 111,772 | 225,671,404 |
| Last-row ordinary completion (total table) | 128,688 | 3,088,512 |
| Initially open | 3,673 | 200,377 |

The n-gram pass closed 3,446 of the open leaves (mass 178,910), leaving 227 (mass 21,467). Extended primitive traces found 13 halting leaves, maximum **188 ordinary transitions** before the halt query. All 214 remaining leaves (mass 21,454) have lag/RLE candidates; maximum discovered abstract relation size 602. No unresolved leaf remains in this discovery pass. The weighted score bound proposed for the existing source proof route is 1,000,000 (not a claim of the exact weighted maximum).

The local experiment reused the algorithms in `../agent13-raw10-box4/scan.cpp`, `../agent13-raw10-box4/classify.cpp`, `../agent13-raw10-box4/finish.py`, and `../agent13-raw10-box3-branches/rle_scan.cpp` with the all-completion modifications from `replay_direct.py`. Local Lean 4.36.0-rc2 was reconstructed successfully; local repository cloning failed on DNS, but the exact source closure was subsequently checked locally using the downloaded accepted dependency artifact.

Reproduce the discovery with `python im-results/agent13-raw10-box33/replay_cylinder.py --d0 18 --second 14 --bound 1000000`. The accepted run used the same direct route, reconstructed the complete first-hole tree, proved the exact root equality, and passed the original-source Lean kernel and axiom audits. The compressed bank remains discovery evidence, not trusted proof input.

The compressed candidate bank `d18v14-discovery.json.zlib.b64` contains the 214 exact RLE table/parameter rows (12 row codes, two four-integer parameter tuples, abstract state count), and 13 late halt table/witness records. Decode with Python `zlib.decompress(base64.b64decode(...))`; raw JSON SHA-256 `118900ee9794d1d45d6af180b84b946582294270d7cfd54c2ed83ac94ffe8772`. The bank is evidence and a reproducibility aid, not trusted by Lean.
