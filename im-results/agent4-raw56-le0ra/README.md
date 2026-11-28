# Raw56 E1=0LE / E0=0RA: leaf 8552 nonhalting

**Locally kernel-checked against the source-accepted 15-way parent: `sound14` and `count14` establish the exact 15→14 reduction at weighted bound 7014.** The remaining fourteen machines are still open; CI promotion of this new consumer is pending.

The underlying leaf theorem, `BB6.Agent4Raw56LE0RA.M8552.never` proves `NeverHalts m` for every full machine compatible with the exact partial table

    1RB---_1RC1RF_0RD0RC_1LD1LE_0RA0LE_1LC1RB

The hole is A1. The blank-saturated two-stack invariant includes 146 joint configurations, 69 predecessor edges including blank edges, and 25 left / 33 right summary states. All 12 state-symbol rows are checked by the unchanged FastBiDFA checker; `live_all` gives a live prefix for every natural length. This is an all-time assertion, not a finite simulation.

## Relation to the exact residual frontier

The accepted original-source Raw56 E0=0RA partial theorem (run [46111431165](https://github.com/FlareZ123/bb6/actions/runs/46111431165), artifact 15250695939) leaves fifteen exact global leaf IDs. The pinned classifier source blob 88d5dfc4994f8bd203fe3f3def5ea90efda86037 was rebuilt with `g++ -std=c++20 -O3`, then run on `1RB---_1RC---_0RD---_1LD1LE_0RA0LE_------ 1000 32 6`. It produced 3,881 open leaves, 42,236 cycles, 20,055 last-hole branches, 2,877 splits; the local open-list SHA256 is f5c1615a70f567ec7e8ddbd788ff4986a2fc3e5670e00083c0913648c1782745. Its row 8552−4811=3741 is exactly the table above. The new [exact-table consumer](Raw56LE0RAFourteen.lean) imports the accepted `Raw56LE0RAPartialAll` and leaf theorem, filters precisely by `sameTable`, and proves `remaining14.length = 14` by kernel reduction, and `sound14` by `quotientSafe`/`weighted_never`. All three new theorems (`count14`, `leaf8552_cover`, `sound14`) compiled locally with `[propext, Classical.choice, Quot.sound]` against the downloaded accepted parent artifact 15250695939 (SHA256 d10aec442cd605a585a600708020c9bd153d09278d331262a177fe84d7825da2). The source-accepted CI boundary remains 15 until this local join is promoted; fourteen other leaves require resolution.

## Discovery and reproduction

Both stack summaries normalize runs of either symbol by replacing nine consecutive equal symbols with one, then retain at most 20 nearest cells and remove trailing blank zeros. Blank saturation originally reaches 1,437 states / 647 edges. The existing observed-edge quotient produces 146 / 69. The deterministic search over thresholds 1–6, moduli 1,2,3,4,6,8 and stack prefix caps 12,16,20,24,32,40 found this witness; no conclusion is drawn from failures at bounded search budgets.

[Certificate data](8552.json) contains the exact DFA arrays, and [Lean source](Raw56LE0RAM8552.lean) is the exact locally compiled source, blob ea1a15d39fee3af60d3907690940431c0906683d (SHA256 4fb51988dc50456dd5317db8e4fbbdb58046a597ef2d5656a77d1c71cc4f045e). It can also be regenerated with the repository's `im-results/agent32-raw59/emit_rungram.py` from the compact arrays. The accepted base artifact 15160313745 (SHA256 6513147b3929ab6b707225b6592a882025e234d498ed8baca40216489b469b3d) and original FastBiDFA object from artifact 15248864844 (SHA256 46eb5d69b78a1ff9ce8ea27b974bdb4db22c5f4d4bba148e6d3cda7f43fcc1f5) were used. Lean 4.36.0-rc2 completed with:
```
'BB6.Agent4Raw56LE0RA.M8552.never' depends on axioms: [propext, Classical.choice, Quot.sound]
'BB6.Agent4Raw56LE0RA.M8552.live_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorryAx` or `native_decide`. No new workflow was created. CI promotion of the locally checked exact residual consumer is still needed. This proves one leaf, not the whole E0 child, Raw56 or BB(6).
