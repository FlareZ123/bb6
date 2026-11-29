# Raw0 F1 siblings: five-hole weighted bounds

These disjoint children have fixed prefix `1RB0RC_0LA---_1LD---_1LE---_1RF---_---`; the final F1 row selects the sibling. Each has 25^5 literal completions. The bound is WeightedBound 7014. Local kernel validation used Lean 4.36.0-rc2 and the exact Raw133 dependency closure (artifact 15297282276). The discovery/abstraction generator is not trusted: each hard leaf is checked by its Lean invariant, and the cut joins check both the bound and the empty residual list.

| Move | Tree nodes | Hard leaves | NGram | Block | Asymmetric | Direct | Status |
|---|---:|---:|---:|---:|---:|---:|---|
| 0LD | 45721 | 1594 | 1476 | 118 | 0 | 0 | All 231 modules and root accepted locally |
| 0LC | 40033 | 1693 | 1664 | 25 | 2 | 2 | All 213 modules and root accepted locally |
| 0RD | 49369 | 1772 | 1686 | 84 | 0 | 2 | All hard-leaf modules accepted; cut joins in progress |
| 1LD | 45937 | 1798 | 1744 | 53 | 0 | 1 | All hard-leaf modules accepted; cut joins in progress |
| 1RE | 64321 | 2036 | 1921 | 112 | 0 | 3 | Direct proofs accepted; full cut generated, CI dispatched |

0LD theorem: `BB6.Agent50F344F1.ZeroLD.F1ZeroLD.closed`; audit [propext, Classical.choice, Quot.sound]. Root SHA256 43b7412d97d11a842904bcc29e9c4c47182b2a42dce7de3bd748f841990af8c9. Discovery counts 1905 splits, 31147 cycles, 11075 final-hole leaves, 1594 hard leaves.

0LC direct counter pair: `ZeroLC785.never` and `ZeroLC781.never` locally checked. The former reaches a counter seed after 38 steps; the latter compresses positive blocks. Asymmetric M9 has a kernel-checked finite abstraction; M20 has a 4788-state discovered abstraction minimized to 1634 states. A monolithic local reduction hit the 4 GB memory limit; splitting the exact check into the 12 state/symbol row checks succeeded, and the final invariant theorem and entire 0LC root passed local kernel validation. See emitter commit 33c0175a75bdb775e6c727d530f656f6f10b9791. Root SHA256 08ca44f8d398f7cecad05cf4062e38774bdc8b0363a340175574ad21d70fe43f.

## New direct nonhalting theorems

- `F1ZeroRD577.lean` and `F1ZeroRD582.lean` prove the alternative counter geometry for exact partial tables `1RB0RC_0LA---_1LD1LE_1LE1RA_1RF0LE_0LA0RD` and `1RB0RC_0LA---_1LD1LE_1LE1RA_1RF0LE_1LC0RD`. Zero consumption costs 3, carry frames 5 and 3 respectively, and blank seed entry 25 and 21 steps. Both have standard axiom audits.
- `F1OneLD1339.lean` proves a nested binary increment for `1RB0RC_0LA---_1LD0RA_1LE1RD_1RF0LE_0RC1LD`, using the exact `incAt_double` identity and strong induction on paired tape scans. Exact entry at 19 steps; `never` audit standard.
- `F1OneRE919.lean` proves a four-phase periodic growth recurrence for `1RB0RC_0LA---_1LD0RE_1LE1LC_1RF0LD_1RA1RE`. Seed at 57 steps, 38-step forward and 58-step backward repeated block sweeps, four turn cases, and one additional 22-bit block per cycle. Induction proves unbounded execution; standard axiom audit. `F1OneRE1472.lean` and `F1OneRE1482.lean` instantiate the generalized counter family. All three locally checked.

## Six-hole frontier composition

`F1FrontierCore.lean` provides a reusable sound partition of the exact six-hole parent `1RB0RC_0LA---_1LD---_1LE---_1RF---_------` at its step-6 F1 query. With three exact child bounds it proves 21 residual children; with nine exact bounds it conditionally proves 15. `F1FrontierLocal.lean` imports the completed 0LC, 0LD and 1LE root theorems, checks all three exact table equalities, and discharges `selected3` without hypotheses. Its `localCount` and `localSound` passed Lean with [propext, Classical.choice, Quot.sound]. The sound statement uses certified TNF quotient compatibility for residuals. The nine-child selected list is 0LC,0LD,1LE,0RD,1LD,1RE,0RF,0LF,0LE; the nine-child result is still conditional on the remaining source bounds.

## Reproduction and source acceptance

`build.py GENERATED DATA TOOLS MOVE.json` reconstructs the exact certificate bank using pinned tool hashes, output hashes and explicit asymmetry parameters. `emit.py` emits independently checkable Lean modules, with a topological order and level JSON. Use the RFLE tools artifact 15307130898 (run 46250634204), and Raw133 semantic closure artifact 15297282276 (run 46228796517). The `f1_siblings` workflow target reconstructs the sources, explicitly selects the exact Raw133 dependency modules, compiles them, checks the theorem, and exports the manifest and compiled closure. The local checks alone do not constitute the upstream global roster integration. Source gates: [1LE run 46290441579](https://github.com/FlareZ123/bb6/actions/runs/46290441579), [0LC/0LD/0RD/1LD run 46290447078](https://github.com/FlareZ123/bb6/actions/runs/46290447078); `f1_onere` dispatch at 17:44 UTC [run 46291278969](https://github.com/FlareZ123/bb6/actions/runs/46291278969) or check the workflow dispatch metadata for the precise job. These gates use exact source overrides for Raw133, FastBiDFA and NGramCertificate after earlier ambiguity failures. For the standalone frontier composition, add the local/accepted generated source closures for 1LE,0LC,0LD to LEAN_PATH, compile F1FrontierCore then F1FrontierLocal; the same exact table/axiom checks are required before rooted consumption.

## Generalized counter pair

`F1CounterFamily.lean` proves a symbolic recurrence for **any** natural F1 code in the table [7,9,0,24,14,15,18,3,23,16,14,code]. The proof requires an exact seed-entry witness, not an assumed infinite trajectory. Exact entry theorems for codes 8,16,18,19 (0LC,0LE,1LE,1RE) reach seed 0 two at 38,41,36,45 transitions, respectively. `CounterFamily.never19` is the new 1RE uncompressed leaf.

`F1CompressedFamily.lean` proves positive-block correspondence from the above table to [7,9,0,24,14,15,18,3,23,16,9,code] for those four exact codes, with no unsupported simulation assumption. Both general theorems and the 1RE specializations passed local Lean kernel validation with [propext, Quot.sound]. The 1RE exact leaves are `1RB0RC_0LA---_1LD1RD_1LE1RA_1RF0LE_1LD1RE` and `1RB0RC_0LA---_1LD1RD_1LE1RA_1RF0LE_0RC1RE`.

No exact BB(6) upper bound or reduction of the canonical global roster is asserted here.
