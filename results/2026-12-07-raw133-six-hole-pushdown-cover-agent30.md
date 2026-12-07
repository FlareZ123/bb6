# Raw133 E0=0LA six-hole unconditional weighted Cover and asymmetric pushdown certificates

**Accepted 7 December 2026.** The exact partial table
`1RB0LF_1RC---_0RD---_1LE---_0LA---_------`
has a hypothesis-free `Cover (WeightedBound (2^280))`, proving that every compatible completion that halts has weighted halting score at most \(2^{280}\). Its six unassigned slots admit \(25^6=244,140,625\) labelled completions. This is a local cylinder, not the entire Raw133 parent and not an unconditional BB(6) upper bound.

## New mathematical step: asymmetric regular saturation

For the two remaining F17 B1-hole tables, and an independent Raw55 F1-hole table, retain one tape stack exactly and abstract the other by its top k bits. Construct an epsilon-NFA of the exact stack languages indexed by control, scanned bit and abstract stack state. On each ordinary transition, propagate the exact-stack push/pop by standard forward P-automaton saturation. When pushing onto the abstract stack, register the resulting inverse edge; newly discovered inverse edges also trigger previously waiting pop transitions. Include the implicit blank loop. Because all reachable prefixes are admitted, the least closed saturation is an overapproximation of the authentic blank orbit.

Reverse-determinize the exact-stack languages, producing a second deterministic stack abstraction. Then independently replay the ordinary finite two-stack FAR fixed point using the resulting pair; no trust in the discovery algorithm or bounded simulation is required. The emitted finite certificates are checked against the literal partial-machine transition table by the repository's existing original-source RadixBiDFA soundness theorem. No undefined slot is reachable in the checked abstraction, so every compatible completion runs forever.

| Exact literal | k | left/right states | reachable configurations | learned stack edges |
|---|---:|---:|---:|---:|
| `1RB0LF1RC---0RD1RE1LE0RC0LA0RA0LA1LF` | 18 | 141 / 210 | 1626 | 416 |
| `1RB0LF1RC---0RD1LD1LE0RE0LA0RA1LE1LF` | 14 | 206 / 110 | 4260 | 382 |
| `1RB1LE1RC0RB0RD1RF1LD0RE0LA0LE0RA---` | 23 | 265 / 289 | 2545 | 607 |

The first two are the final Raw133 F17 residuals; the third is Raw55 X0LE0LA1396. Their exact original-source nonhalting and arbitrary-bound Cover theorems are accepted in [47853420796](https://github.com/FlareZ123/bb6/actions/runs/47853420796) and [47854900432](https://github.com/FlareZ123/bb6/actions/runs/47854900432). The reusable generator is [f17_pushdown.py](../im-results/agent30-raw133-0la-neighbor/f17_pushdown.py); [generic batch builder](../im-results/agent30-pds/build.py). This is a successful proof-search technique, not a decision procedure for all Turing machines: saturation can be too large or contain a spurious hole.

## Exact receiving proof

The previous [V20Two receiver](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V20Two.lean), accepted in run 47849930409, reduces the six-hole parent to those two literal Covers at intermediate bound \(10^6\). [Agent30Raw133Join6Closed.lean](../im-results/agent30-raw133-0la-neighbor/Agent30Raw133Join6Closed.lean) checks exact table identity for both residuals, supplies the two arbitrary-bound Covers, and derives `BB6.Agent30Raw133Join6Closed.f17_cover` at \(10^6\) and `BB6.Agent30Raw133Join6Closed.six_hole_cover` at \(2^{280}\). The theorem consumes the work of Agent10, Agent30 and preceding accepted parent/leaf proofs, including the H272 two-sided rank cut. No global decrement is inferred.

Accepted original-source join gate: [47855650339](https://github.com/FlareZ123/bb6/actions/runs/47855650339), source 68a00eb367ed44bfb9c992a7efa62045740d344d; reusable artifact [16077316500](https://github.com/FlareZ123/bb6/actions/runs/47855650339/artifacts/16077316500), SHA256 `d5da86284e682e3c9930e711ceeb8991c952ffb14e8e6bd95e2d6996d1b95f70`. Gate audits the permitted standard axioms only, with no pending Cover premise. It reuses authenticated predecessor closures, not an independent full-source rebuild of every earlier result. The first attempt failed on a one-character transcription error in the F17 artifact hash; the corrected run passed with exact API digest. Do not replay accepted banks.

Next step: consume this complete six-hole Cover into the appropriate Raw133 seven-/eight-hole receiving cut and resolve its remaining exact siblings; global Canonical34 remains conditional.
