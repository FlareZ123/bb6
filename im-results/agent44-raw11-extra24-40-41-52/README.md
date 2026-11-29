# Raw11 four-parent Covers and joint 140-entry successor

## Accepted evidence

The accepted predecessor is the source-checked 140-entry Raw11 residual interface at common weighted bound (B\ge 4663): [run 46253968588](https://github.com/FlareZ123/bb6/actions/runs/46253968588), artifact **15307224560** (SHA-256 `be27403a45a861b237469df9b29ea53085471f14bcd8755e3e17a94b4460ea23`). Its theorem `raw11_cover_from_140` is conditional on Covers for the 140 exact remaining parents.

Four more exact six-hole parents have **original-source selected-root acceptance** in [run 46263168181](https://github.com/FlareZ123/bb6/actions/runs/46263168181), source revision `c942391039ff595c8cdca839a1c5d6444b3d08aa`. Each matrix job compiled the generated source closure, checked the selected theorem against the exact manifest theorem/table/bound, and audited the transitive axiom profile against `[propext, Classical.choice, Quot.sound]`.

| Parent | Exact six-hole table | Accepted weighted bound | Artifact | ZIP SHA-256 |
|---|---|---:|---:|---|
| Extra24 | `1RB0LB_1RC1LB_0LA0LD_------_------_------` | 300 | `15313051409` | `eda80ab96b7e3285730b5c2a6570028bb4544ef19f52cfef45c2ad3ab86b9762` |
| Extra40 | `1RB1LB_1RC0RA_0LA0LD_------_------_------` | 167 | `15312366710` | `4cd611d6c99beb09a34aa6046f8439f59bee50a9b54d3ac37bebe5d626625d87` |
| Extra41 | `1RB1LB_1RC0RA_0LA0RD_------_------_------` | 195 | `15311956771` | `b0ab094f0ece129afa320629700874012143518527b328f5132557f3a6a57cca` |
| Extra52 | `1RB1LB_1RC0RB_0LA0LD_------_------_------` | 1,346 | `15312182271` | `793d6659a396eb238c0859d614f8c04c410b082158175a59dcb4f5a069a03e02` |

The selected-root theorems are `BB6.Agent5Raw11Extra24.cover`, `BB6.Agent5Raw11Extra40.cover`, `BB6.Agent5Raw11Extra41.cover`, and `BB6.Agent5Raw11Extra52.cover`.

The source-connected 140→136 consumer is now **accepted** in [run 46272728030](https://github.com/FlareZ123/bb6/actions/runs/46272728030), artifact **15315245376**. `Raw11Extra24_40_41_52After140.lean` imports those exact four modules, proves each literal parent equals its generated-source parent using `sameTable_sound`, proves exact membership in the 140-entry predecessor and the joint `(140,136)` census, lifts the four accepted Covers to every common bound (B\ge 4663), and derives `raw11_cover_from_136` from only the 136 remaining parent-Cover hypotheses. The source-closure gate checks the transitive axiom profile against the standard set. This is a **conditional local Raw11 interface**, not an unconditional Cover of the Raw11 root or a Canonical37/global-roster decrement.

## Joint q0-148/q0-151 composition

The separate q0-148/q0-151 seam is now source-accepted in [run 46272611029](https://github.com/FlareZ123/bb6/actions/runs/46272611029), artifact **15315125721**. Its `cover_from_138` theorem removes those two exact parents from the same 140-entry predecessor, but retains their Covers as explicit hypotheses and leaves 138 residual Cover hypotheses. The q0-148 and q0-151 parent Covers themselves are not yet accepted.

The new `Raw11Extra24_40_41_52Q0148Q0151After140.lean` composes that accepted q-parent seam with the four accepted Extra parent Covers. It removes Extra24/40/41/52 from the exact 138-entry `remBoth` list, proves the `(138,134)` census and distinct table codes, and derives `raw11_cover_from_134` from:
- the explicit q0-148 Cover at weighted bound 6,164;
- the explicit q0-151 Cover at weighted bound 59,642;
- Covers for the 134 remaining parents at common bound (B\ge 59,642).

The exact total is still **136 open parent obligations** (134 residual Covers plus the two named q-parent Covers). This is a better structured joint interface, not a claim that the two q parents have been solved or that the total open count fell below the 140→136 result.

The existing manual workflow `.github/workflows/agent44-raw11-q0148-after148.yml` now exposes target `extra24-40-41-52-q0148-q0151-after140` (dispatcher commit [5df84b0](https://github.com/FlareZ123/bb6/commit/5df84b09522194bc02983bbfa048920b3a3abef6); obligation-count audit commit [9a6260e](https://github.com/FlareZ123/bb6/commit/9a6260e28a6f21cac04be7f8b242d4381d698ff4)). It rebuilds the accepted six-parent predecessor, compiles the four-parent consumer and the q0-148/q0-151 seam, then compiles the joint 138→134 source and audits exact membership, census and standard transitive axioms. This combined target has **not yet been dispatched or source-accepted**.

Dispatch inputs for either target:

- `raw11_148_run=46164340074`
- `extra132_run=46163290235`
- `extra140_run=46157091467`
- `extra29_run=46231504879`
- `extra29_consumer_run=46232449842`
- `extra66_run=46237152109`
- `extra61_69_run=46245234836`
- `extra55_68_77_79_run=46238541550`
- `extra24_40_41_52_run=46263168181`

Neither the 140→136 nor the joint 138→134 conditional interface is a complete Raw11 Cover. No BB(6) value or universal upper bound follows from these results.
