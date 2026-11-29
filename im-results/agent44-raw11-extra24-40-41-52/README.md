# Raw11 four-parent successor after the 140-entry interface

## Established parent Covers

The accepted predecessor is the source-checked 140-entry Raw11 residual interface at common weighted bound (B\ge 4663): [run 46253968588](https://github.com/FlareZ123/bb6/actions/runs/46253968588), artifact **15307224560** (SHA-256 `be27403a45a861b237469df9b29ea53085471f14bcd8755e3e17a94b4460ea23`). Its theorem `raw11_cover_from_140` is conditional on Covers for the 140 exact remaining six-hole parents.

Four more six-hole parents now have **original-source selected-root acceptance** in [run 46263168181](https://github.com/FlareZ123/bb6/actions/runs/46263168181), pinned to source revision `c942391039ff595c8cdca839a1c5d6444b3d08aa`. Each matrix job compiled the generated source closure, checked the selected theorem against the exact manifest theorem/table/bound, and audited the transitive axiom profile against the standard set `[propext, Classical.choice, Quot.sound]`.

| Parent | Exact six-hole table | Accepted weighted bound | Artifact | ZIP SHA-256 |
|---|---|---:|---:|---|
| Extra24 | `1RB0LB_1RC1LB_0LA0LD_------_------_------` | 300 | `15313051409` | `eda80ab96b7e3285730b5c2a6570028bb4544ef19f52cfef45c2ad3ab86b9762` |
| Extra40 | `1RB1LB_1RC0RA_0LA0LD_------_------_------` | 167 | `15312366710` | `4cd611d6c99beb09a34aa6046f8439f59bee50a9b54d3ac37bebe5d626625d87` |
| Extra41 | `1RB1LB_1RC0RA_0LA0RD_------_------_------` | 195 | `15311956771` | `b0ab094f0ece129afa320629700874012143518527b328f5132557f3a6a57cca` |
| Extra52 | `1RB1LB_1RC0RB_0LA0LD_------_------_------` | 1,346 | `15312182271` | `793d6659a396eb238c0859d614f8c04c410b082158175a59dcb4f5a069a03e02` |

The corresponding selected-root theorems are `BB6.Agent5Raw11Extra24.cover`, `BB6.Agent5Raw11Extra40.cover`, `BB6.Agent5Raw11Extra41.cover`, and `BB6.Agent5Raw11Extra52.cover`. These are complete Covers of their exact six-hole parents, not merely finite scans.

## Conditional 140→136 composition

`Raw11Extra24_40_41_52After140.lean` now imports those four accepted parent modules and the accepted six-parent predecessor `Raw11Extra61And69AfterExtra66`. It:

- pins the four literal tables and proves equality with each accepted generated-source parent using `sameTable_sound`;
- proves each exact parent occurs in the 140-entry predecessor;
- proves the joint residual census `(140,136)`;
- lifts the four accepted Covers to every common bound (B\ge 4663);
- derives `raw11_cover_from_136` from only the 136 remaining parent-Cover hypotheses.

This is a **conditional local Raw11 interface**, not an unconditional Cover of the Raw11 root and not a Canonical37/global-roster decrement. The new consumer source has not yet passed its own source-closure CI gate.

The existing manual workflow `.github/workflows/agent44-raw11-q0148-after148.yml` now exposes target `extra24-40-41-52-after140` (commit [d3404cf](https://github.com/FlareZ123/bb6/commit/d3404cf956f84e4213c64b3161b11fde92b9ea58)). It rebuilds the six-parent interface, imports all four selected-root artifacts, checks exact table membership and the standard transitive axiom profile, and uploads `agent44-raw11-exact-299-to-136-extra24-40-41-52-after140` on success.

Dispatch inputs for this target:

- `raw11_148_run=46164340074`
- `extra132_run=46163290235`
- `extra140_run=46157091467`
- `extra29_run=46231504879`
- `extra29_consumer_run=46232449842`
- `extra66_run=46237152109`
- `extra61_69_run=46245234836`
- `extra55_68_77_79_run=46238541550`
- `extra24_40_41_52_run=46263168181`

The independent q0-148/q0-151 recovery and consumer path is separate; do not infer its status from this four-parent batch. No BB(6) value or universal upper bound follows from the 136-residual conditional interface.
