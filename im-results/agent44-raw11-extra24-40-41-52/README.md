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

## Joint q0-148/q0-151 composition and capped-parent crosswalk

The separate q0-148/q0-151 seam is source-accepted in [run 46272611029](https://github.com/FlareZ123/bb6/actions/runs/46272611029), artifact **15315125721**. Its `cover_from_138` theorem removes those two exact coarse parents from the same 140-entry predecessor, but retains their Covers as explicit hypotheses and leaves 138 residual Cover hypotheses. The q0-148 and coarse q0-151 parent Covers themselves are not yet accepted.

Agent47's six capped-parent Covers (Extra126/127/128/129/130/137; bounds 167/168/125/214/131/180) were source-accepted in [run 45911662010](https://github.com/FlareZ123/bb6/actions/runs/45911662010), artifact **15161045625**, with individual artifacts 15159257293, 15154832729, 15154568902, 15154569169, 15154663882, and 15158958272. These Covers belong to a different Raw11 decomposition. Their exact parent table codes are:

| Parent | Exact table code | `sameTable` membership in q0148/q0151 `remBoth` |
|---|---:|---|
| Extra126 | 27872573404009800 | false |
| Extra127 | 27872991058138952 | false |
| Extra128 | 27873199885203528 | false |
| Extra129 | 27873408712268104 | false |
| Extra130 | 27873617539332680 | false |
| Extra137 | 27871529272342728 | false |

The first expanded run [46274983439](https://github.com/FlareZ123/bb6/actions/runs/46274983439) compiled the q seam and the joint theorem body, and its Lean diagnostic output reported remaining length 134 and six false membership bits. It failed only because `#eval` commands were placed inside the namespace. Those diagnostics are not treated as accepted proof evidence.

The corrected source `Raw11Extra24_40_41_52Q0148Q0151After140.lean` now replaces those diagnostics with kernel-checked theorems: `capped_codes`, `capped_membership_vector`, `remaining_census`, `closed_codes_nodup`, and `total_open_parent_obligations`. It proves that none of the six capped parents is an exact `sameTable` member of this 138-entry remainder; their accepted Covers therefore cannot be consumed by this roster. The four selected-root-accepted Extra24/40/41/52 parents remain exact members and are the only additional parents removed here.

The corrected `raw11_cover_from_134` theorem is conditional on:
- the q0-148 Cover at weighted bound 6,164;
- the coarse q0-151 Cover at weighted bound 59,642;
- Covers for the 134 remaining parents at common bound (B\ge 59,642).

The total is **136 open parent obligations** (134 residual Covers plus the two named q-parent Covers). This is a structured interface, not a net reduction beyond the four accepted Extra parent Covers and not a complete Raw11 Cover.

The existing manual workflow `.github/workflows/agent44-raw11-q0148-after148.yml` target `extra24-40-41-52-q0148-q0151-after140` checks the explicit negative crosswalk and exact 138→134 census, along with the final conditional Cover's standard transitive axiom profile. Run [46275822922](https://github.com/FlareZ123/bb6/actions/runs/46275822922) verified the capped table codes, all-false membership vector, exact 138→134 census, and the final conditional Cover axiom profile, but failed because the arithmetic wrapper `total_open_parent_obligations` asked `omega` to project a pair equality implicitly and generated `sorryAx`. The proof now explicitly projects the second component with `congrArg` (source fix [bda5a6f](https://github.com/FlareZ123/bb6/commit/bda5a6f63b9265528e10082fc893f358186a3680)). Run [46276486392](https://github.com/FlareZ123/bb6/actions/runs/46276486392) then compiled all exact code/membership/census theorems and the final conditional Cover with standard axiom profiles, but the Python checker failed because the source omitted `#print axioms member52_in_138` (the theorem itself was present and compiled). This reporting omission is fixed in [commit a953341](https://github.com/FlareZ123/bb6/commit/a95334169132bb7a90dfc1c441eb010cb76927e8). Rerun [46277152022](https://github.com/FlareZ123/bb6/actions/runs/46277152022) is queued and also compiles the 50-leaf direct membership probe from the holdouts registry using artifact 15271118488. Do not treat the corrected theorem as source-accepted until 46277152022 succeeds.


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
