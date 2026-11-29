# Raw11 six-parent batch after Extra66

## Scope

The joint **146→140 local Raw11 successor** compiled and printed all 26 required theorem and axiom reports in [run 46251191135](https://github.com/FlareZ123/bb6/actions/runs/46251191135), but the job failed its post-compile wrapper. The final acceptance gate must still complete successfully. It consumes six distinct six-hole parents from the exact 146-entry remainder established by the accepted Extra29→Extra66 chain. It does not close Raw11 globally and does not reduce Canonical38.

## Accepted parent Covers

All six parent roots are source-accepted and have the standard Lean axiom profile `[propext, Classical.choice, Quot.sound]`. Extra55/68/77/79 were accepted in run [46238541550](https://github.com/FlareZ123/bb6/actions/runs/46238541550); Extra61/69 were resumed from their retained checkpoints and accepted in run [46245234836](https://github.com/FlareZ123/bb6/actions/runs/46245234836).

| Parent | Exact six-hole table | Weighted bound | Artifact |
|---|---|---:|---|
| Extra55 | `1RB1LB_1RC0RB_0LA1RD_------_------_------` | 329 | `15301487645` |
| Extra61 | `1RB1LB_1RC0RC_0LA0RD_------_------_------` | 300 | `15303553577` |
| Extra68 | `1RB1LB_1RC1RC_0LA0LD_------_------_------` | 97 | `15301970614` |
| Extra69 | `1RB1LB_1RC1RC_0LA0RD_------_------_------` | 181 | `15303712791` |
| Extra77 | `1RB0LC_1RC0RD_0LA1LB_------_------_------` | 208 | `15300859177` |
| Extra79 | `1RB0LC_1RC1RD_0LA1LB_------_------_------` | 136 | `15301457381` |

The two parent-producing runs used the selected-root acceptance gate: each checked the exact generated source closure, selected theorem type against the manifest's theorem/table/bound claim, and the allowed transitive axiom set, then uploaded a `selected-root-acceptance.json` receipt.

## Successor source

`Raw11Extra61And69AfterExtra66.lean` now contains the six-parent batch. It:

- pins all six literal tables by `tableCode`;
- proves generated-source identity for all six root theorems;
- proves each parent belongs to the exact 146-entry predecessor;
- proves the joint residual census `(146,140)`;
- lifts the six original-source Covers to the common bound `B ≥ 4663`;
- derives conditional `raw11_cover_from_140` from the accepted Extra66 `raw11_cover_from_146` interface.

The previous 147→146 edge is source accepted by [consumer run 46242956281](https://github.com/FlareZ123/bb6/actions/runs/46242956281), artifact `15302424214`.

## CI dispatch

The existing manual dispatcher `.github/workflows/agent44-raw11-q0148-after148.yml` now supports target `extra55-61-68-69-77-79-after-extra66`. It reuses the accepted Raw11 299→148, Extra29, Extra29-consumer and Extra66 artifacts, plus all six selected-root-accepted parent artifacts.

Inputs:

- `target=extra55-61-68-69-77-79-after-extra66`
- `raw11_148_run=46164340074`
- `extra132_run=46163290235`
- `extra140_run=46157091467`
- `extra29_run=46231504879`
- `extra29_consumer_run=46232449842`
- `extra66_run=46237152109`
- `extra61_69_run=46245234836`
- `extra55_68_77_79_run=46238541550`

The latest completed attempt, 46251191135, compiled the corrected exact integer literals (all six), exact source identities, memberships, census and final theorem. Its uploaded diagnostic artifact is 15305797550. The failure is after Lean: the dispatcher used the former namespace `BB6.Agent44Raw11Extra61And69AfterExtra66`, whereas the actual namespace is `BB6.Agent44Raw11Extra55_61_68_69_77_79AfterExtra66`. The namespace has since been corrected. The original gate also expected all axiom lists on a single line, although the long names cause Lean to wrap them. The revised dispatcher parses fully qualified multiline axiom reports, requires each expected theorem exactly once, rejects every unapproved axiom, and requires the full standard profile for all six parent Covers and the final consumer. No mathematical source was weakened.

The earlier two-parent 146→144 dispatch (run 46245956562) was cancelled while still queued so that all six already-accepted parents could be consumed in one joint proof, avoiding a redundant intermediate compile.

**Do not promote 146→140 to the accepted reusable interface until the corrected joint-consumer job completes.** The prior compiler reports are positive evidence, not a successful wrapper receipt. Even after success, the Raw11 interface remains conditional on all 140 residual Covers.
