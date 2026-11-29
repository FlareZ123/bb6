# Raw11 Extra61 + Extra69: batched successor after Extra66

## Purpose and scope

This is a proposed **joint 146→144 local Raw11 successor**. It consumes two distinct six-hole parents from the exact 146-entry remainder established by the accepted Extra29→Extra66 chain. It does not close Raw11 globally and does not reduce Canonical38.

## Accepted parent Covers

Both parents were generated in run [46235074572](https://github.com/FlareZ123/bb6/actions/runs/46235074572), then resumed from their retained source/object checkpoints under the selected-root acceptance gate in [46245234836](https://github.com/FlareZ123/bb6/actions/runs/46245234836).

| Parent | Exact six-hole table | Weighted bound | Accepted artifact |
|---|---|---:|---|
| Extra61 | `1RB1LB_1RC0RC_0LA0RD_------_------_------` | 300 | `15303553577` |
| Extra69 | `1RB1LB_1RC1RC_0LA0RD_------_------_------` | 181 | `15303712791` |

The resume jobs revalidated the exact generated source closure, checked the selected root type against the manifest's theorem/table/bound claim, enforced the allowed transitive axiom set, and uploaded `selected-root-acceptance.json` receipts. Both selected roots report only `[propext, Classical.choice, Quot.sound]`.

## Successor source

`Raw11Extra61And69AfterExtra66.lean`:

- pins the two literal tables by `tableCode`;
- proves extensional equality with `BB6.Agent5Raw11Extra61.parent` and `BB6.Agent5Raw11Extra69.parent`;
- proves both parents belong to the accepted 146-entry predecessor;
- proves the joint residual census `(146,144)`;
- lifts the two original-source Covers (bounds 300 and 181) to the common bound `B ≥ 4663`;
- derives the conditional `raw11_cover_from_144` theorem from the accepted Extra66 `raw11_cover_from_146` interface.

The previous 147→146 edge is source accepted by [consumer run 46242956281](https://github.com/FlareZ123/bb6/actions/runs/46242956281), artifact `15302424214`.

## CI dispatch

The existing manual dispatcher `.github/workflows/agent44-raw11-q0148-after148.yml` now has target `extra61-69-after-extra66`. It reuses the accepted Raw11 299→148, Extra29, Extra29-consumer and Extra66 artifacts, plus both selected-root-accepted parent artifacts. It compiles the Extra66 consumer and this joint successor in one source-closure job.

Inputs for the intended dispatch:

- `target=extra61-69-after-extra66`
- `raw11_148_run=46164340074`
- `extra132_run=46163290235`
- `extra140_run=46157091467`
- `extra29_run=46231504879`
- `extra29_consumer_run=46232449842`
- `extra66_run=46237152109`
- `extra61_69_run=46245234836`

**Do not claim 146→144 until this consumer run succeeds**, including both membership checks, the exact census, and standard selected theorem axiom profiles. Even after success, the Raw11 interface remains conditional on all 144 residual Covers.
