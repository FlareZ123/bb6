# Raw11 six-parent batch after Extra66

## Scope

The joint **146→140 local Raw11 successor is source-accepted** by [run 46253968588](https://github.com/FlareZ123/bb6/actions/runs/46253968588), artifact `15307224560` (SHA-256 `be27403a45a861b237469df9b29ea53085471f14bcd8755e3e17a94b4460ea23`), source revision `fde1c44ee017048c8718ebd3932e313c45a3bef7`. All 26 required theorem reports passed the gate, including exact source identities, membership, census and standard axiom profile. It consumes six distinct six-hole parents from the exact 146-entry remainder. It leaves 140 local Raw11 hypotheses at B≥4663; it is not an unconditional Raw11 Cover or a global canonical reduction.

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

An earlier attempt, 46251191135, compiled all the mathematics but failed the wrapper because it used the former namespace and assumed one-line axiom reports. The corrected dispatcher checks the actual fully qualified namespace, multiline reports, uniqueness of each report and the permitted axioms. The corrected run 46253968588 passed and supersedes that attempt.

The earlier two-parent 146→144 dispatch (run 46245956562) was cancelled while still queued so that all six already-accepted parents could be consumed in one joint proof, avoiding a redundant intermediate compile.

The accepted reusable interface is now `raw11_cover_from_140`. The next four-parent candidate batch is documented in [the successor dossier](../agent44-raw11-extra24-40-41-52/README.md); q0-148 and q0-151 recovery remain independent.
