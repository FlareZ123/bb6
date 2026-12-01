# Raw54 E1=0LA: complete child receipts, parent join pending

Exact parent: `1RB---_1RC---_0RD---_1LD0LE_---0LA_------`. The next undefined query is E0 at step 11. The target is a single unconditional `Cover (WeightedBound 100000) table`. **All 19 independently checked E0 child receipts now exist.** The remaining five nonhalt E0 values are handled by direct translated cycles (0LD, 0RD, 0RE, 1LD) or the exact growth theorem (0RC). The halt alternative is included by canonical-cut soundness.

The authoritative joined theorem remains conditional: [46235151471](https://github.com/FlareZ123/bb6/actions/runs/46235151471) leaves E0=0RA,1RA,1RB,0LF,1LF (5 × 25^5 physical completions). The newer independent child proofs must be joined before claiming the complete parent.

## Exact child receipts

| E0 | Successful source-gated run | Artifact |
|---|---:|---:|
| 0LC | [46231877387](https://github.com/FlareZ123/bb6/actions/runs/46231877387) | 15298487826 |
| 0LE | [46231877387](https://github.com/FlareZ123/bb6/actions/runs/46231877387) | 15298098806 |
| 1RD | [46231877387](https://github.com/FlareZ123/bb6/actions/runs/46231877387) | 15298014095 |
| 0LA | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15290984485 |
| 0RB | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15291361414 |
| 0RF | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15291083900 |
| 1LA | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15291497767 |
| 1LB | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15292711456 |
| 1RE | [46212976979](https://github.com/FlareZ123/bb6/actions/runs/46212976979) | 15291288072 |
| 0LB | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15298530114 |
| 1LC | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15297104769 |
| 1RC | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15297902557 |
| 1LE | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15298277326 |
| 1RF | [46230430795](https://github.com/FlareZ123/bb6/actions/runs/46230430795) | 15299167382 |
| 1LF | [46233410164](https://github.com/FlareZ123/bb6/actions/runs/46233410164) | 15300737850 |
| 1RB | [46244202033](https://github.com/FlareZ123/bb6/actions/runs/46244202033) | 15305030104 |
| 1RA | [46300689735](https://github.com/FlareZ123/bb6/actions/runs/46300689735) | 15328105566 |
| 0LF | [46302957263](https://github.com/FlareZ123/bb6/actions/runs/46302957263) | 15327259825 |
| 0RA | [46263682783](https://github.com/FlareZ123/bb6/actions/runs/46263682783) | 15312809560 |

All these receipts supply a weighted bound of 100000, including the regenerated 0LC/0LE/1RD children originally checked at 1000. The source-gated proofs for 1RA and 0LF use Agent7's exact carry and growth proofs; 0RA uses six exact leaf closures documented in the [historical derivation record](history-before-complete-join.md).

## Parent assembly

The three previously drifted children 0RA, 1RB, and 0LF have now been independently replayed against the old accepted 0LA state-checker anchor in [run 46330227775](https://github.com/FlareZ123/bb6/actions/runs/46330227775). Use these successful rebased job receipts (the overall matrix was red because the separate 1RA job was shut down):

| E0 | Rebased artifact |
|---|---:|
| 0RA | 15337759290 |
| 1RB | 15338257105 |
| 0LF | 15338314375 |

The fourth drifted child 1RA has an accepted **original** source receipt (46300689735), but its replay against the old anchor was interrupted by a runner shutdown (exit 143) after many successful cut-module compiles. This is not a Lean theorem failure. The parent cannot yet consume a fully coherent 19-child closure. Earlier full joins 46263780457, 46302681068 and 46310166618 were cancelled, not acceptance receipts.

The existing manual join workflow now supports a deterministic four-way replay of the actual original 1RA cut subtrees, without rediscovering a single machine. [rebase_zeroLA_sharded.py](rebase_zeroLA_sharded.py), commit [9ecff709](https://github.com/FlareZ123/bb6/commit/9ecff70983e20b72ccb96bc86e066f4c368f9a81), balances uncached source-closure sizes, compiles each disjoint top-level group against the same 0LA anchor, verifies each successful shard's exact original root-source hashes and dependency identities, and rebuilds any remaining incompatible objects in the final 1RA root. The final gate retains the old exact theorem `BB6.Agent43.Raw54ZeroLA.Raw54ZeroLAOneRACutRoot.bound`; it audits the transitive axioms and exports the same `raw54-zero-la-1RA` artifact contract. [Run 46715165295](https://github.com/FlareZ123/bb6/actions/runs/46715165295) is the four-way replay, dispatched with `zeroLArebaseShards`. This is a draft integration repair, not a new accepted mathematical theorem.

After all four successful shard artifacts exist, dispatch the same workflow in `zeroLArebaseAssemble` mode with `zero_la_shard_run=46715165295`, count 4. Then use that successful 1RA receipt and 46330227775 for 0RA/1RB/0LF, retaining the other 15 original receipts in the table. The parent composer [bc895907](https://github.com/FlareZ123/bb6/commit/bc89590784b60d6fb56f8050ec3e992d81abcefa) checks the first-hole split, all 19 exact literal bounds, the five direct closures, and exports `BB6.Agent43.Raw54ZeroLA.Joined.cover` only with all branches discharged. If accepted, hand the exact parent artifact and theorem to Agent8 for root composition; Raw54 and the global BB(6) bound remain conditional.

## Reproduction

The independent prefix checker `ZeroLAPrefix.lean` proves equivalence to the original canonical cut checker; `ZeroLAConditional.lean` proves the residual implication. `scan.cpp`, `far_scan.cpp`, `far_mut.cpp`, `periodic.py`, and `cutgen.py` are untrusted generators. `prepare_branch.sh` records the input hashes. The first complete scan has 981577 nodes and 39369 horizon residuals. The existing workflow `agent8-raw54-onerd-choice.yml` mode zeroLA recompiles each child; the join workflow verifies source identities and audits the resulting theorem. See [historical derivations](history-before-complete-join.md) for exact leaf recurrences and original certificate commits.
