# Raw54 E1=0LA: complete source-accepted parent Cover

Exact parent: `1RB---_1RC---_0RD---_1LD0LE_---0LA_------`. The next undefined query is E0 at step 11. The target is a single unconditional `Cover (WeightedBound 100000) table`. **All 19 independently checked E0 child receipts now exist.** The remaining five nonhalt E0 values are handled by direct translated cycles (0LD, 0RD, 0RE, 1LD) or the exact growth theorem (0RC). The halt alternative is included by canonical-cut soundness.

**Complete parent source acceptance (2026-12-04):** [Run 47289431206](https://github.com/FlareZ123/bb6/actions/runs/47289431206), job join, passed pinned Lean source replay, parent composition and transitive axiom audit. `BB6.Agent43.Raw54ZeroLA.Joined.cover : Cover (WeightedBound 100000) table` is unconditional, with zero residuals and the exact parent table above. It covers all 25^6 = 244,140,625 compatible physical tables. Artifact [15818717450](https://github.com/FlareZ123/bb6/actions/runs/47289431206/artifacts/15818717450), `raw54-zero-la-joined`, SHA-256 `f42a9ab21e0c08666bbebe523d316e9c6ec49e969775d635b3a9ddcc6b12794e`. The old conditional run 46235151471 is superseded.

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

The fourth drifted child 1RA has an accepted original source receipt 46300689735. Its replay against the old state-checker anchor was repaired by [four successful shards 46715165295](https://github.com/FlareZ123/bb6/actions/runs/46715165295) and the successful exact-root assembly [47288895253](https://github.com/FlareZ123/bb6/actions/runs/47288895253), job zero-la-branch (1RA). The final parent join uses that rebased 1RA, the three rebased receipts above, and the 15 other original receipts in the table. [rebase_zeroLA_sharded.py](rebase_zeroLA_sharded.py) and the [parent composer](https://github.com/FlareZ123/bb6/commit/bc89590784b60d6fb56f8050ec3e992d81abcefa) retain exact source and dependency checks. No machine discovery or child census was repeated.

The exact parent Cover is now ready for root composition. Raw54 and the global BB(6) bound remain conditional.

## Reproduction

The independent prefix checker `ZeroLAPrefix.lean` proves equivalence to the original canonical cut checker; `ZeroLAConditional.lean` proves the residual implication. `scan.cpp`, `far_scan.cpp`, `far_mut.cpp`, `periodic.py`, and `cutgen.py` are untrusted generators. `prepare_branch.sh` records the input hashes. The first complete scan has 981577 nodes and 39369 horizon residuals. The existing workflow `agent8-raw54-onerd-choice.yml` mode zeroLA recompiles each child; the join workflow verifies source identities and audits the resulting theorem. See [historical derivations](history-before-complete-join.md) for exact leaf recurrences and original certificate commits.
